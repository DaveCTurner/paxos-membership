# RunPod Leanstral lane

This repository has one reproducible RunPod lane for Leanstral. The durable
local state and tooling live under `.runpod/`; `.tmp/` is disposable and must
never hold pod identity or credentials.

## Commands

```text
just runpod-status
just runpod-up
just runpod-stop
just runpod-wait
just runpod-stock
```

`runpod-create` is deliberately separate from `runpod-up`. Run it only once to
create the pod and write local state; after that, `runpod-up` resumes the same
pod id and can never create a duplicate.

```text
just runpod-create
```

## Local `.runpod/` layout

The directory is ignored by Git and contains private data:

```text
.runpod/
  bin/runpodctl
  state/leanstral-pod-state.json
  state/leanstral-vllm-key
  runpodctl.tar.gz
  runpodctl-checksums.txt
```

`runpodctl` is `runpodctl 3.2.0-73f2d2f`, the version used successfully in this
repository. The binary must be executable. Login is supplied by the RunPod CLI
configuration in the user's environment; do not put `RUNPOD_API_KEY` in the
repository. The local vLLM bearer key is generated when the pod is created and
stored in `state/leanstral-vllm-key`.

The pod state file records the RunPod pod id, name, runtime and desired status,
image, proxy URL, and the create/start/stop timestamp. The recipes update it
atomically through a `.next` file followed by a rename. If `.next` exists after a
failed command, inspect it before retrying.

## Known-working pod bill of materials

- GPU: one Secure Cloud `NVIDIA H200` (`NVIDIA H200`).
- CUDA floor: `13.0`.
- Image: `vllm/vllm-openai:v0.32.0`.
- Container disk: 160 GB.
- Public port: `8000/http`; no SSH.
- vLLM model: `mistralai/Leanstral-1.5-119B-A6B`.
- vLLM arguments:
  `--tensor-parallel-size 1 --max-model-len 65536 --attention-backend FLASH_ATTN_MLA --tool-call-parser mistral --enable-auto-tool-choice --reasoning-parser mistral`.
  The window was raised from 8192 to 65536 because the model card allows 256k
  and recommends operating at most 200k, and `reasoning_effort high` exhausted
  the 8192 window before producing any answer. This change requires a pod
  recreate, not a restart.
- The API base URL is the RunPod proxy URL in the state file.
- The observed Secure Cloud price is `$5.29/hour`; the account also reported
  `$5.312/hour` total spend while the pod was running.

## The harness sketch

Serve the model with the flags above, then attach the model card's function
tool to every chat completion (https://huggingface.co/mistralai/Leanstral-1.5-119B-A6B,
tool-calling section):

```json
[{"type": "function", "function": {
  "name": "lean_run_code",
  "description": "Run or compile an independent Lean code snippet or file and return the result or error message.",
  "parameters": {"type": "object", "properties": {
    "code": {"type": "string", "description": "Lean code snippet to run or compile. Either this or file_path must be provided."},
    "file_path": {"type": "string", "description": "Path to the Lean file to run or compile. Either this or file_path must be provided."}}}}}]

```

The loop: the model proposes Lean and calls `lean_run_code`; the caller writes
the snippet to a file and judges it with `lake env lean <file>` in `lean/`;
the tool result (exit status and diagnostics, truncated) goes back as a
`role: "tool"` message and the model iterates. Cap the tool rounds (16) inside
each retry without consuming the response budget. Tool-round chats run short:
8,192 `max_tokens` and `reasoning_effort none`, because a single high-effort
generation outlasts the RunPod proxy origin timeout and dies with HTTP 524;
retry 522/524/528 on the same messages before treating the endpoint as
unavailable. Record every tool call and tool result verbatim in the attempt
record; pod-side, the retrievable evidence is the Prometheus `/metrics`
counters (no SSH, no request-log endpoint).

## Operational notes

RunPod reports a pod `running` before vLLM has loaded the model. Use
`just runpod-wait` after `just runpod-up`; it polls `/v1/models` with the local
bearer key and exits only after the expected model id appears.

`runpod-status` queries the tracked pod directly. RunPod's account-wide
`pod list` response can lag behind the pod's live state; use the tracked live
status and `/v1/models` readiness check as the authoritative signals.

Stopping releases the GPU and ends compute billing. The stopped pod still has
its container-disk configuration recorded, but RunPod may not be able to resume
it if that exact host becomes unavailable. `just runpod-up` resumes the tracked
pod id when the platform accepts it; `just runpod-create` is only for a fresh
pod when no state file exists.
