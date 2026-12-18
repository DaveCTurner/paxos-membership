# Decision models on OpenCode

Decision models are a separate model *type* (`"type": "decision"`), distinct from
`chat`, `image`, `embedding`, and the rest. They do not generate text. You submit
a `state` (text, or media parts) plus typed questions, and the model returns one
probability-bearing answer per question. Because the output is typed
probabilities rather than text, decision models **cannot back an `opencode`
session** — there is no `opencode run` path for them. You call them over HTTP or
through the AI SDK providers.

Everything below was verified live against the real endpoint on 2026-12-18 with
an `OPENCODE_API_KEY` from the repo-root `.env`. All example scripts load that
key themselves and never print it.

## The request

`POST https://opencode.ai/inference/systemone/v1/systemone`
with `Authorization: Bearer $OPENCODE_API_KEY`:

```json
{
  "model": "jev-1.14",
  "state": "Payments have failed for three days and I am losing sales.",
  "questions": {
    "is_urgent": {
      "type": "noul",
      "instructions": "Does this request require urgent attention?"
    }
  }
}
```

Three question types:

| type     | what it asks                                                            | answer fields |
|----------|-------------------------------------------------------------------------|---------------|
| `noul`   | yes/no predicate                                                        | `noul` (probability true); gemini adds `confidence` |
| `choice` | pick one of typed `criteria` values (`"true"` and `true` are distinct)  | `choice`, `probabilities`, `confidence` |
| `score`  | rubric level from `criteria` (lowest first)                             | `score` (probability-weighted level index, can fall *between* levels), `legend`, `probabilities`, `confidence` |

Multiple questions are evaluated in parallel and returned under each question ID.
Every response carries cost under `usage.cost`. Real response for the request
above (`jev-1.14`, cost $0.00001218):

```json
{"model":"jev-1.14","answers":{"is_urgent":{"type":"noul","noul":0.96}},"usage":{...}}
```

A `score` answer with `probabilities {0: 0.72, 1: 0.24, 2: 0.04}` yields
`score = 0.32` (0·0.72 + 1·0.24 + 2·0.04). To turn a score into a label, take the
level with the **highest probability** — do not floor the score index (the
examples do this correctly).

## Media input

`gemini-decision-*` and `gpt-6-luna-decision` accept media in `state` as
chat-style parts:

```json
"state": [
  {"type": "text", "text": "Look at this screenshot."},
  {"type": "image_url", "image_url": {"url": "data:image/png;base64,..."}}
]
```

Gemini also accepts `input_audio`, `video_url`, and `file` (PDF) parts.
GPT-6 Luna accepts text and images only.

## The models on OpenCode Zen

| model                 | provider | canonical id              | input                              | context  | input $/1M | notes |
|-----------------------|----------|---------------------------|------------------------------------|----------|-----------|-------|
| `jev-1.14`            | TypeSafe | typesafe/jev-1.14         | text                               | 64k      | 0.042     | current Jev |
| `jev-1.13`            | TypeSafe | typesafe/jev-1.13.0       | text                               | 64k      | 0.042     | |
| `jev-1.13-free`       | TypeSafe | —                         | text                               | 64k      | 0         | limited-time free tier |
| `gemini-decision-1`   | Google   | google/gemini-decision-1  | text, image, audio, video, PDF     | 262k     | 0.10      | |
| `gemini-decision-2`   | Google   | google/gemini-decision-2  | text, image, audio, video, PDF     | 262k     | 0.10      | up to 1000 questions per request |
| `gpt-6-luna-decision` | OpenAI   | openai/gpt-6-luna         | text, image                        | 1,050k   | 0.10      | temperature supported → answers vary between calls; the others are deterministic |

All six were called with the same `noul` question; all returned HTTP 200 with
sensible answers (P(urgent) 0.96–1.0 across models). Jev returns the bare
probability; Gemini adds a `confidence` field; Luna's scores drift between calls
because it runs with sampling.

## Decision models on other providers (not on Zen)

The `@opencode/ai/providers` SDK also routes decision models through other
providers, which need **that provider's own key** (not testable with the Zen key
used here):

```ts
baseten().decision("decision-models/baseten-elephant-9b-latest")
cloudflareWorkersAI({ accountId }).decision("@cf/cloudflare/clef")
openrouter().decision("typesafe/jev-1.13")          // Jev via OpenRouter
digitalocean().decision("typesafe-jev-1.13.0")      // Jev via DigitalOcean
vercelAIGateway().decision("typesafe-ai/jev")
cloudflareAIGateway({ accountId }).decision("typesafe/jev")
```

## SDK paths

- **`@opencode/ai-sdk-provider`** — reads `OPENCODE_API_KEY` from the
  environment; decision models have their own method:
  `opencode.decisionModel("jev-1.14")` (alongside `embeddingModel` and
  `imageModel`).
- **`@opencode/ai/providers`** — `opencode().decision("jev-1.13")` returns a
  model object for `ai.decision.generate`.
- **Go subscription** — `opencode.go(model)` charges chat models to a Go
  subscription and requires a `sessionId` per conversation. The docs do not
  confirm decision models are served on Go; the verified path above is Zen.

## Examples

The examples use the best/latest decision model from each provider and are
standalone executable Python scripts. Each has:

- shebang `#!/usr/bin/env -S uv run --script --python 3.13`
- PEP 723 inline metadata declaring Python `>=3.13` and `httpx==0.28.1`
- mode `+x` (run them directly; uv creates the isolated script environment)

| folder                         | provider | model                 | what it shows |
|--------------------------------|----------|-----------------------|---------------|
| `examples/typesafe/decide.py`  | TypeSafe | `jev-1.14`            | `noul` + `choice` + `score` over text |
| `examples/google/decide.py`    | Google   | `gemini-decision-2`   | text + image `state`, `noul` + `choice` |
| `examples/openai/decide.py`    | OpenAI   | `gpt-6-luna-decision` | text + image `state`, `noul` + `score` |

Run any of them directly from the repo root; they need `uv`, `curl` is not
required, and `jq` is not required:

```sh
./examples/typesafe/decide.py "your support message here"
./examples/google/decide.py some_screenshot.png
./examples/openai/decide.py some_screenshot.png
```

Both multimodal scripts default to `examples/assets/demo-screenshot.png`, a Lean
proof-widget screenshot from this repo's build artifacts. All three read the
key from the environment first, then the repo-root `.env`, and never print it.

## When to reach for which

- Cheap, fast, deterministic routing on plain text → **TypeSafe Jev**
  (`jev-1.13-free` costs nothing right now).
- Decisions over audio/video/PDF, or many questions at once → **Google Gemini
  Decision**.
- Huge context (1M+) text/image decisions, accepting sampling variance →
  **OpenAI GPT-6 Luna Decision**.
