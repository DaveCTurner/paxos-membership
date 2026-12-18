set shell := ["/bin/zsh", "-cu"]

root := justfile_directory()
ctl := root / ".tmp/bin/runpodctl"
state := root / ".tmp/leanstral-pod-state.json"
keyfile := root / ".tmp/leanstral-vllm-key"
pod-name := "leanstral-upaxos-proof-pairing"
image := "vllm/vllm-openai:v0.32.0"
gpu := "NVIDIA H200"
model := "mistralai/Leanstral-1.5-119B-A6B"

# Show the control-plane account and current tracked pod.
check:
    @echo "== RunPod control plane =="
    {{ ctl }} user
    @echo "== tracked pod =="
    @if [ -f {{ state }} ]; then jq . {{ state }}; else echo "none"; fi
    @echo "== running pods =="
    {{ ctl }} pod list

# Start the Leanstral vLLM pod, tracking its id, API key, and proxy URL.
start:
    #!/bin/zsh
    set -euo pipefail
    if [ -f {{ state }} ]; then
      echo "refusing to start: {{ state }} already exists"
      echo "delete that state with just leanstral-stop or just leanstral-clean-state"
      exit 1
    fi
    api_key=$(openssl rand -base64 32 | tr -d '\n+/=' | cut -c1-32)
    echo "creating H200 pod (H200 hourly rate shown by just leanstral-stock)"
    response=$({{ ctl }} pod create \
      --name "{{ pod-name }}" \
      --image "{{ image }}" \
      --gpu-id "{{ gpu }}" \
      --gpu-count 1 \
      --cloud-type SECURE \
      --min-cuda-version 13.0 \
      --ports 8000/http \
      --ssh=false \
      --container-disk-in-gb 160 \
      --env "{\"VLLM_API_KEY\":\"$api_key\"}" \
      --docker-args "{{ model }} --tensor-parallel-size 1 --max-model-len 8192 --attention-backend FLASH_ATTN_MLA --tool-call-parser mistral --enable-auto-tool-choice --reasoning-parser mistral" \
      --wait-for running \
      --wait-timeout 30m)
    pod_id=$(printf '%s' "$response" | jq -r '.id')
    if [ -z "$pod_id" ] || [ "$pod_id" = "null" ]; then
      printf '%s\n' "$response"
      echo "create did not return a pod id; no state written"
      exit 1
    fi
    printf '%s' "$api_key" > {{ keyfile }}
    chmod 600 {{ keyfile }}
    printf '%s\n' "$response" | jq --arg id "$pod_id" '{id:$id, name:.name, runtimeStatus:.runtimeStatus, desiredStatus:.desiredStatus, image:.imageName, proxy_url:("https://\($id)-8000.proxy.runpod.net"), started_at:(now | todate)}' > {{ state }}
    jq . {{ state }}

# Poll the tracked pod until the vLLM OpenAI endpoint answers.
wait:
    #!/bin/zsh
    set -euo pipefail
    [ -f {{ state }} ] || { echo "no tracked pod; run just start"; exit 1; }
    pod_id=$(jq -r .id {{ state }})
    proxy=$(jq -r .proxy_url {{ state }})
    for i in {1..60}; do
      pod_status=$({{ ctl }} pod get "$pod_id" | jq -r '.runtimeStatus // "unknown"')
      models=$(curl -fsS --max-time 5 -H "Authorization: Bearer $(cat {{ keyfile }})" "$proxy/v1/models" 2>/dev/null || true)
      printf 'poll %02d: pod=%s models=%s\n' "$i" "$pod_status" "${models:-not-ready}"
      if [ -n "$models" ] && printf '%s' "$models" | jq -e '.data | map(.id == "{{ model }}") | any' >/dev/null; then
        printf '%s\n' "$models" | jq .
        exit 0
      fi
      sleep 5
    done
    echo "endpoint not ready after 5 minutes" >&2
    exit 1

# Stop the tracked pod and record the transition.
leanstral-stop:
    #!/bin/zsh
    set -euo pipefail
    [ -f {{ state }} ] || { echo "no tracked pod"; exit 0; }
    pod_id=$(jq -r .id {{ state }})
    {{ ctl }} pod stop "$pod_id"
    {{ ctl }} pod get "$pod_id" | jq '. | {id:.id, runtimeStatus:.runtimeStatus, desiredStatus:.desiredStatus, stopped_at:(now | todate)}' > {{ root }}/.tmp/leanstral-pod-stop.json
    rm -f {{ keyfile }}
    jq . {{ root }}/.tmp/leanstral-pod-stop.json

# Remove stale tracking state without touching RunPod.
leanstral-clean-state:
    @rm -i {{ state }} {{ keyfile }}

# Read H200 stock and price.
leanstral-stock:
    {{ ctl }} gpu list | jq '.[] | select(.gpuId == "{{ gpu }}")'
