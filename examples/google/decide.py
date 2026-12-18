#!/usr/bin/env -S uv run --script --python 3.13
# /// script
# requires-python = ">=3.13"
# dependencies = ["httpx==0.28.1"]
# ///
"""Google Gemini Decision 2 multimodal example.

This is prior art for routing decisions over richer state. The request sends
text and an image in one shared state and asks a yes/no predicate plus a typed
multiple-choice question. The model returns probabilities and confidence, not
generated Lean or prose. In a proof-assistant harness this shape can classify
screenshots, goal states, or other evidence before choosing a retry strategy.
The uv shebang and PEP 723 metadata keep the example isolated with pinned
httpx under Python 3.13.
"""

import argparse
import base64
import mimetypes
import os
from pathlib import Path

import httpx

ENDPOINT = "https://opencode.ai/inference/systemone/v1/systemone"
MODEL = "gemini-decision-2"
REPO_ROOT = Path(__file__).resolve().parents[2]
DEFAULT_IMAGE = REPO_ROOT / "examples" / "assets" / "demo-screenshot.png"


def load_api_key() -> str:
    key = os.environ.get("OPENCODE_API_KEY")
    if key:
        return key
    for line in (REPO_ROOT / ".env").read_text().splitlines():
        line = line.strip()
        if line and not line.startswith("#") and "=" in line:
            name, value = line.split("=", 1)
            if name.strip() == "OPENCODE_API_KEY":
                return value.strip().strip("\"'")
    raise SystemExit("OPENCODE_API_KEY is not set in the environment or repo-root .env")


def image_part(path: Path) -> dict:
    mime = mimetypes.guess_type(path.name)[0] or "application/octet-stream"
    encoded = base64.b64encode(path.read_bytes()).decode("ascii")
    return {"type": "image_url", "image_url": {"url": f"data:{mime};base64,{encoded}"}}


def decide(image: Path, text: str) -> dict:
    payload = {
        "model": MODEL,
        "state": [
            {"type": "text", "text": text},
            image_part(image),
        ],
        "questions": {
            "is_screenshot": {
                "type": "noul",
                "instructions": "Is this a screenshot of interactive proof-assistant software with a goal panel and messages?",
            },
            "content_type": {
                "type": "choice",
                "instructions": "What does the image mainly show?",
                "criteria": {
                    "source_code": "Program source code in an editor",
                    "proof_state": "A theorem prover goal/proof state panel",
                    "chart": "A data chart or plot",
                },
            },
        },
    }
    response = httpx.post(
        ENDPOINT,
        headers={"Authorization": f"Bearer {load_api_key()}"},
        json=payload,
        timeout=60.0,
    )
    response.raise_for_status()
    return response.json()


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("image", nargs="?", type=Path, default=DEFAULT_IMAGE)
    parser.add_argument("--text", default="Look at this screenshot.")
    args = parser.parse_args()
    result = decide(args.image, args.text)
    answers = result["answers"]
    choice = answers["content_type"]

    print(f"model:        {result['model']}")
    print(f"image:        {args.image}")
    print(f"P(screenshot): {answers['is_screenshot']['noul']:.3f}")
    print(f"content type: {choice['choice']} (confidence {choice['confidence']:.3f})")
    print("probabilities: " + ", ".join(f"{k}={v:.3f}" for k, v in choice["probabilities"].items()))
    print(f"cost:         ${result['usage']['cost']}")


if __name__ == "__main__":
    main()


"""Google Gemini Decision 2 multimodal example.

This is prior art for routing decisions over richer state.  The request sends
text and an image in one shared state and asks a yes/no predicate plus a typed
multiple-choice question.  The model returns probabilities and confidence, not
generated Lean or prose.  In a proof-assistant harness this shape can classify
screenshots, goal states, or other evidence before choosing a retry strategy.
The uv shebang and PEP 723 metadata keep the example isolated with pinned
``httpx`` under Python 3.13.
"""
