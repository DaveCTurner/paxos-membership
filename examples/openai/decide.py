#!/usr/bin/env -S uv run --script --python 3.13
# /// script
# requires-python = ">=3.13"
# dependencies = ["httpx==0.28.1"]
# ///
"""OpenAI GPT-6 Luna Decision multimodal example.

Sends text and an image in one shared `state`, then asks whether the screenshot
shows a real error and scores its severity. Luna accepts text and images only;
it supports temperature, so repeated calls can return different probabilities.
"""

import argparse
import base64
import mimetypes
import os
from pathlib import Path

import httpx

ENDPOINT = "https://opencode.ai/inference/systemone/v1/systemone"
MODEL = "gpt-6-luna-decision"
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
            "is_error": {
                "type": "noul",
                "instructions": "Does the screenshot indicate a real error, rather than normal operation?",
            },
            "severity": {
                "type": "score",
                "instructions": "How severe is the situation for the user?",
                "criteria": ["Normal operation", "Minor annoyance", "Blocked"],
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
    parser.add_argument(
        "--text",
        default="A user submitted this screenshot with the message: it looks broken, is my Lean setup wrong?",
    )
    args = parser.parse_args()
    result = decide(args.image, args.text)
    answers = result["answers"]
    score = answers["severity"]
    score_label = score["legend"][max(score["probabilities"], key=score["probabilities"].get)]

    print(f"model:        {result['model']}")
    print(f"image:        {args.image}")
    print(f"P(real error): {answers['is_error']['noul']:.3f}")
    print(f"severity:     {score['score']:.2f} -> {score_label} (confidence {score['confidence']:.2f})")
    print("probabilities: " + ", ".join(f"{k}={v:.3f}" for k, v in score["probabilities"].items()))
    print(f"cost:         ${result['usage']['cost']}")


if __name__ == "__main__":
    main()
