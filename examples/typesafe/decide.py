#!/usr/bin/env -S uv run --script --python 3.13
# /// script
# requires-python = ">=3.13"
# dependencies = ["httpx==0.28.1"]
# ///
"""TypeSafe Jev 1.14 decision example.

Asks a yes/no, a multiple-choice, and a rubric-score question in one request.
Decision models return typed probabilities, not generated text.
"""

import argparse
import os
from pathlib import Path

import httpx

ENDPOINT = "https://opencode.ai/inference/systemone/v1/systemone"
MODEL = "jev-1.14"
REPO_ROOT = Path(__file__).resolve().parents[2]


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


def decide(state: str) -> dict:
    payload = {
        "model": MODEL,
        "state": state,
        "questions": {
            "is_urgent": {
                "type": "noul",
                "instructions": "Does this request require urgent attention?",
            },
            "department": {
                "type": "choice",
                "instructions": "Which team should handle this request?",
                "criteria": {
                    "returns": "Refunds, exchanges, or damaged items",
                    "shipping": "Delivery delays or lost packages",
                    "billing": "Charges, invoices, or payment problems",
                },
            },
            "frustration": {
                "type": "score",
                "instructions": "How frustrated is the customer?",
                "criteria": ["Calm", "Frustrated", "Very angry"],
            },
        },
    }
    response = httpx.post(
        ENDPOINT,
        headers={"Authorization": f"Bearer {load_api_key()}"},
        json=payload,
        timeout=30.0,
    )
    response.raise_for_status()
    return response.json()


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "state",
        nargs="?",
        default="My order arrived late and the item is damaged. I want a refund.",
        help="text to classify",
    )
    args = parser.parse_args()
    result = decide(args.state)
    answers = result["answers"]

    score = answers["frustration"]
    score_label = score["legend"][max(score["probabilities"], key=score["probabilities"].get)]
    choice = answers["department"]

    print(f"model:        {result['model']}")
    print(f"state:        {args.state}")
    print(f"P(urgent):    {answers['is_urgent']['noul']:.3f}")
    print(f"department:   {choice['choice']} (confidence {choice['confidence']:.3f})")
    print("probabilities: " + ", ".join(f"{k}={v:.3f}" for k, v in choice["probabilities"].items()))
    print(f"frustration:  {score['score']:.2f} -> {score_label} (confidence {score['confidence']:.2f})")
    print(f"cost:         ${result['usage']['cost']}")


if __name__ == "__main__":
    main()
