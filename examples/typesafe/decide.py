#!/usr/bin/env -S uv run --script --python 3.13
# /// script
# requires-python = ">=3.13"
# dependencies = ["httpx==0.28.1"]
# ///
"""TypeSafe Jev 1.14 typed decision example.

This is prior art for the cheapest routing layer around a proof assistant. It
submits plain text and asks a yes/no, choice, and rubric-score question in one
request. The response is typed and deterministic: probabilities, a selected
choice, confidence, and a scored rubric. A harness could use such results to
select diagnostics for mechanical repair or decide when a task needs the larger
Leanstral model, but the local Lean compiler remains the authority on proof
validity. The uv shebang and PEP 723 metadata create an isolated Python 3.13
environment with pinned httpx.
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


"""TypeSafe Jev 1.14 typed decision example.

This is prior art for the cheapest routing layer around a proof assistant.  It
submits plain text and asks a yes/no, choice, and rubric-score question in one
request.  The response is typed and deterministic: probabilities, a selected
choice, confidence, and a scored rubric.  A harness could use such results to
select diagnostics for mechanical repair or decide when a task needs the larger
Leanstral model, but the local Lean compiler remains the authority on proof
validity.  The uv shebang and PEP 723 metadata create an isolated Python 3.13
environment with pinned ``httpx``.
"""
