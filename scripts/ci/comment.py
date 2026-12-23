"""Comment on the submission pull request.

    comment.py "text"      posts the text
    comment.py --verdict   explains the rejection in $VERDICT_B64
"""

import base64
import json
import os
import sys

sys.path.insert(0, os.path.dirname(__file__))
import github  # noqa: E402


def main():
    if sys.argv[1:] == ["--verdict"]:
        v = json.loads(base64.b64decode(os.environ["VERDICT_B64"]))
        body = (f"Rejected: {v['reason']}\n\n"
                f"Axioms used: {', '.join(v.get('axioms') or []) or 'none'}. "
                f"Proof checking used {v.get('heartbeats', 0)} of the budget of "
                f"{v.get('budget', 0)} thousand kernel heartbeats.\n\n"
                "Push a fix to this pull request to check it again.")
    else:
        body = sys.argv[1]
    github.call("POST", f"/repos/{os.environ['REPO']}/issues/{os.environ['PR']}/comments",
                {"body": body})


if __name__ == "__main__":
    main()
