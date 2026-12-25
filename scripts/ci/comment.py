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
        # The reason can quote names from the submission, so it goes in a code
        # block, where a name like @someone does not notify anyone.
        text = v["reason"]
        used = ""
        if v["budget"]:  # 0 when a program was turned away before there was a proof to check
            text += "\n\nAxioms used: " + (", ".join(v["axioms"]) or "none")
            used = f"Proof checking used {v['heartbeats']} of the budget of {v['budget']} thousand kernel heartbeats.\n\n"
        text = text.replace("~~~", "~ ~ ~")
        body = f"Rejected:\n\n~~~\n{text}\n~~~\n\n{used}Push a fix to this pull request to check it again."
    else:
        body = sys.argv[1]
    github.call("POST", f"/repos/{os.environ['REPO']}/issues/{os.environ['PR']}/comments",
                {"body": body})


if __name__ == "__main__":
    main()
