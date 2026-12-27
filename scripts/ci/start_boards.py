"""Start every board anew: no submissions, no points and no records. The first submission that
is accepted on a problem sets its starting record.

    python3 scripts/ci/start_boards.py "Why, in one sentence."

It makes one more commit on the data branch, like any other. What was there before is no longer
in the branch's files, and stays in its history. Run it from a checkout of main, by hand. It needs
GITHUB_TOKEN and REPO, such as ottojung/BetterBound, or DATA_REMOTE, the address of the
repository for git. Then start the Website workflow. `start` in site/words.json
says how the program works that a board started with: empty it for each board.
"""

import os
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)


def main():
    why, = sys.argv[1:]
    with tempfile.TemporaryDirectory() as tmp:
        os.environ.update(MAIN_DIR=os.path.dirname(os.path.dirname(HERE)), DATA_DIR=os.path.join(tmp, "data"))
        import databranch as data

        def change():
            data.git("rm", "-rqf", "--sparse", "--ignore-unmatch", "problems", "submissions")
            if os.path.exists(data.path("queue.json")):
                os.remove(data.path("queue.json"))
            data.build_index()
            return True

        _, sha = data.commit_and_push(change, "Start every board anew", why)
    print(f"every board starts anew with commit {sha}" if sha else "the boards were empty already")


if __name__ == "__main__":
    main()
