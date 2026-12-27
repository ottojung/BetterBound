"""Start boards anew: no submissions, no points and no records. The first submission that is
accepted on a problem sets its starting record.

    python3 scripts/ci/start_boards.py "Why, in one sentence." PROBLEM ...
    python3 scripts/ci/start_boards.py "Why, in one sentence." --all

The first form takes the boards of these problems. One of them may have left site/problems.json, and
then its board is gone. It makes one more commit on the data branch, like any other. What was there
before is no longer in the branch's files, and stays in its history. Run it from a checkout of main,
by hand. It needs GITHUB_TOKEN and REPO, such as ottojung/BetterBound, or DATA_REMOTE, the address
of the repository for git. Then start the Website workflow. `start` in site/words.json says how the
program works that a board started with: empty it for each board.
"""

import os
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)


def main():
    why, *ids = sys.argv[1:]
    if not ids or ("--all" in ids) != (ids == ["--all"]):
        sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as tmp:
        os.environ.update(MAIN_DIR=os.path.dirname(os.path.dirname(HERE)), DATA_DIR=os.path.join(tmp, "data"))
        import databranch as data

        def change():
            gone = [f"{folder}/{i}" for i in ids for folder in ("problems", "submissions")] if ids != ["--all"] else ["problems", "submissions"]
            data.git("rm", "-rqf", "--sparse", "--ignore-unmatch", *gone)
            if ids == ["--all"] and os.path.exists(data.path("queue.json")):
                os.remove(data.path("queue.json"))
            data.build_index()
            return True

        _, sha = data.commit_and_push(change, "Start every board anew" if ids == ["--all"] else f"Start anew: {', '.join(ids)}", why)
    print(f"started anew with commit {sha}" if sha else "the boards were empty already")


if __name__ == "__main__":
    main()
