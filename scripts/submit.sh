#!/usr/bin/env bash
# Send in a submission, from the file to the result. Needs GitHub's command line, gh,
# signed in to the account that gets the points (`gh auth status`).
#
#   scripts/submit.sh PROBLEM FILE [NAME]         says what it would do, and does nothing
#   scripts/submit.sh --yes PROBLEM FILE [NAME]   does it, waits, and prints the result
#
# FILE is a Submission.lean or a Submission.scm. NAME is the submission's name on the
# board: lowercase letters, digits and dashes. Without one it is the name of FILE's folder.
#
# It can be run again at any time. It goes on where it was, and does nothing twice.
# It ends with 0 if the submission was accepted, 1 if it was turned down or something is
# missing, and 3 if the result was not there yet after 25 minutes.
set -euo pipefail

up=ottojung/BetterBound
site=https://ottojung.github.io/BetterBound
yes=no
[ "${1:-}" = --yes ] && { yes=yes; shift; }
[ $# -ge 2 ] || { sed -n '2,/^set/p' "$0" | sed '$d; s/^# \{0,1\}//'; exit 1; }
stop() { echo "$*" >&2; exit 1; }

problem=$1 file=$2
[ -f "$file" ] || stop "There is no file $file."
name=${3:-$(basename "$(cd "$(dirname "$file")" && pwd)")}
case "$file" in *.lean) ext=lean ;; *.scm) ext=scm ;; *) stop "The file has to end in .lean or .scm." ;; esac
for part in "$problem" "$name"; do
  [[ $part =~ ^[a-z0-9][a-z0-9-]{0,39}$ ]] || stop "\"$part\" is not a name: use lowercase letters, digits and dashes, 40 at most. The name on the board can be given as the last argument."
done
path=submissions/$problem/$name/Submission.$ext
command -v gh > /dev/null || stop "GitHub's command line, gh, is not installed. docs/submitting.md says how to do it without."
login=$(gh api user --jq .login) || stop "gh is not signed in. The person whose account it is runs: gh auth login"

# A wrong program is found here in a second.
if [ $ext = scm ] && command -v node > /dev/null; then
  node "$(dirname "$0")/try-program.mjs" "$problem" "$file" || stop "Nothing was sent."
fi

owner=${up%%/*}
if [ "$login" = "$owner" ]; then fork=$up; else fork=$(gh api "repos/$login/BetterBound" --jq 'select(.parent.full_name == "'$up'").full_name' 2> /dev/null || true); fi
if [ $yes = no ]; then
  cat <<TEXT

This would put $file on GitHub for everyone to see, for good, in the name of @$login:
- ${fork:+use }${fork:-make a copy (a fork) of $up under @$login}, and let its workflows run there, on that account's free machine time
- put the file on a new branch there, as $path
- open a pull request to $up, which checks the result and puts it on the board for $problem

The points go to @$login. The file comes in under the license AGPL-3.0-only.
Nothing has been done yet. If the person whose account it is agrees, run it again with --yes.
TEXT
  exit 0
fi

if [ -z "$fork" ]; then
  echo "Making a fork of $up"
  fork=$(gh api -X POST "repos/$up/forks" -F default_branch_only=true --jq .full_name)
fi
if [ "$fork" != "$up" ]; then
  # a new fork takes a moment to fill
  for i in 1 2 3 4 5 6 7 8 9 10 11 12; do gh api "repos/$fork/git/ref/heads/main" > /dev/null 2>&1 && break; sleep 5; done
  gh api -X POST "repos/$fork/merge-upstream" -f branch=main > /dev/null 2>&1 || true
  # GitHub turns Actions off in new forks. Its list of workflows is empty until they are on.
  on() { [ "$(gh api "repos/$fork/actions/workflows/submit.yml" --jq .state 2> /dev/null)" = active ]; }
  if ! on; then
    echo "Turning on Actions in $fork"
    gh api -X PUT "repos/$fork/actions/permissions" -F enabled=true -f allowed_actions=all > /dev/null || true
    for i in 1 2 3 4 5 6; do on && break; sleep 3; done
    on || gh api -X PUT "repos/$fork/actions/workflows/submit.yml/enable" > /dev/null 2>&1 || true
    on || stop "Actions are still off in the fork. @$login opens https://github.com/$fork/actions in a browser, presses the green button that turns workflows on, and then runs this again. Nothing is public yet."
  fi
fi

# One commit with the one file, on a branch named after the file's content.
blob=$(printf '{"encoding":"base64","content":"%s"}' "$(base64 < "$file" | tr -d '\n')" \
  | gh api -X POST "repos/$fork/git/blobs" --input - --jq .sha)
branch=$problem-$name-${blob:0:8}
if ! sha=$(gh api "repos/$fork/git/ref/heads/$branch" --jq .object.sha 2> /dev/null); then
  main=$(gh api "repos/$fork/git/ref/heads/main" --jq .object.sha)
  tree=$(printf '{"base_tree":"%s","tree":[{"path":"%s","mode":"100644","type":"blob","sha":"%s"}]}' "$main" "$path" "$blob" \
    | gh api -X POST "repos/$fork/git/trees" --input - --jq .sha)
  sha=$(printf '{"message":"Submit %s for %s","tree":"%s","parents":["%s"]}' "$name" "$problem" "$tree" "$main" \
    | gh api -X POST "repos/$fork/git/commits" --input - --jq .sha)
  gh api -X POST "repos/$fork/git/refs" -f ref="refs/heads/$branch" -f sha="$sha" > /dev/null
  echo "Pushed $path to the branch $branch of $fork"
fi

# At once, without waiting for the check: the file is public now, and an open pull
# request keeps its place.
pr=$(gh api "repos/$up/pulls?state=all&head=$login:$branch" --jq '.[0].number // empty')
if [ -z "$pr" ]; then
  pr=$(gh api -X POST "repos/$up/pulls" -f title="$problem: $name" -f head="$login:$branch" -f base=main \
    -f body="Sent with scripts/submit.sh." --jq .number)
fi
echo "Pull request: https://github.com/$up/pull/$pr"

started=$SECONDS said=
while true; do
  state=$(gh api "repos/$up/pulls/$pr" --jq .state || echo open)
  last=$(gh api "repos/$up/issues/$pr/comments?per_page=100" --jq '[.[] | select(.user.login == "github-actions[bot]") | .body] | last // ""' || true)
  if [ "$state" = closed ] && [ -n "$last" ]; then
    printf '\n%s\n\n' "$last"
    case "$last" in
      Accepted*) echo "It is on the board. The website shows it within about ten minutes: $site/#/problem/$problem"; exit 0 ;;
      *) echo "It was not accepted. Change the file and run this again."; exit 1 ;;
    esac
  fi
  run=$(gh api "repos/$fork/actions/runs?head_sha=$sha&per_page=1" --jq '.workflow_runs[0] | select(.) | "\(.status) \(.conclusion // "-") \(.id) \(.html_url)"' || true)
  case "$run" in
    "") now="Waiting for the check to start" ;;
    completed\ success*) now="The check passed. Waiting for Better Bound to record it, which takes a few minutes" ;;
    completed*)
      read -r _ _ id url <<< "$run"
      printf 'The check is red: %s\n\n' "$url"
      for job in $(gh api "repos/$fork/actions/runs/$id/jobs" --jq '.jobs[] | select(.conclusion == "failure") | .id'); do
        gh api "repos/$fork/check-runs/$job/annotations" \
          --jq '.[] | select(.annotation_level == "failure" and (.message | startswith("Process completed") | not)) | .message' || true
      done
      cat <<TEXT

- If the file has a mistake, change it and run this again. It opens a new pull request. If this
  one is still open then, close it: gh pr close $pr -R $up
- If GitHub had a problem and the file is fine: gh run rerun $id -R $fork, then run this again.
TEXT
      exit 1 ;;
    *) now="The check is running: ${run##* }  It takes about 2 minutes, or longer for a long proof" ;;
  esac
  [ "$now" = "$said" ] || { echo "$now"; said=$now; }
  if [ -n "$last" ] && [ "$last" != "${told:-}" ]; then printf '\n%s\n\n' "$last"; told=$last; fi
  if [ $((SECONDS - started)) -gt 1500 ]; then
    echo "No answer yet. Run the same command again to go on waiting, or look at https://github.com/$up/pull/$pr"
    exit 3
  fi
  sleep 10
done
