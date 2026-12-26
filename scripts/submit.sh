#!/usr/bin/env bash
# Send in a submission, from its two files to the result. Needs GitHub's command line, gh,
# signed in to the account that gets the points (`gh auth status`).
#
#   scripts/submit.sh PROBLEM FOLDER [NAME]         says what it would do, and does nothing
#   scripts/submit.sh --yes PROBLEM FOLDER [NAME]   does it, waits, and prints the result
#
# FOLDER holds program.scm and proof.lean. On a problem whose every input can be run,
# program.scm is enough: this runs it on all of them and writes the proof, for which Lean has to
# be installed. NAME is the submission's name on the board: lowercase letters, digits and
# dashes. Without one it is the name of FOLDER.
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
# What GitHub answers, or nothing if it refuses. gh prints the refusal where the answer goes.
get() { local answer; if answer=$(gh api "$@" 2> /dev/null); then printf '%s' "$answer"; fi; }

here=$(cd "$(dirname "$0")/.." && pwd)
problem=$1 name=${3:-$(basename "$(cd "$2" && pwd)")}
[ -f "$2/program.scm" ] || stop "There is no program.scm in $2."
for part in "$problem" "$name"; do
  [[ $part =~ ^[a-z0-9][a-z0-9-]{0,39}$ ]] || stop "\"$part\" is not a name: use lowercase letters, digits and dashes, 40 at most. The name on the board can be given as the last argument."
done
path=submissions/$problem/$name
# What is sent is a copy, so that a proof written here never stays behind beside a program that changes.
files=$(mktemp -d)
trap 'rm -r -- "$files"' EXIT
cp "$2/program.scm" "$files/"
if [ -f "$2/proof.lean" ]; then cp "$2/proof.lean" "$files/"
else
  command -v lake > /dev/null || stop "There is no proof.lean in $2, and Lean, which could write one on some problems, is not installed. docs/submitting.md says how to get either."
  (cd "$here" && lake exe bb-prove "$problem" "$files/program.scm") > "$files/proof.lean" || stop "Nothing was sent."
fi
[ "$(cat "$files"/* | wc -c)" -le 200000 ] || stop "The two files have more than 200,000 bytes together, the most that a submission can have."
gh --version > /dev/null 2>&1 || stop "GitHub's command line, gh, is not installed. docs/submitting.md says how to do it without."
login=$(get user --jq .login)
[ -n "$login" ] || stop "gh is not signed in, or GitHub does not answer. The person whose account it is can sign in with: gh auth login"

# A wrong program is found here in a second.
if command -v node > /dev/null; then
  node "$here/scripts/try-program.mjs" "$problem" "$files/program.scm" || stop "Nothing was sent."
fi

if [ "$login" = "${up%%/*}" ]; then fork=$up
else fork=$(get "repos/$login/${up##*/}" --jq 'select(.parent.full_name == "'$up'").full_name'); fi
if [ $yes = no ]; then
  if [ -n "$fork" ]; then copy="use $fork, bring its main branch up to date"; else copy="make a copy (a fork) of $up under @$login"; fi
  cat <<TEXT

This would put program.scm and proof.lean from $2 on GitHub for everyone to see, for good, in the name of @$login:
- $copy, and turn on Actions there, so that the check runs on that account's free machine time
- put the files on a new branch there, in $path
- open a pull request to $up, which checks the result and puts it on the board for $problem

The points go to @$login. The files come in under the license AGPL-3.0-only.
Nothing has been done yet. If the person whose account it is agrees, run it again with --yes.
TEXT
  exit 0
fi

if [ -z "$fork" ]; then
  echo "Making a fork of $up"
  # If there is one already, under whatever name, GitHub answers with that one.
  fork=$(get -X POST "repos/$up/forks" -F default_branch_only=true --jq .full_name)
  [ -n "$fork" ] || stop "GitHub would not make a fork for @$login. Open https://github.com/$up/fork in a browser, press \"Create fork\", and run this again."
fi
base=
if [ "$fork" = "$up" ]; then
  base=$(get "repos/$up/git/ref/heads/main" --jq .object.sha)
else
  get -X POST "repos/$fork/merge-upstream" -f branch=main > /dev/null
  # Where the fork's main leaves ours, so that the pull request holds nothing else that is
  # in the fork. A new fork takes a moment to fill.
  for i in 1 2 3 4 5 6 7 8 9 10 11 12; do
    base=$(get "repos/$fork/compare/${up%%/*}:main...main" --jq .merge_base_commit.sha)
    [ -n "$base" ] && break
    sleep 5
  done
  # GitHub turns Actions off in new forks. It knows no workflow there until they are on.
  on() { [ "$(get "repos/$fork/actions/workflows/submit.yml" --jq .state)" = active ]; }
  if ! on; then
    echo "Turning on Actions in $fork"
    get -X PUT "repos/$fork/actions/permissions" -F enabled=true -f allowed_actions=all > /dev/null
    for i in 1 2 3 4 5 6; do on && break; sleep 3; done
    on || get -X PUT "repos/$fork/actions/workflows/submit.yml/enable" > /dev/null
    on || stop "Actions are still off in the fork. @$login opens https://github.com/$fork/actions in a browser, presses the green button that turns workflows on, and then runs this again. Nothing is public yet."
  fi
fi
[ -n "$base" ] || stop "GitHub does not answer. Run this again in a while. Nothing is public yet."

# One commit with the two files, on a branch named after what they hold.
branch=$problem-$name-$(cat "$files/program.scm" "$files/proof.lean" | git hash-object --stdin | cut -c 1-8)
sha=$(get "repos/$fork/git/ref/heads/$branch" --jq .object.sha)
if [ -z "$sha" ]; then
  tree=
  for file in program.scm proof.lean; do
    blob=$(printf '{"encoding":"base64","content":"%s"}' "$(base64 < "$files/$file" | tr -d '\n')" \
      | gh api -X POST "repos/$fork/git/blobs" --input - --jq .sha)
    tree=$tree,$(printf '{"path":"%s","mode":"100644","type":"blob","sha":"%s"}' "$path/$file" "$blob")
  done
  tree=$(printf '{"base_tree":"%s","tree":[%s]}' "$base" "${tree#,}" \
    | gh api -X POST "repos/$fork/git/trees" --input - --jq .sha)
  sha=$(printf '{"message":"Submit %s for %s","tree":"%s","parents":["%s"]}' "$name" "$problem" "$tree" "$base" \
    | gh api -X POST "repos/$fork/git/commits" --input - --jq .sha)
  gh api -X POST "repos/$fork/git/refs" -f ref="refs/heads/$branch" -f sha="$sha" > /dev/null
  echo "Pushed $path to the branch $branch of $fork"
fi

# The newest thing that the bot said in a pull request, and whether it is the last word.
answer() { get "repos/$up/issues/$1/comments?per_page=100" --jq '[.[] | select(.user.login == "github-actions[bot]") | .body] | last // ""'; }
final() { case "$1" in Accepted*|*"This pull request is closed"*) return 0 ;; *) return 1 ;; esac; }

# At once, without waiting for the check: the files are public now, and an open pull
# request keeps its place. One that is there already is used again, unless it was closed
# before these files got a verdict.
pr=$(get "repos/$up/pulls?state=open&head=$login:$branch" --jq '.[0].number // empty')
if [ -z "$pr" ]; then
  pr=$(get "repos/$up/pulls?state=closed&head=$login:$branch" --jq '.[0].number // empty')
  if [ -n "$pr" ]; then case "$(answer "$pr")" in Accepted*|"Turned down"*) ;; *) pr= ;; esac; fi
fi
if [ -z "$pr" ]; then
  pr=$(gh api -X POST "repos/$up/pulls" -f title="$problem: $name" -f head="$login:$branch" -f base=main \
    -f body="Sent with scripts/submit.sh." --jq .number)
fi
echo "Pull request: https://github.com/$up/pull/$pr"

# Until the website names the submission. Its files can be ten minutes behind.
on_the_site() {
  local id=$1 page=$site/agents/$problem.txt text
  echo "It is recorded. Waiting for the website to show it, which can take ten minutes"
  while [ $((SECONDS - started)) -lt 1500 ]; do
    text=$(curl -sSf "$page" 2> /dev/null || true)
    if [[ $text == *"held by submission $id."* ]]; then
      echo "It is on the website: $site/#/problem/$problem"
      return
    fi
    sleep 20
  done
  echo "The website does not show it yet, but nothing is left to do. It will be here: $site/#/problem/$problem"
}

started=$SECONDS said='' told='' quiet=0
while true; do
  state=$(get "repos/$up/pulls/$pr" --jq .state)
  last=$(answer "$pr")
  if [ "$state" = closed ] && final "$last"; then
    printf '\n%s\n\n' "$last"
    case "$last" in
      Accepted*earns*)
        id=$(sed -n 's/.*stored as `\([^`]*\)`.*/\1/p' <<< "$last")
        on_the_site "${id:-$name}"
        exit 0 ;;
      Accepted*) exit 0 ;;
      *) echo "It was not accepted. Change the files and run this again."; exit 1 ;;
    esac
  fi
  if [ -n "$last" ] && [ "$last" != "$told" ]; then printf '\n%s\n\n' "$last"; told=$last; fi
  run=$(get "repos/$fork/actions/workflows/submit.yml/runs?head_sha=$sha&per_page=1" \
    --jq '.workflow_runs[0] | select(.) | "\(.status) \(.conclusion // "-") \(.id) \(.html_url)"')
  case "$run" in
    "") now="Waiting for the check to start"
      quiet=$((quiet + 1))
      if [ $quiet = 6 ]; then # the push should have started it by now
        get -X POST "repos/$fork/actions/workflows/submit.yml/dispatches" -f ref="$branch" > /dev/null
      fi ;;
    completed\ success*) now="The check passed. Waiting for Better Bound to record it, which takes a few minutes" ;;
    completed*)
      read -r _ _ id url <<< "$run"
      printf 'The check is red: %s\n\n' "$url"
      why=$(for job in $(get "repos/$fork/actions/runs/$id/jobs" --jq '.jobs[] | select(.conclusion == "failure") | .id'); do
        get "repos/$fork/check-runs/$job/annotations" \
          --jq '[.[] | select(.annotation_level == "failure") | .message | select(startswith("Process completed") | not)]
            | map(select(startswith("Turned down: ")))[0] // join("\n")'
        echo
      done)
      case "$why" in *"Turned down: "*)
        printf 'Turned down: %s\n\n' "${why##*Turned down: }"
        echo "Better Bound closes this pull request by itself. Change the files and run this again."
        exit 1 ;;
      esac
      printf '%s\n' "$why"
      cat <<TEXT

- If there is a mistake in a file, change it and run this again. It opens a new pull request. If this
  one is still open then, close it: gh pr close $pr -R $up
- If something else went wrong and the files are fine: gh run rerun $id -R $fork, then run this again.
TEXT
      exit 1 ;;
    *) now="The check is running: ${run##* }  It takes 2 or 3 minutes, or longer for a long proof" ;;
  esac
  [ "$now" = "$said" ] || { echo "$now"; said=$now; }
  if [ $((SECONDS - started)) -gt 1500 ]; then
    echo "No answer yet. Run the same command again to go on waiting, or look at https://github.com/$up/pull/$pr"
    exit 3
  fi
  sleep 10
done
