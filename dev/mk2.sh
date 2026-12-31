set -e
cd /home/claude/betterbound; python3 dev/mk.py
python3 - <<'P'
s=open('dev/ABC.lean').read(); d=open('dev/D.lean').read()
a=d.index("open Nat Finset\n")+len("open Nat Finset\n")
open('BetterBound/Library/DigitsOfPi.lean','w').write(s.replace("\nend BetterBound.PiDigits\n","")+d[a:])
P
rm -f BetterBound/Library/PiABC.lean
