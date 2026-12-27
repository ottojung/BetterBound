/-!
# The ledger

Each problem keeps one number, the record `B`, the best accepted
certified bound. The first accepted submission sets it and earns nothing. After that, a submission with certified bound `S < B` lowers the record to
`S` and earns `B - S` points; any other submission earns nothing and changes
nothing. Points are kept per problem and are never combined across
problems. This file uses only Lean's core library, so the recording tool needs no
Mathlib. The conformance cases are checked in `BetterBoundTests/Ledger.lean`.
-/

namespace BetterBound

/-- One problem's ledger: its record and every account's points. -/
structure Ledger where
  record : Rat
  balances : List (String × Rat)
  deriving DecidableEq, Repr

namespace Ledger

/-- The ledger that a problem's first accepted submission opens: its bound is the starting
record `B₀`. -/
def start (b0 : Rat) : Ledger := { record := b0, balances := [] }

/-- Add points to an account, keeping the order in which accounts first earned. -/
def credit : List (String × Rat) → String → Rat → List (String × Rat)
  | [], a, d => [(a, d)]
  | (b, x) :: rest, a, d => if b = a then (b, x + d) :: rest else (b, x) :: credit rest a d

/-- The points an account holds. -/
def balance (l : Ledger) (a : String) : Rat :=
  match l.balances.find? (·.1 = a) with
  | some (_, x) => x
  | none => 0

/-- The points a submission with certified bound `S` earns: `B - S` if it beats
the record, otherwise 0. -/
def award (l : Ledger) (S : Rat) : Rat :=
  if S < l.record then l.record - S else 0

/-- Accept a verified submission with certified bound `S` from account `a`. -/
def submit (l : Ledger) (a : String) (S : Rat) : Ledger :=
  if S < l.record then
    { record := S, balances := credit l.balances a (l.record - S) }
  else l

/-- Accept a sequence of verified submissions in order. -/
def submitAll (l : Ledger) : List (String × Rat) → Ledger
  | [] => l
  | (a, S) :: rest => (l.submit a S).submitAll rest

/-- All points issued so far. -/
def issued (l : Ledger) : Rat := (l.balances.map (·.2)).sum

end Ledger

end BetterBound
