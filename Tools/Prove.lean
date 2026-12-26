import BetterBound.Listings
import BetterBound.Registry
import Tools.Runner

/-!
# `bb-prove`: the proof for a program whose every input can be run

    bb-prove PROBLEM program.scm > proof.lean

Some problems have so few inputs that a program can be run on all of them
(`BetterBound.EveryInput`). This does so. If an answer is wrong, it says on which input, and
ends with 1. If all are right, it prints the `proof.lean` that belongs beside the program, with
the exact average.

Nothing here is trusted. The proof is one like any other: `bb-check` has both kernels run the
program on every input again.
-/

namespace BetterBound.Prove

/-- The most steps and calls, over all inputs together. The kernels take a few tenths of a
millisecond for each. -/
def limit : Nat := 300000

/-- 300000 as 300,000. -/
def commas (n : Nat) : String :=
  let rec go : List Char → List Char
    | a :: b :: c :: d :: rest => a :: b :: c :: ',' :: go (d :: rest)
    | short => short
  String.ofList (go (toString n).toList.reverse).reverse

/-- The steps over all inputs, or what is wrong. -/
def runAll (l : Listing) (p : Program) : Except String Nat := do
  let mut total := 0
  let mut spent := 0
  let mut bad := 0
  let mut first := ""
  for i in [0:l.count] do
    let input := " ".intercalate ((l.args i).map Data.text)
    let wrong (what : String) := s!"On the input {input}, the program {what}. The right answer is \
      {(l.answer i).written}."
    let problem? ← match Runner.run (limit - spent) p (l.args i) with
      | .ok (v, s) =>
        total := total + s.steps
        spent := spent + s.steps + s.calls
        let answer := (s.data v 1000).map Data.written
        pure <| if answer = some (l.answer i).written then none
          else some (wrong s!"returns {answer.getD "a very large vector"}")
      | .error .error => pure (some (wrong "stops with an error, such as reading outside a vector"))
      | .error .tooLong =>
        if bad > 0 then break
        if spent = 0 then
          throw (wrong s!"is still running after {commas limit} steps and calls")
        throw s!"Running the program on all {l.count} inputs takes more than {commas limit} steps \
          and calls in all, too many for this proof. A program this slow needs another one."
    if let some m := problem? then
      bad := bad + 1
      if bad = 1 then first := m
  if bad > 0 then
    throw (first ++ if bad = 1 then "" else s!" It is wrong on {bad} of the {l.count} inputs.")
  return total

/-- The text of `proof.lean`, and a sentence on what was found; or why there is no proof. -/
def prove (problemId : String) (program : ByteArray) : Except String (String × String) := do
  let some info := findProblem? problemId | throw s!"There is no problem called {problemId}."
  let some l := listings.lookup problemId
    | throw s!"{problemId} has too many inputs to run them all, so its proof.lean has to be \
        written by hand. Only these problems have few enough: {", ".intercalate (listings.map (·.1))}."
  let p ← (Runner.readProgram program info.maxSize).mapError (·.capitalize ++ ".")
  let total ← runAll l p
  let g := Nat.gcd total l.count
  let num := total / g
  let den := l.count / g
  let steps := if den = 1 then s!"{commas num} steps on average" else
    let hundredths := toString (100 + num * 100 / den % 100)
    s!"{num}/{den} steps on average, about {commas (num / den)}.{hundredths.drop 1}"
  return (info.proofFile num den runEveryInput,
    s!"The program is right on all {l.count} inputs. It takes {steps}.")

end BetterBound.Prove

def main (args : List String) : IO UInt32 := do
  let [problemId, file] := args
    | IO.eprintln "usage: bb-prove PROBLEM program.scm > proof.lean"; return 2
  match BetterBound.Prove.prove problemId (← IO.FS.readBinFile file) with
  | .ok (proof, said) => IO.print proof; IO.eprintln said; return 0
  | .error e => IO.eprintln e; return 1
