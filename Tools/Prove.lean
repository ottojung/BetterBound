import Lean
import BetterBound.Registry
import BetterBound.Listings
import BetterBound.SchemeSyntax
import Tools.Export

/-!
# Writing the proof for a program that comes without one

On a problem whose every input can be run (`ProblemInfo.inputsRun`), a submission may
be a Scheme program alone. `prove` runs it on every input. If an answer is wrong, it
says on which input. If all are right, it writes the certificate that anyone could
write by hand, with the average it counted:

    theorem certificate : Certified problem program NUM DEN :=
      everyInput.certify program ROUNDS (Eq.refl true)

Nothing here is trusted. The certificate goes through `bb-check` like any other: both
kernels run the program on every input again, by the definition in
`BetterBound.EveryInput`. A mistake here can only turn a right program away or give a
certificate that the kernels refuse.
-/

open Lean

namespace BetterBound.Prove

/-- The most steps this check runs a program for, over all inputs together. The
kernels take about 0.1 ms for each, and the usual budget ends soon after this. -/
def maxSteps : Nat := 1500000

/-- The largest file, in bytes. A program within the size cap is far smaller. -/
def maxFile : Nat := 1000000

/-- 1500000 as 1,500,000. -/
def commas (n : Nat) : String :=
  let rec go : List Char → List Char
    | a :: b :: c :: d :: rest => a :: b :: c :: ',' :: go (d :: rest)
    | short => short
  String.ofList (go (toString n).toList.reverse).reverse

/-- An input, as R5RS code. -/
def inputText : Datum → String
  | .num n => toString n
  | .row bits => "(vector" ++ String.join (bits.map fun b => if b then " 1" else " 0") ++ ")"

/-- An answer, as R5RS's `write` prints it. -/
def answerText : Datum → String
  | .num n => toString n
  | .row bits => "#(" ++ " ".intercalate (bits.map fun b => if b then "1" else "0") ++ ")"

/-- How a run ended. -/
inductive Outcome where
  | right
  | wrong (returned : String)
  | error
  | tooLong
  | tooLarge

/-- Run `code` from `s` until it stops or has paid more than `limit` steps. The
registers are written out afresh every 64 instructions, because the machine keeps
them as a function that remembers every change. -/
partial def runTo (code : Program) (registers limit : Nat) (s : State) : State :=
  let s := run code 64 s
  if s.status != .running || s.steps > limit then s else
    let values := ((List.range registers).map s.regs).toArray
    runTo code registers limit { s with regs := fun r => values.getD r (.num 0) }

def outcome (s : State) (answer : Datum) : Outcome :=
  -- numbers of more than 62 binary digits do not fit the kernel's run
  if s.widest > 62 then .tooLarge else
  match s.status with
  | .running => .tooLong
  | .faulted => .error
  | .halted =>
    let returned := match s.regs 0 with
      | .num n => toString n
      | .vec id => answerText (.row (s.heap.getD id []))
    if returned == answerText answer then .right else .wrong returned

/-- The steps over all inputs, and the longest run; or what is wrong. -/
def runAll (l : Listing) (p : Scheme.Program) : Except String (Nat × Nat) := do
  let code := p.code
  let mut total := 0
  let mut longest := 0
  let mut bad := 0
  let mut first := ""
  for i in [0:l.count] do
    let input := l.input i
    let s := runTo code p.vars.length (maxSteps - total) input.init
    let on := s!"On the input {inputText input}, the program"
    let right := s!"the right answer is {answerText (l.answer i)}"
    let problem? := match outcome s (l.answer i) with
      | .right => none
      | .wrong returned => some s!"{on} returns {returned}, but {right}."
      | .error => some s!"{on} stops with an error, such as reading outside a vector. \
          There, {right}."
      | .tooLong | .tooLarge => none
    match outcome s (l.answer i) with
    | .tooLong =>
      if bad = 0 then
        if s.steps ≥ maxSteps then
          throw s!"{on} is still running after {commas maxSteps} steps."
        throw s!"Running the program on all {l.count} inputs takes more than \
          {commas maxSteps} steps in all, too many for this check. A program this slow \
          needs a proof in Lean."
      break
    | .tooLarge =>
      throw s!"{on} reaches a number of more than 62 binary digits, too large for this \
        check. Such a program needs a proof in Lean."
    | _ => pure ()
    if let some m := problem? then
      bad := bad + 1
      if bad = 1 then first := m
    total := total + s.steps
    longest := max longest s.steps
  if bad > 0 then
    throw s!"{first} It is wrong on {bad} of the {l.count} inputs."
  return (total, longest)

/-- The problems that take a program without a proof. -/
def ids : String := ", ".intercalate (listings.map (·.1))

/-- The certificate for the program in `text`, with a sentence on what was found; or
why there is none. -/
def prove (problemId text : String) : Except String (Json × String) := do
  let some info := findProblem? problemId | throw s!"There is no problem called {problemId}."
  let some l := listings.lookup problemId
    | throw s!"{problemId} has too many possible inputs to run them all, so it needs a \
        proof: a file Submission.lean. These problems take a program alone: {ids}."
  if text.utf8ByteSize > maxFile then
    throw s!"The file is larger than {commas maxFile} bytes."
  let p ← match Scheme.Reader.readFile text with
    | .ok p => pure p
    | .error e => throw s!"The program could not be read: {e}."
  if p.code.byteSize > info.sizeCap then
    throw s!"The program is {commas p.code.byteSize} bytes long, and this problem allows \
      {commas info.sizeCap}."
  unless Run.Stmt.fits p.vars.length p.main do
    throw "The program uses a number of more than 62 binary digits, too large for this \
      check. Such a program needs a proof in Lean."
  let (total, longest) ← runAll l p
  let g := Nat.gcd total l.count
  let num := total / g
  let den := l.count / g
  let ns := info.problemConst.toName.getPrefix
  let problem := mkConst info.problemConst.toName
  let program := toExpr p
  let name := `BetterBoundSubmission.certificate
  let certificate : ConstantInfo := .thmInfo {
    name, levelParams := [], all := [name]
    type := mkApp4 (mkConst `BetterBound.Certified) problem program (mkNatLit num) (mkNatLit den)
    value := mkAppN (mkConst `BetterBound.Listing.Covers.certify) #[mkConst (ns ++ `listing), problem,
      mkConst (ns ++ `everyInput), program, mkNatLit longest, mkNatLit num, mkNatLit den,
      mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)] }
  let form ← Export.toText #[info.module.toName] #[certificate]
  let average := if den = 1 then commas num else
    let hundredths := toString (num * 100 / den % 100)
    s!"{num}/{den}, about {commas (num / den)}.{if hundredths.length = 1 then "0" else ""}{hundredths}"
  return (form, s!"The program is right on all {l.count} inputs. It takes {commas total} steps on \
    them together, which is {average} on average.")

end BetterBound.Prove
