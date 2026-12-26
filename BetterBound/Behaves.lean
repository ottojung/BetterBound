import BetterBound.Scheme
/-!
# What a problem can ask of a program beyond right answers

A problem names such a rule in `Problem.Behaves`. So far there is one kind: operations that
the program may not use.
-/
namespace BetterBound

mutual
/-- Whether one of the operations `os` is in an expression. -/
def Expr.uses (os : List Op) : Expr → Bool
  | .int _ | .bool _ | .var _ => false
  | .op o es => os.contains o || anyUses os es
  | .call _ es | .begin es => anyUses os es
  | .ite c t e => c.uses os || t.uses os || e.uses os
  | .ifThen c t => c.uses os || t.uses os
  | .bind _ e b => e.uses os || b.uses os
def anyUses (os : List Op) : List Expr → Bool
  | [] => false
  | e :: es => e.uses os || anyUses os es
end

/-- No procedure of the program uses one of the operations `os`. -/
def Program.Without (os : List Op) (p : Program) : Prop :=
  p.any (fun f => f.body.uses os) = false

instance (os : List Op) (p : Program) : Decidable (p.Without os) := by
  unfold Program.Without; infer_instance

/-- The operations that make a new vector. A program without them has only the vectors of its
input. -/
def makers : List Op := [.makeVector, .vector, .toVector]

end BetterBound
