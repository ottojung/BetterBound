import BetterBound.Problems.SortBytes

/-! Accepted: the starting program with a slightly better proof, which is a new record. -/

open BetterBound BetterBound.Problems

namespace Submission

def program : Program := scheme_file! "program.scm"

theorem certificate : Certified SortBytes.problem program 166842797225 1024 :=
  SortBytes.sizedBy.certify [9, 18, 47] [0, 2, 3] 1 0 11 (by decide +kernel) (by decide +kernel)
    trivial
    (fun x => (SortBytes.spec _ (SortBytes.small x)).mono fun d n ⟨h1, h2⟩ => ⟨h1, by
      rw [show (List.map Fin.val x).length = SortBytes.size x from List.length_map _,
        SortBytes.bound] at h2
      exact h2⟩)
    (by decide +kernel)

end Submission
