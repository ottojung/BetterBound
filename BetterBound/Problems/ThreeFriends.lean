import BetterBound.Entry
import BetterBound.Problems.ThreeFriends.Task

/-!
# Problem `three-friends`: are three people all friends with each other?

* **Distribution:** groups have 16 people on average: v people have probability
  (1/17) · (16/17)^v. Every two people are friends with probability 1/8, all independently.
-/

namespace BetterBound.Problems.ThreeFriends

/-- A group of `v` people: a number from 0 to 7 for every two people, in both orders. Only the
one with the smaller person first is used. -/
abbrev Group (v : ℕ) := Fin v → Fin v → Fin 8

/-- Two different people, the smaller one first. -/
def twos (v : ℕ) : List (Fin v × Fin v) :=
  (List.finRange v ×ˢ List.finRange v).filter fun p => p.1 < p.2

/-- Two people are friends where the number is 0, so with probability 1/8. -/
def pairsOf {v : ℕ} (g : Group v) : Pairs :=
  ((twos v).filter fun p => g p.1 p.2 = 0).map fun p => (p.1.val, p.2.val)

/-- The problem. -/
noncomputable def problem : Problem where
  Input := Σ v, Group v
  args x := args x.1 (pairsOf x.2)
  Correct x := Correct (pairsOf x.2)
  dist := Sized.geomUniform Group 16

/-- What the site says about the problem. -/
def entry : Entry where
  id := "three-friends"
  title := "Are three people all friends with each other?"
  summary := "The program takes a number v of people, who are numbered 0, 1, ..., v - 1, and a \
    vector of the pairs of friends among them. Each pair is a vector of two people, the smaller \
    number first, and is there once. The program returns #t if some three people are all \
    friends with each other, and #f otherwise. The mean of v is 16: v has probability (1/17) * \
    (16/17)^v. Any two people are friends with probability 1/8, independently of all others."
  severalAnswers := false
  budget := 2000000
  sample := [.int 3, .vec [.nums [0, 1], .nums [1, 2]]]

end BetterBound.Problems.ThreeFriends
