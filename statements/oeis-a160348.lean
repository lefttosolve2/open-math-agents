import Mathlib

namespace OMA.S_oeis_a160348

/-- In the odd-only Collatz map, n represents the odd number 2*n+1. -/
def parent (n : ℕ) : ℕ :=
  let m := 3 * n + 2
  (m / 2 ^ padicValNat 2 m - 1) / 2

def Collatz : Prop := ∀ n : ℕ, ∃ k : ℕ, (parent^[k]) n = 0

noncomputable def firstUnused (used : List ℕ) : ℕ := sInf {n | n ∉ used}

noncomputable def hitTime (used : List ℕ) (n : ℕ) : ℕ :=
  sInf {k | (parent^[k]) n ∈ used}

/-- Take the orbit from the least unlabeled number until it meets a
labeled number. Assign new labels from that end back towards the start. -/
noncomputable def newPath (used : List ℕ) : List ℕ :=
  let n := firstUnused used
  ((List.range (hitTime used n)).map fun k => (parent^[k]) n).reverse

noncomputable def labeled : ℕ → List ℕ
  | 0 => [0]
  | k + 1 => labeled k ++ newPath (labeled k)

/-- By stage n the node n has been labeled if all odd orbits reach 1. -/
noncomputable def a (n : ℕ) : ℕ := (labeled n).idxOf n

/-- Assuming the reduced form of the Collatz conjecture, A160348 is
a permutation of the nonnegative integers. -/
theorem main : Collatz → Function.Bijective a := by
  sorry

end OMA.S_oeis_a160348
