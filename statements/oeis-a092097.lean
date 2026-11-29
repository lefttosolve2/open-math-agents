import Mathlib

namespace OMA.S_oeis_a092097

noncomputable def count (m n : ℕ) : ℕ := by
  classical
  exact ((Finset.Ico (2^m) (2^(m+1))).filter fun k =>
    ∃ l : List ℕ, l.length = m - n ∧ (∀ p ∈ l, Nat.Prime p) ∧ l.prod = k).card

/-- A026356 has offset one, so its term predicting stabilization for n = 0
is its first term. A092097's range parameter m starts at m ≥ n. -/
noncomputable def predictedStart (n : ℕ) : ℕ :=
  ⌊(n : ℝ) * ((1 + Real.sqrt 5) / 2)⌋₊ + n + 2

/-- The original A026356 prediction for the first index of stabilization. -/
theorem main :
    ∀ n : ℕ, IsLeast {m : ℕ | n ≤ m ∧ ∀ j ≥ m, count j n = count m n}
      (predictedStart n) := by
  sorry

end OMA.S_oeis_a092097
