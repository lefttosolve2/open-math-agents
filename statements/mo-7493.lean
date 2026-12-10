import Mathlib

namespace OMA.S_mo_7493

/-!
MathOverflow 7493: A riddle about zeros, ones and minus-ones
https://mathoverflow.net/questions/7493

Consider the 2^n × n matrix whose rows are all vectors in {-1, 1}^n.
If some entries are maliciously replaced by zeros, there still remains
a nonempty subset of rows whose sum is the all-zero vector.
-/

theorem main :
    ∀ (n : ℕ) (A : (Fin n → Bool) → (Fin n → ℤ)),
      (∀ v i, A v i = 0 ∨ A v i = if v i then 1 else -1) →
      ∃ S : Finset (Fin n → Bool), S.Nonempty ∧ ∑ v ∈ S, A v = 0 := by
  sorry

end OMA.S_mo_7493
