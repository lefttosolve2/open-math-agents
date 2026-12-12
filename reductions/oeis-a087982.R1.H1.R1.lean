import OMAReductions.R_oeis_a087982_R1
import Mathlib

/-! Split at the least admissible n. -/

namespace OMA.R_oeis_a087982_R1_H1_R1

open OMA.S_oeis_a087982

def H1 : Prop := ∀ n : ℕ, 5 ≤ n → n = 5 → (kraeuterMatrix n).permanent ∈
        {p : ℤ | ∃ A : Matrix (Fin n) (Fin n) ℤ,
          (∀ i j, A i j = 1 ∨ A i j = -1) ∧ A.det ≠ 0 ∧ A.permanent = p}
def H2 : Prop := ∀ n : ℕ, 5 ≤ n → n ≠ 5 → (kraeuterMatrix n).permanent ∈
        {p : ℤ | ∃ A : Matrix (Fin n) (Fin n) ℤ,
          (∀ i j, A i j = 1 ∨ A i j = -1) ∧ A.det ≠ 0 ∧ A.permanent = p}
theorem main : H1 → H2 → OMA.R_oeis_a087982_R1.H1 := by
  intro hA hB n hn
  by_cases h : n = 5
  · exact hA n hn h
  · exact hB n hn h
end OMA.R_oeis_a087982_R1_H1_R1
