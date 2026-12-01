import OMAStatements.S_mo_215466
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_215466.main := by
  intro n r s x hs hball hx
  calc
    (∑ i : Fin n, (x i) ^ 2) ≤ ∑ _i : Fin n, s ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      have h := abs_le.mp (hx i)
      nlinarith [sq_nonneg (x i), sq_nonneg s]
    _ = (n : ℝ) * s ^ 2 := by simp [nsmul_eq_mul]
    _ ≤ r ^ 2 := hball