import OMAStatements.S_mse_2552431
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2552431.main := by
  intro a b c ha h
  have hd : 0 ≤ discrim a b c := by
    rw [discrim]
    by_contra hd
    push_neg at hd
    nlinarith [sq_nonneg (2 * a + 7 * b), sq_nonneg (2 * c - b)]
  obtain ⟨x, hx⟩ := exists_quadratic_eq_zero ha ⟨Real.sqrt (discrim a b c), (Real.mul_self_sqrt hd).symm⟩
  exact ⟨x, by linear_combination hx⟩
