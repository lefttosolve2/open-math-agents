import OMAStatements.S_mse_595091
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_595091.main := by
  intro n a
  by_contra hcon
  push_neg at hcon
  have h := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty) (fun i _ => hcon i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have hp : ((n : ℝ) + 1) ≠ 0 := by positivity
  push_cast at h
  rw [mul_div_cancel₀ _ hp] at h
  exact lt_irrefl _ h
