import OMAStatements.S_mse_403891
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_403891.main := by
  intro n x hx
  have hr : ∑ i, x (Fin.rev i) / x i = ∑ i, x i / x (Fin.rev i) :=
    Fintype.sum_equiv Fin.revPerm _ _ (fun i => by simp [Fin.revPerm_apply])
  have h2 : ∀ i, (2 : ℝ) ≤ x i / x (Fin.rev i) + x (Fin.rev i) / x i := by
    intro i
    have ha := hx i
    have hb := hx (Fin.rev i)
    rw [div_add_div _ _ hb.ne' ha.ne', le_div_iff₀ (mul_pos hb ha)]
    nlinarith [sq_nonneg (x i - x (Fin.rev i))]
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => h2 i)
  rw [Finset.sum_add_distrib, hr] at hs
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  linarith
