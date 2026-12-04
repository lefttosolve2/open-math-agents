import OMAStatements.S_mo_299405
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_299405.main := by
  intro n x
  have h : ∀ y : ℝ, Real.log (OMA.S_mo_299405.density y)
      = -y^2/2 - Real.log (Real.sqrt (2*Real.pi)) := by
    intro y
    unfold OMA.S_mo_299405.density
    rw [Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp]
  simp only [h]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.sum_div, Finset.sum_neg_distrib]
  ring
