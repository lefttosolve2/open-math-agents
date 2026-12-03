import OMAStatements.S_mo_299405
import Mathlib

open OMA.S_mo_299405

theorem OMA.solution : type_of% @OMA.S_mo_299405.main := by
  intro n x
  have hsqrt : Real.sqrt (2 * Real.pi) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  have hterm : ∀ i, Real.log (density (x i)) =
      -(x i) ^ 2 / 2 - Real.log (Real.sqrt (2 * Real.pi)) := fun i => by
    unfold density
    rw [Real.log_div (ne_of_gt (Real.exp_pos _)) hsqrt, Real.log_exp]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.sum_div, ← Finset.sum_neg_distrib]
  ring
