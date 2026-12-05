import OMAStatements.S_mo_442862
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_442862.main := by
  intro E _ _ Y V hY hV hnonneg
  have hzero (t : ℝ) : V t = 0 :=
    (is_const_of_deriv_eq_zero (fun x => (hV x).differentiableAt)
      (fun x => (hV x).deriv) t 0).trans (hnonneg 0 le_rfl)
  exact ⟨hzero, is_const_of_deriv_eq_zero (fun x => (hY x).differentiableAt)
    (fun x => (hY x).deriv.trans (hzero x))⟩
