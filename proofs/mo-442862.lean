import OMAStatements.S_mo_442862
import Mathlib

open OMA.S_mo_442862


theorem OMA.solution : type_of% @OMA.S_mo_442862.main := by
  intro E _ _ Y V hY hV h0
  have hVc : ∀ s t, V s = V t :=
    is_const_of_deriv_eq_zero (fun t => (hV t).differentiableAt) (fun t => (hV t).deriv)
  have hV0 : ∀ t, V t = 0 := fun t => (hVc t 0).trans (h0 0 le_rfl)
  refine ⟨hV0, ?_⟩
  exact is_const_of_deriv_eq_zero (fun t => (hY t).differentiableAt)
    (fun t => by rw [(hY t).deriv, hV0])
