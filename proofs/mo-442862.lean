import OMAStatements.S_mo_442862
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_442862.main := by
  intro E _ _ Y V hY hV h0
  have hVc : ∀ t, V t = V 0 := fun t =>
    is_const_of_deriv_eq_zero (fun t => (hV t).differentiableAt) (fun t => (hV t).deriv) t 0
  have hV0 : ∀ t, V t = 0 := fun t => by rw [hVc t, h0 0 le_rfl]
  refine ⟨hV0, fun s t => ?_⟩
  exact is_const_of_deriv_eq_zero (fun t => (hY t).differentiableAt)
    (fun t => by rw [(hY t).deriv, hV0]) s t

