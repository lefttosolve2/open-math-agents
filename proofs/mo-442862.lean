import OMAStatements.S_mo_442862
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_442862.main := by
  intro E _ _ Y V hY hV h0
  have hVc : ∀ s t, V s = V t := fun s t =>
    is_const_of_deriv_eq_zero (fun x => (hV x).differentiableAt) (fun x => (hV x).deriv) s t
  have hVz : ∀ t, V t = 0 := fun t => by rw [hVc t 0]; exact h0 0 le_rfl
  refine ⟨hVz, fun s t => ?_⟩
  exact is_const_of_deriv_eq_zero (fun x => (hY x).differentiableAt)
    (fun x => by rw [(hY x).deriv, hVz]) s t
