import OMAStatements.S_mo_442862
import Mathlib

-- V has zero derivative, so it is constant and equals V 0 = 0. Then Y has zero
-- derivative and is constant.

theorem OMA.solution : type_of% @OMA.S_mo_442862.main := by
  intro E _ _ Y V hY hV h0
  have hVc : ∀ t, V t = 0 := by
    intro t
    have := is_const_of_deriv_eq_zero (fun t => (hV t).differentiableAt)
      (fun t => (hV t).deriv) t 0
    rw [this]
    exact h0 0 le_rfl
  refine ⟨hVc, fun s t => ?_⟩
  exact is_const_of_deriv_eq_zero (fun t => (hY t).differentiableAt)
    (fun t => by rw [(hY t).deriv, hVc t]) s t
