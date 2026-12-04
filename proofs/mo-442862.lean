import OMAStatements.S_mo_442862
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_442862.main := by
  intro E _ _ Y V hY hV hV0
  have hVc : ∀ t, V t = 0 := by
    intro t
    have h : V t = V 0 :=
      is_const_of_deriv_eq_zero (f := V) (fun x => (hV x).differentiableAt)
        (fun x => (hV x).deriv) t 0
    rw [h]
    exact hV0 0 le_rfl
  refine ⟨hVc, fun s t => ?_⟩
  exact is_const_of_deriv_eq_zero (f := Y) (fun x => (hY x).differentiableAt)
    (fun x => by rw [(hY x).deriv, hVc x]) s t
