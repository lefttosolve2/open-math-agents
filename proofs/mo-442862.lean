import OMAStatements.S_mo_442862

namespace OMA.P_mo_442862

theorem solution : type_of% @OMA.S_mo_442862.main := by
  intro E _ _ Y V hY hV hnonneg
  have hVconst : ∀ t : ℝ, V t = 0 := by
    intro t
    have hEq := is_const_of_deriv_eq_zero (fun s => (hV s).differentiableAt)
      (fun s => (hV s).deriv) t 0
    rw [hEq, hnonneg 0 le_rfl]
  refine ⟨hVconst, fun s t => ?_⟩
  exact is_const_of_deriv_eq_zero (fun u => (hY u).differentiableAt)
    (fun u => by rw [(hY u).deriv, hVconst u]) s t

end OMA.P_mo_442862

theorem OMA.solution : type_of% @OMA.S_mo_442862.main :=
  OMA.P_mo_442862.solution
