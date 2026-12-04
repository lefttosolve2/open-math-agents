import OMAStatements.S_mo_442862

theorem OMA.solution : type_of% @OMA.S_mo_442862.main := by
  intro E _ _ Y V hY hV h0
  have hVc : ∀ t, V t = 0 := fun t => by
    rw [is_const_of_deriv_eq_zero (fun s => (hV s).differentiableAt) (fun s => (hV s).deriv) t 0]
    exact h0 0 le_rfl
  exact ⟨hVc, fun s t => is_const_of_deriv_eq_zero (fun r => (hY r).differentiableAt)
    (fun r => by rw [(hY r).deriv, hVc]) s t⟩
