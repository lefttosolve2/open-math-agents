import OMAStatements.S_mo_442862

theorem OMA.solution : type_of% @OMA.S_mo_442862.main := by
  intro E _ _ Y V hY hV hhalf
  have hv (t : ℝ) : V t = 0 := by
    have hc := is_const_of_deriv_eq_zero (fun s => (hV s).differentiableAt)
      (fun s => (hV s).deriv) t 0
    exact hc.trans (hhalf 0 le_rfl)
  have hy (t : ℝ) : HasDerivAt Y 0 t := by simpa [hv t] using hY t
  exact ⟨hv, fun s t => is_const_of_deriv_eq_zero (fun u => (hy u).differentiableAt)
    (fun u => (hy u).deriv) s t⟩