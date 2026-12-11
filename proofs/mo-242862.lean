import OMAStatements.S_mo_242862

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_242862.main := fun μ _ h t => by
  rw [integral_congr_ae (h.mono fun x hx => show _ = (fun _ => (1:ℂ)) x by simp [hx])]
  simp
