import OMAReductions.R_Erdos972_erdos_972_R2

theorem OMA.solution : OMA.R_Erdos972_erdos_972_R2.H3 := by
  intro h α hα hirr
  obtain ⟨T, hT, hTp⟩ := h α hα hirr
  refine Set.infinite_of_injOn_mapsTo (f := Prod.fst) ?_ (fun x hx => (hTp x hx).1) hT
  intro x hx y hy hxy
  refine Prod.ext hxy ?_
  rw [(hTp x hx).2, (hTp y hy).2, hxy]
