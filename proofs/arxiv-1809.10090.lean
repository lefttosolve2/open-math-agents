import OMAStatements.S_arxiv_1809_10090

open OMA.S_arxiv_1809_10090

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_10090.main := by
  intro ι U W _ _ _ _ _ I B root weight d basis horth hroot hweight
  refine ⟨fun i => hweight.1 i,?_⟩
  intro i j
  change B ((weight i).1,0) (basis j,0) = _
  have h := hweight.2 i j
  rw [hroot j] at h
  have e : weight i = ((weight i).1,0) + (0,(weight i).2) := by
    ext <;> simp
  rw [e, map_add, LinearMap.add_apply, horth, add_zero] at h
  simpa only [Subtype.ext_iff] using h
