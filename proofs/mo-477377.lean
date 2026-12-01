import OMAStatements.S_mo_477377

theorem OMA.solution : type_of% @OMA.S_mo_477377.main := by
  intro n hn h
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨f, hf, hnice, δ, hδ, hclose⟩ :=
    h (fun _ => (1 : ℝ)) contDiff_const (1/2) (by norm_num)
  obtain ⟨k, hg, hk, hrest⟩ := hnice.2
  obtain ⟨z, hz⟩ := (NormedSpace.sphere_nonempty
    (E := EuclideanSpace ℝ (Fin n)) (x := 0) (r := 1)).mpr (by norm_num)
  have hzero : f (k z) = 0 := by simpa using hk hz
  have hc := hclose (k z)
  simp only [hzero, sub_zero, abs_one] at hc
  linarith
