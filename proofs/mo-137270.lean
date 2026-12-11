import OMAStatements.S_mo_137270

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_137270.main) := by
  rintro ⟨R, hR⟩
  have hA : OMA.S_mo_137270.A (fun _ : ℝ => (0 : ℝ)) = OMA.S_mo_137270.A (fun _ : ℝ => (1 : ℝ)) := by
    simp [OMA.S_mo_137270.A]
  let x0 : OMA.S_mo_137270.Ω := ⟨0, by norm_num⟩
  have h0 := hR (fun _ => 0) contDiff_const x0
  have h1 := hR (fun _ => 1) contDiff_const x0
  rw [hA] at h0
  linarith
