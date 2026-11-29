import OMAReductions.R_Green4_large_green_4_R2

theorem OMA.solution : OMA.R_Green4_large_green_4_R2.H1 := by
  intro n x I a ha b hb hab
  obtain ⟨-, hadisj⟩ := ha
  obtain ⟨hbx, -⟩ := hb
  obtain ⟨habx, -⟩ := hab
  have hmem : (a * b).val x ∈ I.image a := ⟨b.val x, hbx, rfl⟩
  exact Set.disjoint_left.mp hadisj hmem habx
