import OMAStatements.S_mo_430750

theorem OMA.solution : type_of% @OMA.S_mo_430750.main := by
  constructor
  · intro W X Y _ _ f g h hQE hClose
    rcases hQE with ⟨_, A, B, hA, hB, hlow⟩
    rcases hClose with ⟨C, hC⟩
    refine ⟨A * C + B, fun w => ?_⟩
    have h1 := hlow (f w) (g w)
    have h2 : dist (h (f w)) (h (g w)) ≤ C := hC w
    have hA0 : 0 ≤ A := by linarith
    nlinarith
  · refine ⟨id, fun _ => 0, fun _ => 0, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨1, 0, le_refl 1, le_refl 0, fun x y => by simp⟩
    · refine ⟨1, 0, le_refl 1, le_refl 0, fun x y => by simp [dist_nonneg]⟩
    · refine ⟨1, 0, le_refl 1, le_refl 0, fun x y => by simp [dist_nonneg]⟩
    · refine ⟨0, fun x => by simp⟩
    · rintro ⟨C, hC⟩
      have h := hC (|C| + 1)
      simp only [id_eq, Real.dist_eq, sub_zero] at h
      have hpos : 0 ≤ |C| + 1 := by positivity
      rw [abs_of_nonneg hpos] at h
      linarith [le_abs_self C]
