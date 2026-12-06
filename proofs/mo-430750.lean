import OMAStatements.S_mo_430750

open OMA.S_mo_430750

/-- Proof that quasi-isometric embeddings reflect closeness (so they are monomorphisms in QMet),
whereas coarsely Lipschitz maps need not (e.g., collapsing `id` and `0` via the zero map). -/
theorem OMA.solution : type_of% @OMA.S_mo_430750.main := by
  constructor
  · intro W X Y _ _ f g h ⟨_, A, B, hA, _, hlow⟩ ⟨C, hC⟩
    refine ⟨A * C + B, fun w => ?_⟩
    have h1 : dist (f w) (g w) ≤ A * dist (h (f w)) (h (g w)) + B := hlow (f w) (g w)
    have h2 : A * dist (h (f w)) (h (g w)) ≤ A * C :=
      mul_le_mul_of_nonneg_left (hC w) (le_trans zero_le_one hA)
    linarith
  · refine ⟨id, fun _ => 0, fun _ => 0, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨1, 0, le_rfl, le_rfl, fun x y => ?_⟩
      simp
    · refine ⟨1, 0, le_rfl, le_rfl, fun x y => ?_⟩
      simp [dist_nonneg]
    · refine ⟨1, 0, le_rfl, le_rfl, fun x y => ?_⟩
      simp [dist_nonneg]
    · refine ⟨0, fun x => ?_⟩
      simp
    · rintro ⟨C, hC⟩
      have h1 : dist (max C 0 + 1 : ℝ) 0 ≤ C := hC (max C 0 + 1)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith [le_max_right C 0])] at h1
      linarith [le_max_left C 0]
