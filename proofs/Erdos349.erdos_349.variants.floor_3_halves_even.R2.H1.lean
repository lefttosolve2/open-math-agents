import OMAReductions.R_Erdos349_erdos_349_variants_floor_3_halves_even_R2

-- Step Erdos349.erdos_349.variants.floor_3_halves_even.R2.H1
/-! `n = 2`: `⌊(3/2) ^ 2⌋ = ⌊9/4⌋ = 2` is even. -/

theorem OMA.solution : OMA.R_Erdos349_erdos_349_variants_floor_3_halves_even_R2.H1 := by
  refine ⟨2, ?_⟩
  show Even ⌊(3 / 2 : ℝ) ^ 2⌋
  have h : ⌊(3 / 2 : ℝ) ^ 2⌋ = 2 := by
    rw [Int.floor_eq_iff]
    norm_num
  rw [h]
  exact even_two
