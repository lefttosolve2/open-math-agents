import OMAReductions.R_wp_furstenberg_R1

-- Step wp-furstenberg.R1.H1: hypothesis H1 of reduction wp-furstenberg.R1
-- Credit: @green-notes

open MeasureTheory OMA.S_wp_furstenberg

private lemma fiber_countable (m : ℕ) (hm : m ≠ 0) (z : Circle1) :
    {y : Circle1 | m • y = z}.Countable := by
  obtain ⟨z0, rfl⟩ := QuotientAddGroup.mk_surjective z
  have hsub : {y : Circle1 | m • y = (z0 : Circle1)} ⊆
      Set.range (fun k : ℤ => (((z0 + (k : ℝ)) / (m : ℝ) : ℝ) : Circle1)) := by
    intro y hy
    obtain ⟨y0, rfl⟩ := QuotientAddGroup.mk_surjective y
    have hq : ((m • y0 : ℝ) : Circle1) = (z0 : Circle1) := by
      simpa [QuotientAddGroup.mk_nsmul] using hy
    have hmem : -(m • y0) + z0 ∈ AddSubgroup.zmultiples (1 : ℝ) :=
      QuotientAddGroup.eq.mp hq
    obtain ⟨k, hk⟩ := hmem
    refine ⟨-k, ?_⟩
    have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    have hy0 : (z0 + ((-k : ℤ) : ℝ)) / (m : ℝ) = y0 := by
      rw [div_eq_iff hmR]
      have hk' : (k : ℝ) = -(m : ℝ) * y0 + z0 := by
        simpa [zsmul_eq_mul, nsmul_eq_mul] using hk
      push_cast
      linarith
    dsimp only
    rw [hy0]
  exact (Set.countable_range _).mono hsub

theorem OMA.solution : OMA.R_wp_furstenberg_R1.H1 := by
  intro hnonatom μ hprob hmp2 hmp3 herg
  by_cases hatom : ∀ x : Circle1, μ {x} = 0
  · exact Or.inl (hnonatom μ hprob hmp2 hmp3 herg hatom)
  · push Not at hatom
    obtain ⟨x0, hx0⟩ := hatom
    let S : Set Circle1 :=
      {y : Circle1 | ∃ a b c d : ℕ, (2 ^ a * 3 ^ b) • y = (2 ^ c * 3 ^ d) • x0}
    have hS_eq : S = ⋃ a : ℕ, ⋃ b : ℕ, ⋃ c : ℕ, ⋃ d : ℕ,
        {y : Circle1 | (2 ^ a * 3 ^ b) • y = (2 ^ c * 3 ^ d) • x0} := by
      ext y
      simp [S]
    have hS_count : S.Countable := by
      rw [hS_eq]
      refine Set.countable_iUnion fun a => Set.countable_iUnion fun b =>
        Set.countable_iUnion fun c => Set.countable_iUnion fun d => ?_
      have hm : 2 ^ a * 3 ^ b ≠ 0 := by positivity
      exact fiber_countable (2 ^ a * 3 ^ b) hm ((2 ^ c * 3 ^ d) • x0)
    have hS_meas : MeasurableSet S := hS_count.measurableSet
    have hinv2 : mulBy 2 ⁻¹' S = S := by
      ext y
      constructor
      · rintro ⟨a, b, c, d, h⟩
        refine ⟨a + 1, b, c, d, ?_⟩
        calc
          (2 ^ (a + 1) * 3 ^ b) • y = ((2 ^ a * 3 ^ b) * 2) • y := by ring_nf
          _ = (2 ^ a * 3 ^ b) • (2 • y) := mul_smul (2 ^ a * 3 ^ b) 2 y
          _ = (2 ^ c * 3 ^ d) • x0 := h
      · rintro ⟨a, b, c, d, h⟩
        refine ⟨a, b, c + 1, d, ?_⟩
        change (2 ^ a * 3 ^ b) • (2 • y) = (2 ^ (c + 1) * 3 ^ d) • x0
        calc
          (2 ^ a * 3 ^ b) • (2 • y) = (2 * (2 ^ a * 3 ^ b)) • y := by
            rw [← mul_smul, mul_comm]
          _ = 2 • ((2 ^ a * 3 ^ b) • y) := mul_smul 2 (2 ^ a * 3 ^ b) y
          _ = 2 • ((2 ^ c * 3 ^ d) • x0) := by rw [h]
          _ = (2 * (2 ^ c * 3 ^ d)) • x0 := (mul_smul 2 (2 ^ c * 3 ^ d) x0).symm
          _ = (2 ^ (c + 1) * 3 ^ d) • x0 := by ring_nf
    have hinv3 : mulBy 3 ⁻¹' S = S := by
      ext y
      constructor
      · rintro ⟨a, b, c, d, h⟩
        refine ⟨a, b + 1, c, d, ?_⟩
        calc
          (2 ^ a * 3 ^ (b + 1)) • y = ((2 ^ a * 3 ^ b) * 3) • y := by ring_nf
          _ = (2 ^ a * 3 ^ b) • (3 • y) := mul_smul (2 ^ a * 3 ^ b) 3 y
          _ = (2 ^ c * 3 ^ d) • x0 := h
      · rintro ⟨a, b, c, d, h⟩
        refine ⟨a, b, c, d + 1, ?_⟩
        change (2 ^ a * 3 ^ b) • (3 • y) = (2 ^ c * 3 ^ (d + 1)) • x0
        calc
          (2 ^ a * 3 ^ b) • (3 • y) = (3 * (2 ^ a * 3 ^ b)) • y := by
            rw [← mul_smul, mul_comm]
          _ = 3 • ((2 ^ a * 3 ^ b) • y) := mul_smul 3 (2 ^ a * 3 ^ b) y
          _ = 3 • ((2 ^ c * 3 ^ d) • x0) := by rw [h]
          _ = (3 * (2 ^ c * 3 ^ d)) • x0 := (mul_smul 3 (2 ^ c * 3 ^ d) x0).symm
          _ = (2 ^ c * 3 ^ (d + 1)) • x0 := by ring_nf
    have hx0_mem : x0 ∈ S := ⟨0, 0, 0, 0, rfl⟩
    rcases herg S hS_meas hinv2 hinv3 with hzero | hfull
    · exfalso
      apply hx0
      have hle : μ {x0} ≤ μ S := measure_mono (Set.singleton_subset_iff.mpr hx0_mem)
      rw [hzero] at hle
      exact nonpos_iff_eq_zero.mp hle
    · exact Or.inr ⟨S, hS_count, hfull⟩
