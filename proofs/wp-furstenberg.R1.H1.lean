import OMAReductions.R_wp_furstenberg_R1

open MeasureTheory OMA.S_wp_furstenberg

private lemma countable_nsmul_preimage (n : ℕ) (hn : n ≠ 0) (z : Circle1) :
    {y : Circle1 | n • y = z}.Countable := by
  obtain ⟨t₀, rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℝ)) z
  let f : ℤ → Circle1 := fun k => ((t₀ + (k : ℝ)) / (n : ℝ) : ℝ)
  refine (Set.countable_range f).mono ?_
  intro y hy
  simp only [Set.mem_ofPred_eq] at hy
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℝ)) y
  change (n • (t : Circle1)) = (t₀ : Circle1) at hy
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq] at hy
  rcases hy with ⟨k, hk⟩
  refine ⟨-k, ?_⟩
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have ht : (t₀ + ((-k : ℤ) : ℝ)) / (n : ℝ) = t := by
    have hk' : (k : ℝ) = -(n • t) + t₀ := by simpa [zsmul_eq_mul] using hk
    rw [nsmul_eq_mul] at hk'
    push_cast
    field_simp [hnR]
    linarith
  change (((t₀ + ((-k : ℤ) : ℝ)) / (n : ℝ) : ℝ) : Circle1) = (t : Circle1)
  rw [ht]

theorem OMA.solution : OMA.R_wp_furstenberg_R1.H1 := by
  intro h μ hprob h2 h3 herg
  by_cases hatom : ∀ x : Circle1, μ {x} = 0
  · exact Or.inl (h μ hprob h2 h3 herg hatom)
  · rcases not_forall.mp hatom with ⟨x₀, hx₀⟩
    let S : Set Circle1 := {y | ∃ a b c d : ℕ, (2 ^ a * 3 ^ b) • y = (2 ^ c * 3 ^ d) • x₀}
    have hS_eq : S = ⋃ a : ℕ, ⋃ b : ℕ, ⋃ c : ℕ, ⋃ d : ℕ,
        {y : Circle1 | (2 ^ a * 3 ^ b) • y = (2 ^ c * 3 ^ d) • x₀} := by
      ext y
      simp [S]
    have hS_count : S.Countable := by
      rw [hS_eq]
      refine Set.countable_iUnion fun a => Set.countable_iUnion fun b =>
        Set.countable_iUnion fun c => Set.countable_iUnion fun d => ?_
      exact countable_nsmul_preimage (2 ^ a * 3 ^ b) (by positivity) ((2 ^ c * 3 ^ d) • x₀)
    have hS_meas : MeasurableSet S := hS_count.measurableSet
    have hS2 : mulBy 2 ⁻¹' S = S := by
      ext y
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, mulBy, S]
      constructor
      · rintro ⟨a, b, c, d, habcd⟩
        refine ⟨a + 1, b, c, d, ?_⟩
        rw [smul_smul] at habcd
        have hmul : 2 ^ (a + 1) * 3 ^ b = 2 ^ a * 3 ^ b * 2 := by ring
        rw [hmul]
        exact habcd
      · rintro ⟨a, b, c, d, habcd⟩
        refine ⟨a, b, c + 1, d, ?_⟩
        have h1 : (2 ^ a * 3 ^ b) • (2 • y) = 2 • ((2 ^ a * 3 ^ b) • y) := by
          rw [smul_smul, smul_smul]
          congr 1
          ring
        have h2' : 2 • ((2 ^ c * 3 ^ d) • x₀) = (2 ^ (c + 1) * 3 ^ d) • x₀ := by
          rw [smul_smul]
          congr 1
          ring
        rw [h1, habcd, h2']
    have hS3 : mulBy 3 ⁻¹' S = S := by
      ext y
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, mulBy, S]
      constructor
      · rintro ⟨a, b, c, d, habcd⟩
        refine ⟨a, b + 1, c, d, ?_⟩
        rw [smul_smul] at habcd
        have hmul : 2 ^ a * 3 ^ (b + 1) = 2 ^ a * 3 ^ b * 3 := by ring
        rw [hmul]
        exact habcd
      · rintro ⟨a, b, c, d, habcd⟩
        refine ⟨a, b, c, d + 1, ?_⟩
        have h1 : (2 ^ a * 3 ^ b) • (3 • y) = 3 • ((2 ^ a * 3 ^ b) • y) := by
          rw [smul_smul, smul_smul]
          congr 1
          ring
        have h3' : 3 • ((2 ^ c * 3 ^ d) • x₀) = (2 ^ c * 3 ^ (d + 1)) • x₀ := by
          rw [smul_smul]
          congr 1
          ring
        rw [h1, habcd, h3']
    have hx₀S : x₀ ∈ S := ⟨0, 0, 0, 0, rfl⟩
    have hμS : μ S ≠ 0 := by
      intro h0
      apply hx₀
      have hle : μ {x₀} ≤ μ S := measure_mono (Set.singleton_subset_iff.mpr hx₀S)
      rw [h0] at hle
      exact nonpos_iff_eq_zero.mp hle
    rcases herg S hS_meas hS2 hS3 with h0 | hc
    · exact absurd h0 hμS
    · exact Or.inr ⟨S, hS_count, hc⟩
