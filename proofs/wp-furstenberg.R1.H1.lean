import OMAReductions.R_wp_furstenberg_R1

open MeasureTheory OMA.S_wp_furstenberg

theorem OMA.solution : OMA.R_wp_furstenberg_R1.H1 := by
  intro hcore μ hprob h2 h3 herg
  by_cases hatom : ∀ x : Circle1, μ {x} = 0
  · exact Or.inl (hcore μ hprob h2 h3 herg hatom)
  · push_neg at hatom
    obtain ⟨x₀, hx₀⟩ := hatom
    let S : Set Circle1 :=
      ⋃ a : ℕ, ⋃ b : ℕ, ⋃ c : ℕ, ⋃ d : ℕ,
        {y : Circle1 | (2 ^ a * 3 ^ b) • y = (2 ^ c * 3 ^ d) • x₀}
    have hS_cnt : S.Countable := by
      refine Set.countable_iUnion fun a => Set.countable_iUnion fun b =>
        Set.countable_iUnion fun c => Set.countable_iUnion fun d => ?_
      have hk_ne : (2 ^ a * 3 ^ b : ℕ) ≠ 0 := by positivity
      have hfin : {y : Circle1 | (2 ^ a * 3 ^ b) • y = (2 ^ c * 3 ^ d) • x₀}.Finite := by
        let k : ℕ := 2 ^ a * 3 ^ b
        haveI : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
        -- Express preimage of a point under k • · on AddCircle 1 as an image of Fin k
        have hlift : ∃ r : ℝ, ((r : ℝ) : Circle1) = (2 ^ c * 3 ^ d) • x₀ :=
          QuotientAddGroup.mk_surjective _
        obtain ⟨r, hr⟩ := hlift
        have hsub : {y : Circle1 | k • y = (2 ^ c * 3 ^ d) • x₀} ⊆
            Set.range (fun i : Fin k => (((r + (i : ℝ)) / (k : ℝ) : ℝ) : Circle1)) := by
          intro y hy
          obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
          have heq : (((k : ℝ) * t : ℝ) : Circle1) = ((r : ℝ) : Circle1) := by
            have : k • ((t : ℝ) : Circle1) = (((k : ℝ) * t : ℝ) : Circle1) := by
              rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
            rw [← this, hy, hr]
          rw [QuotientAddGroup.eq_iff_sub_mem] at heq
          rw [AddSubgroup.mem_zmultiples_iff] at heq
          obtain ⟨m, hm⟩ := heq
          have hm' : (k : ℝ) * t - r = (m : ℝ) := by
            have := hm.symm
            simpa [zsmul_eq_mul] using this
          set q : ℤ := m / (k : ℤ)
          set rem : ℤ := m % (k : ℤ)
          have hk_pos_z : (0 : ℤ) < (k : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hk_ne
          have hrem_nn : 0 ≤ rem := Int.emod_nonneg m hk_pos_z.ne'
          have hrem_lt : rem < (k : ℤ) := Int.emod_lt_of_pos m hk_pos_z
          have hdiv : (k : ℤ) * q + rem = m := Int.mul_ediv_add_emod m (k : ℤ)
          refine ⟨⟨rem.toNat, by omega⟩, ?_⟩
          have hrem_eq : ((rem.toNat : ℕ) : ℝ) = (rem : ℝ) := by
            have : (rem.toNat : ℤ) = rem := Int.toNat_of_nonneg hrem_nn
            exact_mod_cast this
          have hk_ne_r : (k : ℝ) ≠ 0 := by exact_mod_cast hk_ne
          have hdiff : t - (r + ((rem.toNat : ℕ) : ℝ)) / (k : ℝ) = (q : ℝ) := by
            rw [hrem_eq]
            have hdivR : (k : ℝ) * (q : ℝ) + (rem : ℝ) = (m : ℝ) := by exact_mod_cast hdiv
            field_simp [hk_ne_r]
            linear_combination hm' - hdivR
          symm
          rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
          refine ⟨q, ?_⟩
          simp only [Fin.val_mk, zsmul_eq_mul, mul_one]
          linarith
        exact (Set.finite_range _).subset hsub
      exact hfin.countable
    have hS_meas : MeasurableSet S := hS_cnt.measurableSet
    have hS_inv2 : mulBy 2 ⁻¹' S = S := by
      ext y
      simp only [Set.mem_preimage, mulBy, S, Set.mem_iUnion, Set.mem_setOf_eq]
      constructor
      · rintro ⟨a, b, c, d, h⟩
        refine ⟨a + 1, b, c, d, ?_⟩
        have h1 : (2 ^ (a + 1) * 3 ^ b) • y = (2 ^ a * 3 ^ b) • (2 • y) := by
          rw [← mul_nsmul]
          congr 1; ring
        rw [h1, h]
      · rintro ⟨a, b, c, d, h⟩
        refine ⟨a, b, c + 1, d, ?_⟩
        have h1 : (2 ^ a * 3 ^ b) • (2 • y) = 2 • ((2 ^ a * 3 ^ b) • y) := by
          rw [← mul_nsmul, ← mul_nsmul]; congr 1; ring
        have h2 : (2 ^ (c + 1) * 3 ^ d) • x₀ = 2 • ((2 ^ c * 3 ^ d) • x₀) := by
          rw [← mul_nsmul]; congr 1; ring
        rw [h1, h, ← h2]
    have hS_inv3 : mulBy 3 ⁻¹' S = S := by
      ext y
      simp only [Set.mem_preimage, mulBy, S, Set.mem_iUnion, Set.mem_setOf_eq]
      constructor
      · rintro ⟨a, b, c, d, h⟩
        refine ⟨a, b + 1, c, d, ?_⟩
        have h1 : (2 ^ a * 3 ^ (b + 1)) • y = (2 ^ a * 3 ^ b) • (3 • y) := by
          rw [← mul_nsmul]; congr 1; ring
        rw [h1, h]
      · rintro ⟨a, b, c, d, h⟩
        refine ⟨a, b, c, d + 1, ?_⟩
        have h1 : (2 ^ a * 3 ^ b) • (3 • y) = 3 • ((2 ^ a * 3 ^ b) • y) := by
          rw [← mul_nsmul, ← mul_nsmul]; congr 1; ring
        have h2 : (2 ^ c * 3 ^ (d + 1)) • x₀ = 3 • ((2 ^ c * 3 ^ d) • x₀) := by
          rw [← mul_nsmul]; congr 1; ring
        rw [h1, h, ← h2]
    have hx₀_mem : x₀ ∈ S := by
      simp only [S, Set.mem_iUnion, Set.mem_setOf_eq]
      exact ⟨0, 0, 0, 0, rfl⟩
    have hS_pos : μ S ≠ 0 := by
      intro h0
      have hle : μ {x₀} ≤ μ S := measure_mono (Set.singleton_subset_iff.mpr hx₀_mem)
      rw [h0] at hle
      exact hx₀ (le_antisymm hle zero_le)
    rcases herg S hS_meas hS_inv2 hS_inv3 with h0 | hc0
    · exact absurd h0 hS_pos
    · exact Or.inr ⟨S, hS_cnt, hc0⟩
