import OMAReductions.R_wp_furstenberg_R1

-- Step wp-furstenberg.R1.H1: hypothesis H1 of reduction wp-furstenberg.R1
-- Credit: @ryanchard

open MeasureTheory OMA.S_wp_furstenberg

lemma OMA.furst_preimage_sub (n : ℕ) (hn : 0 < n) (y : Circle1) (x : ℝ) (m : ℕ)
    (h : n • y = m • (x : Circle1)) :
    ∃ j : ℤ, y = (((m * x + j) / n : ℝ) : Circle1) := by
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective y
  have h' : (((n : ℝ) * u : ℝ) : Circle1) = (((m : ℝ) * x : ℝ) : Circle1) := by
    have e1 : (((n : ℝ) * u : ℝ) : Circle1) = n • (u : Circle1) := by
      rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
    have e2 : (((m : ℝ) * x : ℝ) : Circle1) = m • (x : Circle1) := by
      rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
    rw [e1, e2]
    exact h
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at h'
  obtain ⟨k, hk⟩ := h'
  refine ⟨-k, ?_⟩
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  congr 1
  simp only [zsmul_eq_mul, mul_one] at hk
  field_simp
  push_cast
  linarith

theorem OMA.solution : OMA.R_wp_furstenberg_R1.H1 := by
  intro hna μ hprob h2 h3 herg
  by_cases hat : ∀ x : Circle1, μ {x} = 0
  · exact Or.inl (hna μ hprob h2 h3 herg hat)
  right
  push_neg at hat
  obtain ⟨x₀, hx₀⟩ := hat
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x₀
  let S : Set Circle1 :=
    {y | ∃ a b c d : ℕ, (2 ^ a * 3 ^ b) • y = (2 ^ c * 3 ^ d) • (x : Circle1)}
  have hSc : S.Countable := by
    let F : ℕ × ℕ × ℕ × ℕ × ℤ → Circle1 := fun t =>
      ((((2 ^ t.2.2.1 * 3 ^ t.2.2.2.1 : ℕ) * x + t.2.2.2.2) /
        (2 ^ t.1 * 3 ^ t.2.1 : ℕ) : ℝ) : Circle1)
    refine (Set.countable_range F).mono ?_
    rintro y ⟨a, b, c, d, hy⟩
    obtain ⟨j, hj⟩ := OMA.furst_preimage_sub (2 ^ a * 3 ^ b) (by positivity) y x
      (2 ^ c * 3 ^ d) hy
    exact ⟨(a, b, c, d, j), hj.symm⟩
  have hSm : MeasurableSet S := hSc.measurableSet
  have hinv : ∀ k : ℕ, (k = 2 ∨ k = 3) → mulBy k ⁻¹' S = S := by
    intro k hk
    have hkp : ∀ a b : ℕ, ∃ a' b' : ℕ, k * (2 ^ a * 3 ^ b) = 2 ^ a' * 3 ^ b' := by
      intro a b
      rcases hk with rfl | rfl
      · exact ⟨a + 1, b, by ring⟩
      · exact ⟨a, b + 1, by ring⟩
    ext y
    simp only [Set.mem_preimage, mulBy, S, Set.mem_setOf_eq]
    constructor
    · rintro ⟨a, b, c, d, h⟩
      obtain ⟨a', b', e⟩ := hkp a b
      refine ⟨a', b', c, d, ?_⟩
      rw [← e, mul_comm, ← smul_smul]
      exact h
    · rintro ⟨a, b, c, d, h⟩
      obtain ⟨c', d', e⟩ := hkp c d
      refine ⟨a, b, c', d', ?_⟩
      rw [smul_smul, mul_comm, ← smul_smul, h, smul_smul, e]
  have hx0S : ({(x : Circle1)} : Set Circle1) ⊆ S := by
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    exact ⟨0, 0, 0, 0, rfl⟩
  refine ⟨S, hSc, ?_⟩
  rcases herg S hSm (hinv 2 (Or.inl rfl)) (hinv 3 (Or.inr rfl)) with h0 | h0
  · exact absurd (measure_mono_null hx0S h0) hx₀
  · exact h0
