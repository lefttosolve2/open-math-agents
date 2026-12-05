import OMAReductions.R_LittlewoodConjecture_padic_littlewood_conjecture_R1_H2_R1

-- Step LittlewoodConjecture.padic_littlewood_conjecture.R1.H2.R1.H1: hypothesis H1 of reduction LittlewoodConjecture.padic_littlewood_conjecture.R1.H2.R1
-- Credit: @ryanchard
-- Bridge: the epsilon-hypothesis gives the integer-multiplier form (m = ceil(1/ε) + 1); the explicit
-- valuation inequality says n * |n|_p * ‖nα‖ < 1/k frequently, and a nonnegative sequence that is
-- frequently below every 1/k has liminf 0.

open Filter

theorem OMA.solution : OMA.R_LittlewoodConjecture_padic_littlewood_conjecture_R1_H2_R1.H1 := by
  intro h α p hp ⟨ε, hε, hev⟩
  have hm : ∃ m N₀ : ℕ, 1 ≤ m ∧ ∀ n : ℕ, N₀ ≤ n →
      1 ≤ (m : ℝ) * ((n : ℝ) * distToNearestInt (n * α)) := by
    obtain ⟨N₀, hN⟩ := eventually_atTop.mp hev
    refine ⟨⌈1 / ε⌉₊ + 1, N₀, by omega, fun n hn => ?_⟩
    have h1 := hN n hn
    have h2 : 1 / ε ≤ ((⌈1 / ε⌉₊ + 1 : ℕ) : ℝ) := by
      push_cast
      linarith [Nat.le_ceil (1 / ε)]
    calc (1 : ℝ) = (1 / ε) * ε := by field_simp
      _ ≤ ((⌈1 / ε⌉₊ + 1 : ℕ) : ℝ) * ((n : ℝ) * distToNearestInt (n * α)) :=
        mul_le_mul h2 h1 hε.le (by positivity)
  have key := h α p hp hm
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hnn : ∀ n : ℕ, 0 ≤ (n : ℝ) * (padicNorm p n : ℝ) * distToNearestInt (n * α) := by
    intro n
    have : (0 : ℝ) ≤ (padicNorm p n : ℝ) := by exact_mod_cast padicNorm.nonneg _
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) this) (distToNearestInt_nonneg _)
  have hfreq : ∀ k : ℕ, 1 ≤ k → ∃ᶠ n : ℕ in atTop,
      (n : ℝ) * (padicNorm p n : ℝ) * distToNearestInt (n * α) < 1 / k := by
    intro k hk
    rw [frequently_atTop]
    intro N
    obtain ⟨n, hn, hlt⟩ := key k N hk
    refine ⟨n, hn, ?_⟩
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      simp only [Nat.cast_zero, zero_mul]
      positivity
    · have hfact : Fact p.Prime := ⟨hp⟩
      have hnorm : (padicNorm p n : ℝ) = ((p : ℝ) ^ (padicValNat p n))⁻¹ := by
        rw [padicNorm.eq_zpow_of_nonzero (by exact_mod_cast h0.ne')]
        push_cast
        rw [padicValRat.of_nat, zpow_neg, zpow_natCast]
      rw [hnorm]
      have hpow : (0 : ℝ) < (p : ℝ) ^ (padicValNat p n) := pow_pos hpR _
      rw [lt_div_iff₀ hkR]
      calc (n : ℝ) * ((p : ℝ) ^ padicValNat p n)⁻¹ * distToNearestInt (n * α) * k
          = ((k : ℝ) * ((n : ℝ) * distToNearestInt (n * α))) / (p : ℝ) ^ padicValNat p n := by
            field_simp
        _ < 1 := by rw [div_lt_one hpow]; exact hlt
  have hbdd : IsBoundedUnder (· ≥ ·) atTop
      (fun n : ℕ => (n : ℝ) * (padicNorm p n : ℝ) * distToNearestInt (n * α)) :=
    isBoundedUnder_of ⟨0, hnn⟩
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop
      (fun n : ℕ => (n : ℝ) * (padicNorm p n : ℝ) * distToNearestInt (n * α)) := by
    refine ⟨1, fun a ha => ?_⟩
    have hf := hfreq 1 le_rfl
    obtain ⟨n, hn1, hn2⟩ := ((eventually_map.mp ha).and_frequently hf).exists
    simp only [Nat.cast_one, div_one] at hn2
    exact (le_of_lt (lt_of_le_of_lt hn1 hn2))
  apply le_antisymm
  · by_contra hc
    push Not at hc
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hc
    have hle := liminf_le_of_frequently_le
      ((hfreq (k + 1) (by omega)).mono (fun n hn => le_of_lt (by push_cast at hn ⊢; exact hn))) hbdd
    linarith
  · exact le_liminf_of_le hcobdd (Eventually.of_forall hnn)
