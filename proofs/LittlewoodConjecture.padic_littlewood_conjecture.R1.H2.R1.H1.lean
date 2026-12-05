import OMAReductions.R_LittlewoodConjecture_padic_littlewood_conjecture_R1_H2_R1

/-! The valuation-power inequalities give arbitrarily small terms on every tail. -/

open Filter

private lemma reciprocal_nat_below {δ : ℝ} (hδ : 0 < δ) :
    ∃ k : ℕ, 1 ≤ k ∧ (1 : ℝ) / k < δ := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((1 : ℝ) / δ)
  have hkR : (0 : ℝ) < k := (div_pos zero_lt_one hδ).trans hk
  have hkN : 0 < k := by exact_mod_cast hkR
  refine ⟨k, hkN, (div_lt_iff₀ hkR).mpr ?_⟩
  simpa only [mul_comm δ (k : ℝ)] using (div_lt_iff₀ hδ).mp hk

private lemma norm_of_pos_nat (p n : ℕ) (hn : 0 < n) :
    (padicNorm p (n : ℚ) : ℝ) = ((p : ℝ) ^ (padicValNat p n))⁻¹ := by
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [padicNorm.eq_zpow_of_nonzero hnq, padicValRat.of_nat, zpow_neg]

theorem OMA.solution : OMA.R_LittlewoodConjecture_padic_littlewood_conjecture_R1_H2_R1.H1 := by
  intro values α p hp lower
  obtain ⟨ε, hε, htail⟩ := lower
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp htail
  obtain ⟨m, hm, hmε⟩ := reciprocal_nat_below hε
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hscale (n : ℕ) (hn : N₀ ≤ n) :
      (1 : ℝ) ≤ m * ((n : ℝ) * distToNearestInt (n * α)) := by
    have he := (div_lt_iff₀ hmR).mp (hmε.trans_le (hN₀ n hn))
    simpa only [mul_comm (m : ℝ)] using he.le
  let u : ℕ → ℝ := fun n => n * padicNorm p n * distToNearestInt (n * α)
  have small {δ : ℝ} (hδ : 0 < δ) (N : ℕ) : ∃ n ≥ N, u n < δ := by
    obtain ⟨k, hk, hkδ⟩ := reciprocal_nat_below hδ
    obtain ⟨n, hn, hv⟩ := values α p hp ⟨m, N₀, hm, hscale⟩ k (max N 1) hk
    have hn0 : 0 < n := (le_max_right N 1).trans hn
    have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hpv : (0 : ℝ) < (p : ℝ) ^ padicValNat p n := pow_pos hpR _
    refine ⟨n, (le_max_left N 1).trans hn, ?_⟩
    calc
      u n = ((n : ℝ) * distToNearestInt (n * α)) / ((p : ℝ) ^ padicValNat p n) := by
        simp only [u, norm_of_pos_nat p n hn0, div_eq_mul_inv]
        ring
      _ < (1 : ℝ) / k :=
        (div_lt_div_iff₀ hpv hkR).mpr (by simpa [mul_comm (k : ℝ)] using hv)
      _ < δ := hkδ
  have nonneg : ∀ n, 0 ≤ u n := by
    intro n
    have hpN : (0 : ℝ) ≤ padicNorm p (n : ℚ) := by exact_mod_cast padicNorm.nonneg (p := p) n
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hpN) (distToNearestInt_nonneg _)
  change atTop.liminf u = 0
  let B : Set ℝ := {b | ∀ᶠ n in atTop, b ≤ u n}
  have hzero : 0 ∈ B := Eventually.of_forall nonneg
  have hupper : ∀ b ∈ B, b ≤ 0 := by
    intro b hb
    by_contra! hpos
    obtain ⟨N, hN⟩ := eventually_atTop.mp hb
    obtain ⟨n, hn, hsmall⟩ := small hpos N
    exact (not_lt_of_ge (hN n hn)) hsmall
  rw [liminf_eq]
  exact le_antisymm (csSup_le ⟨0, hzero⟩ hupper) (le_csSup ⟨0, hupper⟩ hzero)
