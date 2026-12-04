import OMAReductions.R_LittlewoodConjecture_padic_littlewood_conjecture_R1_H2_R1

open Filter

theorem OMA.solution : OMA.R_LittlewoodConjecture_padic_littlewood_conjecture_R1_H2_R1.H1 := by
  intro h α p hp ⟨ε, hε, hev⟩
  have hbad : ∃ m N₀ : ℕ, 1 ≤ m ∧
      ∀ n : ℕ, N₀ ≤ n → 1 ≤ (m : ℝ) * ((n : ℝ) * distToNearestInt (n * α)) := by
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    rw [eventually_atTop] at hev
    obtain ⟨N₀, hN₀⟩ := hev
    refine ⟨m + 1, N₀, by omega, fun n hn => ?_⟩
    have h2 : ε ≤ (n : ℝ) * distToNearestInt (n * α) := hN₀ n hn
    have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    calc
      (1 : ℝ) = ((m : ℝ) + 1) * (1 / ((m : ℝ) + 1)) := by field_simp [hpos.ne']
      _ ≤ ((m : ℝ) + 1) * ((n : ℝ) * distToNearestInt (n * α)) :=
        mul_le_mul_of_nonneg_left (hm.le.trans h2) hpos.le
      _ = ((m + 1 : ℕ) : ℝ) * ((n : ℝ) * distToNearestInt (n * α)) := by push_cast; rfl
  let f : ℕ → ℝ := fun n => (n : ℝ) * (padicNorm p (n : ℚ) : ℝ) * distToNearestInt (n * α)
  have hf_nonneg : ∀ n : ℕ, 0 ≤ f n := by
    intro n
    dsimp only [f]
    have hd : 0 ≤ distToNearestInt ((n : ℝ) * α) := by unfold distToNearestInt; positivity
    have hp_nn : (0 : ℝ) ≤ (padicNorm p (n : ℚ) : ℝ) := by
      exact_mod_cast padicNorm.nonneg (n : ℚ)
    positivity
  have hfreq : ∀ δ : ℝ, 0 < δ → ∃ᶠ n : ℕ in atTop, f n < δ := by
    intro δ hδ
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    rw [frequently_atTop]
    intro N
    obtain ⟨n, hnN, hn_lt⟩ := h α p hp hbad (k + 1) (max N 1) (by omega)
    refine ⟨n, (le_max_left N 1).trans hnN, ?_⟩
    have hn1 : 1 ≤ n := (le_max_right N 1).trans hnN
    have hn_ne0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpn_pos : (0 : ℝ) < (p : ℝ) ^ padicValNat p n := by
      have : 0 < p := hp.pos
      positivity
    have hpadic : (padicNorm p (n : ℚ) : ℝ) = ((p : ℝ) ^ padicValNat p n)⁻¹ := by
      have : Fact p.Prime := ⟨hp⟩
      rw [padicNorm.eq_zpow_of_nonzero hn_ne0, padicValRat.of_nat, zpow_neg, zpow_natCast]
      push_cast
      rfl
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h1 : ((k : ℝ) + 1) * ((n : ℝ) * distToNearestInt ((n : ℝ) * α)) <
        (p : ℝ) ^ padicValNat p n := by
      push_cast at hn_lt
      exact hn_lt
    have h2 : (((k : ℝ) + 1) * ((n : ℝ) * distToNearestInt ((n : ℝ) * α))) *
        ((p : ℝ) ^ padicValNat p n)⁻¹ < 1 := by
      have hmul := mul_lt_mul_of_pos_right h1 (inv_pos.mpr hpn_pos)
      rwa [mul_inv_cancel₀ hpn_pos.ne'] at hmul
    have h3 : f n * ((k : ℝ) + 1) < 1 := by
      dsimp only [f]
      rw [hpadic]
      linarith
    have hlt1 : f n < 1 / ((k : ℝ) + 1) := (lt_div_iff₀ hk_pos).mpr h3
    exact hlt1.trans hk
  have hb : Filter.IsBoundedUnder (· ≥ ·) atTop f :=
    ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall hf_nonneg)⟩
  have hcob : Filter.IsCoboundedUnder (· ≥ ·) atTop f := by
    refine ⟨1, fun a ha => ?_⟩
    by_contra! ha1
    rw [Filter.eventually_map] at ha
    obtain ⟨n, hn1, hn2⟩ := (ha.and_frequently (hfreq 1 zero_lt_one)).exists
    linarith
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun δ hδ => ?_
    rw [zero_add]
    exact Filter.liminf_le_of_frequently_le ((hfreq δ hδ).mono fun n hn => hn.le) hb
  · exact Filter.le_liminf_of_le hcob (Filter.Eventually.of_forall hf_nonneg)
