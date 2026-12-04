import OMAReductions.R_Green40_green_40_f_eq_one_for_all_R1_H2_R1

/-!
# Proof of `Green40.green_40.f_eq_one_for_all.R1.H2.R1.H1`

Shows that if for every `r ≥ 3`, `k ≥ 1`, and `N`, there exist `n ≥ N` and a covering subspace
`V ≤ 𝔽₂ n` with `k * (|V| * |H(r)|) ≤ (k + 1) * 2 ^ n`, then `Green40.f r ≤ 1` for all `r ≥ 3`.
-/

open Filter
open scoped ENNReal

theorem OMA.solution : OMA.R_Green40_green_40_f_eq_one_for_all_R1_H2_R1.H1 := by
  intro h r hr
  have hle : ∀ k : ℕ, 1 ≤ k →
      Green40.f r ≤ ((k + 1 : ℕ) : ℝ≥0∞) / (k : ℝ≥0∞) := by
    intro k hk
    have hk0 : (k : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (Nat.pos_of_ne_zero (by omega) : 0 < k).ne'
    have hktop : (k : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top k
    have hfreq : ∃ᶠ n in atTop,
        Green40.minDensity n r ≤ ((k + 1 : ℕ) : ℝ≥0∞) / (k : ℝ≥0∞) := by
      rw [Filter.frequently_atTop]
      intro N
      obtain ⟨n, V, hNn, hcov, hineq⟩ := h r k N hr hk
      refine ⟨n, hNn, ?_⟩
      refine le_trans (iInf₂_le V hcov) ?_
      have h20 : ((2 : ℝ≥0∞) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
      have h2top : ((2 : ℝ≥0∞) ^ n) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
      rw [ENNReal.div_le_iff h20 h2top, div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv,
        ENNReal.le_div_iff_mul_le (Or.inl hk0) (Or.inl hktop)]
      have hineq' :
          ((k * (Nat.card V * Nat.card (Green40.hammingBall n r)) : ℕ) : ℝ≥0∞) ≤
            (((k + 1) * 2 ^ n : ℕ) : ℝ≥0∞) := by
        exact_mod_cast hineq
      push_cast at hineq'
      simpa [mul_comm, mul_left_comm, mul_assoc] using hineq'
    exact Filter.liminf_le_of_frequently_le' hfreq
  have hfin : Green40.f r ≠ ⊤ := by
    have h1 := hle 1 le_rfl
    have h2 : (((1 + 1 : ℕ) : ℝ≥0∞) / ((1 : ℕ) : ℝ≥0∞)) ≠ ⊤ := by
      simp
    exact ne_top_of_le_ne_top h2 h1
  by_contra hnot
  have hgt : 1 < Green40.f r := not_le.mp hnot
  have h1 : (1 : ℝ) < (Green40.f r).toReal := by
    have := ENNReal.toReal_strict_mono hfin hgt
    simpa using this
  have hpos : (0 : ℝ) < (Green40.f r).toReal - 1 := sub_pos.mpr h1
  obtain ⟨k, hk_gt⟩ := exists_nat_gt (1 / ((Green40.f r).toReal - 1))
  have hk_pos : 0 < k := by
    have : (0 : ℝ) < (k : ℝ) := lt_trans (one_div_pos.mpr hpos) hk_gt
    exact_mod_cast this
  have hbound := hle k hk_pos
  have hk_real_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have hrhs_ne_top : (((k + 1 : ℕ) : ℝ≥0∞) / (k : ℝ≥0∞)) ≠ ⊤ := by
    refine ENNReal.div_ne_top (ENNReal.natCast_ne_top _) ?_
    exact_mod_cast hk_pos.ne'
  have htoReal : (Green40.f r).toReal ≤ (((k + 1 : ℕ) : ℝ≥0∞) / (k : ℝ≥0∞)).toReal :=
    ENNReal.toReal_mono hrhs_ne_top hbound
  rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at htoReal
  have hmul : (Green40.f r).toReal * (k : ℝ) ≤ (k : ℝ) + 1 := by
    have := (le_div_iff₀ hk_real_pos).mp htoReal
    simpa [Nat.cast_add, Nat.cast_one] using this
  rw [div_lt_iff₀ hpos, mul_sub, mul_one] at hk_gt
  linarith
