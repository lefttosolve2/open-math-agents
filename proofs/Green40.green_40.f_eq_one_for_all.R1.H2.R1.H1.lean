import OMAReductions.R_Green40_green_40_f_eq_one_for_all_R1_H2_R1

open Filter
open scoped ENNReal

-- Step Green40.green_40.f_eq_one_for_all.R1.H2.R1.H1: hypothesis H1 of reduction Green40.green_40.f_eq_one_for_all.R1.H2.R1
-- Credit: @ehsanmok

theorem OMA.solution : OMA.R_Green40_green_40_f_eq_one_for_all_R1_H2_R1.H1 := by
  intro h r hr
  -- for each k ≥ 1, f r ≤ 1 + k⁻¹
  have key : ∀ k : ℕ, 1 ≤ k → Green40.f r ≤ 1 + (k : ℝ≥0∞)⁻¹ := by
    intro k hk
    have hk0 : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have hkT : (k : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top k
    have hbound : ∀ n : ℕ, ∀ X : ℕ, k * X ≤ (k + 1) * 2 ^ n →
        (X : ℝ≥0∞) / (2 ^ n : ℝ≥0∞) ≤ 1 + (k : ℝ≥0∞)⁻¹ := by
      intro n X hX
      have h2 : (2 ^ n : ℝ≥0∞) ≠ 0 := pow_ne_zero _ two_ne_zero
      have h2T : (2 ^ n : ℝ≥0∞) ≠ ⊤ := ENNReal.pow_ne_top (by simp)
      rw [ENNReal.div_le_iff h2 h2T]
      have hX' : (k : ℝ≥0∞) * X ≤ ((k : ℝ≥0∞) + 1) * 2 ^ n := by exact_mod_cast hX
      have e : (1 + (k : ℝ≥0∞)⁻¹) = (k : ℝ≥0∞)⁻¹ * ((k : ℝ≥0∞) + 1) := by
        rw [mul_add, ENNReal.inv_mul_cancel hk0 hkT, mul_one, add_comm]
      rw [e, mul_assoc]
      calc (X : ℝ≥0∞) = (k : ℝ≥0∞)⁻¹ * ((k : ℝ≥0∞) * X) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hk0 hkT, one_mul]
        _ ≤ (k : ℝ≥0∞)⁻¹ * (((k : ℝ≥0∞) + 1) * 2 ^ n) := mul_le_mul_right hX' _
    unfold Green40.f
    refine Filter.liminf_le_of_frequently_le' (Filter.frequently_atTop.mpr ?_)
    intro N
    obtain ⟨n, V, hN, hV, hineq⟩ := h r k N hr hk
    refine ⟨n, hN, ?_⟩
    calc Green40.minDensity n r
        ≤ (Nat.card V : ℝ≥0∞) * (Nat.card (Green40.hammingBall n r) : ℝ≥0∞) /
            (2 ^ n : ℝ≥0∞) := iInf₂_le V hV
      _ = ((Nat.card V * Nat.card (Green40.hammingBall n r) : ℕ) : ℝ≥0∞) /
            (2 ^ n : ℝ≥0∞) := by push_cast; rfl
      _ ≤ 1 + (k : ℝ≥0∞)⁻¹ := hbound n _ hineq
  refine le_of_forall_gt fun c hc => ?_
  obtain ⟨d, hd1, hdc⟩ := exists_between hc
  have hpos : (d - 1 : ℝ≥0∞) ≠ 0 := (tsub_pos_of_lt hd1).ne'
  obtain ⟨m, hm⟩ := ENNReal.exists_inv_nat_lt hpos
  have hm1 : ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ (m : ℝ≥0∞)⁻¹ :=
    ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.le_succ m)
  have hlt : 1 + ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ < d := by
    have : ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ < d - 1 := lt_of_le_of_lt hm1 hm
    have h1 : (1 : ℝ≥0∞) ≤ d := hd1.le
    calc 1 + ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ < 1 + (d - 1) :=
          ENNReal.add_lt_add_left ENNReal.one_ne_top this
      _ = d := add_tsub_cancel_of_le h1
  exact lt_of_le_of_lt (key (m + 1) (by omega)) (lt_trans hlt hdc)
