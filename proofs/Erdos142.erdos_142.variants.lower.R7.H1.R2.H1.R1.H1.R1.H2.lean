import OMAReductions.R_Erdos142_erdos_142_variants_lower_R7_H1_R2_H1_R1_H1_R1

/-! Rounding a real-valued moment to prove the discrete exponential estimate. -/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R7_H1_R2_H1_R1_H1_R1.H2 := by
  intro B b hB hb
  let K : ℝ := 4 * (B * (2 : ℝ) ^ b)
  let θ : ℝ := (b - 1)⁻¹
  let γ : ℝ := K ^ (-θ)
  let X : ℝ := K * (2 : ℝ) ^ (b - 1)
  have hK : 0 < K := by dsimp [K]; positivity
  have hb₁ : 0 < b - 1 := sub_pos.mpr hb
  have hθ : 0 < θ := inv_pos.mpr hb₁
  have hγ : 0 < γ := Real.rpow_pos_of_pos hK _
  have hX : 0 ≤ X := mul_nonneg hK.le (Real.rpow_nonneg (by norm_num) _)
  have hθb : θ * (b - 1) = 1 := inv_mul_cancel₀ hb₁.ne'
  have hγb : γ ^ (b - 1) = K⁻¹ := by
    change (K ^ (-θ)) ^ (b - 1) = K⁻¹
    rw [← Real.rpow_mul hK.le, neg_mul, hθb, Real.rpow_neg_one]
  refine ⟨Real.exp (B + X), γ / 4, θ + 1, div_pos hγ (by norm_num), ?_, ?_⟩
  · linarith
  intro x hx
  let s : ℝ := γ * x ^ θ
  have hs : 0 ≤ s := mul_nonneg hγ.le (Real.rpow_nonneg hx _)
  have hsb : s ^ (b - 1) = x / K := by
    change (γ * x ^ θ) ^ (b - 1) = x / K
    rw [Real.mul_rpow hγ.le (Real.rpow_nonneg hx _), hγb,
      ← Real.rpow_mul hx, hθb, Real.rpow_one, div_eq_mul_inv, mul_comm]
  have hcost : γ / 4 * x ^ (θ + 1) = s * x / 4 := by
    rw [Real.rpow_add_of_nonneg hx hθ.le (by norm_num), Real.rpow_one]
    dsimp [s]
    ring
  -- This choice keeps both errors from rounding within the linear gain.
  have hmoment : ∃ m : ℕ,
      B * ((m : ℝ) + 1) ^ b ≤ B + X - γ / 4 * x ^ (θ + 1) + (m : ℝ) * x := by
    by_cases hlarge : 2 ≤ s
    · let m : ℕ := ⌊s⌋₊
      have hlower : s / 2 ≤ (m : ℝ) := by
        have hfloor : s < (m : ℝ) + 1 := Nat.lt_floor_add_one s
        linarith
      have hupper : (m : ℝ) + 1 ≤ 2 * s := by
        have hfloor : (m : ℝ) ≤ s := Nat.floor_le hs
        linarith
      have hscale : B * (2 : ℝ) ^ b = K / 4 := by dsimp [K]; ring
      have hpow : s ^ b = (x / K) * s := by
        calc
          s ^ b = s ^ ((b - 1) + 1) := by rw [sub_add_cancel]
          _ = (x / K) * s := by
            rw [Real.rpow_add_of_nonneg hs hb₁.le (by norm_num), hsb, Real.rpow_one]
      have hbound : B * ((m : ℝ) + 1) ^ b ≤ x * s / 4 := by
        calc
          B * ((m : ℝ) + 1) ^ b ≤ B * (2 * s) ^ b :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hupper (by linarith)) hB.le
          _ = (K / 4) * ((x / K) * s) := by
            rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hs, hpow, ← mul_assoc, hscale]
          _ = x * s / 4 := by
            field_simp [hK.ne']
      refine ⟨m, ?_⟩
      have hgain := mul_le_mul_of_nonneg_right hlower hx
      rw [hcost]
      nlinarith only [hgain, hbound, hB.le, hX]
    · have hxX : x ≤ X := by
        have hs₂ := Real.rpow_le_rpow hs (le_of_lt (lt_of_not_ge hlarge)) hb₁.le
        rw [hsb] at hs₂
        exact (div_le_iff₀ hK).mp hs₂ |>.trans_eq (mul_comm _ _)
      have hcostX : γ / 4 * x ^ (θ + 1) ≤ X := by
        have hh := mul_le_mul_of_nonneg_right (le_of_lt (lt_of_not_ge hlarge)) hx
        rw [hcost]
        linarith
      refine ⟨0, ?_⟩
      simp only [Nat.cast_zero, zero_add, Real.one_rpow, mul_one, zero_mul, add_zero]
      linarith
  obtain ⟨m, hm⟩ := hmoment
  refine ⟨m, ?_⟩
  rw [neg_mul, ← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by simpa only [sub_eq_add_neg] using hm)
