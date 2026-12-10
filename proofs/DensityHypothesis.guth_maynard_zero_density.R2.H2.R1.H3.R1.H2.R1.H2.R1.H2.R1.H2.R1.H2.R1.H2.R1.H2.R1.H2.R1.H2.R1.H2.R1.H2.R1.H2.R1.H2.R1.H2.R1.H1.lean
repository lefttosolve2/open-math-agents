import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Unconditional Proof of the Discrete Log-Step & Unit-Circle Second-Difference Package

Proves `DensityHypothesis.guth_maynard_zero_density.R2.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1`.
-/

open MeasureTheory Set

private lemma log_step_integral {x : ℝ} (hx : 0 < x) :
    Real.log ((x + 1) / x) = ∫ t in (0 : ℝ)..1, 1 / (x + t) := by
  have hContOn : ContinuousOn (fun t : ℝ => 1 / (x + t)) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact continuousOn_const.div (continuous_const.add continuous_id).continuousOn
      fun t ht => (by linarith [ht.1] : x + t ≠ 0)
  have hDeriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ => Real.log (x + u)) (1 / (x + t)) t := by
    rw [Set.uIcc_of_le zero_le_one]
    intro t ht
    have hxtNe : x + t ≠ 0 := by linarith [ht.1]
    have hLin : HasDerivAt (fun u : ℝ => x + u) 1 t := by
      have h := (hasDerivAt_const t x).add (hasDerivAt_id' t)
      have hEq : (0 : ℝ) + 1 = 1 := zero_add 1
      rwa [hEq] at h
    have hComp := (Real.hasDerivAt_log hxtNe).comp t hLin
    have hVal : (x + t)⁻¹ * 1 = 1 / (x + t) := by ring
    rwa [hVal] at hComp
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv
    (hContOn.intervalIntegrable (μ := volume))
  rw [hFTC, add_zero, ← Real.log_div (by linarith) hx.ne']

private lemma one_minus_cos_le_abs (t : ℝ) : 1 - Real.cos t ≤ |t| := by
  have hNonneg : ∀ s : ℝ, 0 ≤ s → 1 - Real.cos s ≤ s := by
    intro s hs
    have hDeriv : ∀ u : ℝ, HasDerivAt (fun v : ℝ => -Real.cos v) (Real.sin u) u := by
      intro u
      have h := (Real.hasDerivAt_cos u).neg
      have hEq : - -Real.sin u = Real.sin u := neg_neg _
      rwa [hEq] at h
    have hFTC : (∫ u in (0 : ℝ)..s, Real.sin u) = (-Real.cos s) - (-Real.cos 0) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hDeriv u)
        (Real.continuous_sin.intervalIntegrable (μ := volume) _ _)
    have hLe : (∫ u in (0 : ℝ)..s, Real.sin u) ≤ ∫ _u in (0 : ℝ)..s, (1 : ℝ) :=
      intervalIntegral.integral_mono_on hs
        (Real.continuous_sin.intervalIntegrable (μ := volume) _ _)
        (intervalIntegrable_const (μ := volume)) (fun u _ => Real.sin_le_one u)
    rw [hFTC, Real.cos_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hLe
    linarith
  rcases le_total 0 t with ht0 | htNeg
  · rw [abs_of_nonneg ht0]; exact hNonneg t ht0
  · rw [abs_of_nonpos htNeg, ← Real.cos_neg]; exact hNonneg (-t) (by linarith)

private lemma exp_I_linear_remainder (α : ℝ) :
    ‖Complex.exp ((α : ℂ) * Complex.I) - 1 - (α : ℂ) * Complex.I‖ ≤ α ^ (2 : ℕ) := by
  have hCosDiff : |Real.cos α - 1| ≤ α ^ (2 : ℕ) / 2 := by
    have hDouble : Real.cos α - 1 = -(2 * Real.sin (α / 2) ^ (2 : ℕ)) := by
      have h2 : α = 2 * (α / 2) := by ring
      conv_lhs => rw [h2, Real.cos_two_mul]
      have hPyth := Real.sin_sq_add_cos_sq (α / 2)
      linarith
    rw [hDouble, abs_neg, abs_of_nonneg (by positivity)]
    have hSinAbs : |Real.sin (α / 2)| ≤ |α / 2| := Real.abs_sin_le_abs
    have hSq : Real.sin (α / 2) ^ (2 : ℕ) ≤ (α / 2) ^ (2 : ℕ) := by
      rw [← sq_abs (Real.sin (α / 2)), ← sq_abs (α / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hSinAbs 2
    linarith
  have hSinDiffNonneg : ∀ a : ℝ, 0 ≤ a → |Real.sin a - a| ≤ a ^ (2 : ℕ) / 2 := by
    intro a ha
    have hD1 : ∀ t : ℝ, HasDerivAt (fun u : ℝ => u - Real.sin u) (1 - Real.cos t) t :=
      fun t => (hasDerivAt_id' t).sub (Real.hasDerivAt_sin t)
    have hD2 : ∀ t : ℝ, HasDerivAt (fun u : ℝ => u ^ (2 : ℕ) / 2) t t := by
      intro t
      have hFn : (fun u : ℝ => u ^ (2 : ℕ) / 2) = fun u : ℝ => (u * u) / 2 := by ext u; ring
      rw [hFn]
      have h := ((hasDerivAt_id' t).mul (hasDerivAt_id' t)).div_const 2
      have hEq : (1 * t + t * 1) / 2 = t := by ring
      rwa [hEq] at h
    have hFTC1 : (∫ t in (0 : ℝ)..a, (1 - Real.cos t)) = (a - Real.sin a) - (0 - Real.sin 0) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hD1 t)
        ((continuous_const.sub Real.continuous_cos).intervalIntegrable (μ := volume) _ _)
    have hFTC2 : (∫ t in (0 : ℝ)..a, t) = a ^ (2 : ℕ) / 2 - (0 : ℝ) ^ (2 : ℕ) / 2 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hD2 t)
        (continuous_id.intervalIntegrable (μ := volume) _ _)
    have hNN : 0 ≤ ∫ t in (0 : ℝ)..a, (1 - Real.cos t) :=
      intervalIntegral.integral_nonneg ha fun t _ => by linarith [Real.cos_le_one t]
    have hUpper : (∫ t in (0 : ℝ)..a, (1 - Real.cos t)) ≤ ∫ t in (0 : ℝ)..a, t := by
      apply intervalIntegral.integral_mono_on ha
        ((continuous_const.sub Real.continuous_cos).intervalIntegrable (μ := volume) _ _)
        (continuous_id.intervalIntegrable (μ := volume) _ _)
      intro t ht
      simp only [Set.mem_Icc] at ht
      have hc := one_minus_cos_le_abs t
      rwa [abs_of_nonneg ht.1] at hc
    rw [hFTC1, Real.sin_zero] at hNN hUpper
    rw [hFTC2] at hUpper
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  have hSinDiff : |Real.sin α - α| ≤ α ^ (2 : ℕ) / 2 := by
    rcases le_total 0 α with h0 | hNeg
    · exact hSinDiffNonneg α h0
    · have hOdd : |Real.sin α - α| = |Real.sin (-α) - (-α)| := by
        rw [Real.sin_neg]
        have hEq : -Real.sin α - -α = -(Real.sin α - α) := by ring
        rw [hEq, abs_neg]
      rw [hOdd]
      have hb := hSinDiffNonneg (-α) (by linarith)
      rwa [neg_sq] at hb
  have hSplit : Complex.exp ((α : ℂ) * Complex.I) - 1 - (α : ℂ) * Complex.I =
      ((Real.cos α - 1 : ℝ) : ℂ) + ((Real.sin α - α : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I]; push_cast; ring
  rw [hSplit]
  calc
    ‖((Real.cos α - 1 : ℝ) : ℂ) + ((Real.sin α - α : ℝ) : ℂ) * Complex.I‖
      ≤ ‖((Real.cos α - 1 : ℝ) : ℂ)‖ + ‖((Real.sin α - α : ℝ) : ℂ) * Complex.I‖ :=
        norm_add_le _ _
    _ = |Real.cos α - 1| + |Real.sin α - α| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ α ^ (2 : ℕ) / 2 + α ^ (2 : ℕ) / 2 := add_le_add hCosDiff hSinDiff
    _ = α ^ (2 : ℕ) := by ring

theorem OMA.solution : OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro N n hN1 hNLe2n
    have hNPos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hnPosNat : 0 < n := by omega
    have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnPosNat
    let x : ℝ := (n : ℝ)
    have hxGeHalfN : (N : ℝ) / 2 ≤ x := by
      dsimp [x]
      have hR : (N : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hNLe2n
      linarith
    have hLog0 : Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) = ∫ t in (0 : ℝ)..1, 1 / (x + t) := by
      have hc : ((n + 1 : ℕ) : ℝ) = x + 1 := by dsimp [x]; push_cast; ring
      rw [hc]; exact log_step_integral hnPos
    have hLog1 : Real.log (((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) =
        ∫ t in (0 : ℝ)..1, 1 / (x + 1 + t) := by
      have hc1 : ((n + 1 : ℕ) : ℝ) = x + 1 := by dsimp [x]; push_cast; ring
      have hc2 : ((n + 2 : ℕ) : ℝ) = (x + 1) + 1 := by dsimp [x]; push_cast; ring
      rw [hc1, hc2]; exact log_step_integral (by positivity)
    have hLog2 : Real.log (((n + 3 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) =
        ∫ t in (0 : ℝ)..1, 1 / (x + 2 + t) := by
      have hc2 : ((n + 2 : ℕ) : ℝ) = x + 2 := by dsimp [x]; push_cast; ring
      have hc3 : ((n + 3 : ℕ) : ℝ) = (x + 2) + 1 := by dsimp [x]; push_cast; ring
      rw [hc2, hc3]; exact log_step_integral (by positivity)
    have hIntCont : ∀ c : ℝ, 0 ≤ c →
        IntervalIntegrable (fun t : ℝ => 1 / (x + c + t)) volume 0 1 := by
      intro c hc
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le zero_le_one]
      exact continuousOn_const.div
        ((continuous_const.add continuous_const).add continuous_id).continuousOn
        fun t ht => (by linarith [ht.1] : x + c + t ≠ 0)
    have hInt0 : IntervalIntegrable (fun t : ℝ => 1 / (x + t)) volume 0 1 := by
      simpa [add_zero] using hIntCont 0 le_rfl
    have hInt1 := hIntCont 1 zero_le_one
    have hInt2 := hIntCont 2 (by norm_num)
    refine ⟨?_, ?_⟩
    · rw [hLog1, hLog0, ← intervalIntegral.integral_sub hInt1 hInt0]
      let g1 : ℝ → ℝ := fun t => 1 / ((x + t) * (x + 1 + t))
      have hEqNeg : (∫ t in (0 : ℝ)..1, (1 / (x + 1 + t) - 1 / (x + t))) =
          -(∫ t in (0 : ℝ)..1, g1 t) := by
        rw [← intervalIntegral.integral_neg]
        apply intervalIntegral.integral_congr
        rw [Set.uIcc_of_le zero_le_one]
        intro t ht
        have hx1 : x + t ≠ 0 := by linarith [ht.1]
        have hx2 : x + 1 + t ≠ 0 := by linarith [ht.1]
        dsimp [g1]; field_simp [hx1, hx2]; ring
      have hg1ContOn : ContinuousOn g1 (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        exact continuousOn_const.div
          ((continuous_const.add continuous_id).mul
            ((continuous_const.add continuous_const).add continuous_id)).continuousOn
          fun t ht => mul_ne_zero (by linarith [ht.1]) (by linarith [ht.1])
      have hg1NN : 0 ≤ ∫ t in (0 : ℝ)..1, g1 t := by
        apply intervalIntegral.integral_nonneg zero_le_one
        intro t ht
        dsimp [g1]
        have p1 : 0 < x + t := by linarith [ht.1]
        have p2 : 0 < x + 1 + t := by linarith [ht.1]
        positivity
      have hg1Le : (∫ t in (0 : ℝ)..1, g1 t) ≤ 4 / (N : ℝ) ^ (2 : ℕ) := by
        calc
          (∫ t in (0 : ℝ)..1, g1 t) ≤ ∫ _t in (0 : ℝ)..1, (4 / (N : ℝ) ^ (2 : ℕ)) := by
            apply intervalIntegral.integral_mono_on zero_le_one
              (hg1ContOn.intervalIntegrable (μ := volume)) (intervalIntegrable_const (μ := volume))
            intro t ht
            simp only [Set.mem_Icc] at ht
            dsimp [g1]
            have hDenGe : (N : ℝ) ^ (2 : ℕ) / 4 ≤ (x + t) * (x + 1 + t) := by
              have f1 : (N : ℝ) / 2 ≤ x + t := by linarith [ht.1]
              have f2 : (N : ℝ) / 2 ≤ x + 1 + t := by linarith [ht.1]
              nlinarith
            rw [div_le_div_iff₀ (mul_pos (by linarith [ht.1]) (by linarith [ht.1]))
              (sq_pos_of_pos hNPos)]
            nlinarith
          _ = 4 / (N : ℝ) ^ (2 : ℕ) := by
            rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
      rw [hEqNeg, abs_neg, abs_of_nonneg hg1NN]
      exact hg1Le
    · rw [hLog2, hLog1, hLog0]
      let g2 : ℝ → ℝ := fun t => 2 / ((x + t) * (x + 1 + t) * (x + 2 + t))
      have hCombine2 :
          (∫ t in (0 : ℝ)..1, 1 / (x + 2 + t)) -
              2 * (∫ t in (0 : ℝ)..1, 1 / (x + 1 + t)) +
              (∫ t in (0 : ℝ)..1, 1 / (x + t)) =
            ∫ t in (0 : ℝ)..1, g2 t := by
        have hSub1 := (intervalIntegral.integral_sub hInt2 (hInt1.const_mul 2)).symm
        have hAdd2 := (intervalIntegral.integral_add (hInt2.sub (hInt1.const_mul 2)) hInt0).symm
        rw [← intervalIntegral.integral_const_mul 2 (fun t : ℝ => 1 / (x + 1 + t)), hSub1, hAdd2]
        apply intervalIntegral.integral_congr
        rw [Set.uIcc_of_le zero_le_one]
        intro t ht
        have hx0 : x + t ≠ 0 := by linarith [ht.1]
        have hx1 : x + 1 + t ≠ 0 := by linarith [ht.1]
        have hx2 : x + 2 + t ≠ 0 := by linarith [ht.1]
        dsimp [g2]; field_simp [hx0, hx1, hx2]; ring
      have hg2ContOn : ContinuousOn g2 (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        exact continuousOn_const.div
          (((continuous_const.add continuous_id).mul
            ((continuous_const.add continuous_const).add continuous_id)).mul
            ((continuous_const.add continuous_const).add continuous_id)).continuousOn
          fun t ht => mul_ne_zero (mul_ne_zero (by linarith [ht.1]) (by linarith [ht.1]))
            (by linarith [ht.1])
      have hg2NN : 0 ≤ ∫ t in (0 : ℝ)..1, g2 t := by
        apply intervalIntegral.integral_nonneg zero_le_one
        intro t ht
        dsimp [g2]
        have p0 : 0 < x + t := by linarith [ht.1]
        have p1 : 0 < x + 1 + t := by linarith [ht.1]
        have p2 : 0 < x + 2 + t := by linarith [ht.1]
        positivity
      have hg2Le : (∫ t in (0 : ℝ)..1, g2 t) ≤ 16 / (N : ℝ) ^ (3 : ℕ) := by
        calc
          (∫ t in (0 : ℝ)..1, g2 t) ≤ ∫ _t in (0 : ℝ)..1, (16 / (N : ℝ) ^ (3 : ℕ)) := by
            apply intervalIntegral.integral_mono_on zero_le_one
              (hg2ContOn.intervalIntegrable (μ := volume)) (intervalIntegrable_const (μ := volume))
            intro t ht
            simp only [Set.mem_Icc] at ht
            dsimp [g2]
            have f0 : (N : ℝ) / 2 ≤ x + t := by linarith [ht.1]
            have f1 : (N : ℝ) / 2 ≤ x + 1 + t := by linarith [ht.1]
            have f2 : (N : ℝ) / 2 ≤ x + 2 + t := by linarith [ht.1]
            have hProd12 : ((N : ℝ) / 2) * ((N : ℝ) / 2) ≤ (x + t) * (x + 1 + t) :=
              mul_le_mul f0 f1 (by positivity) (by linarith [ht.1])
            have hProd123 : (((N : ℝ) / 2) * ((N : ℝ) / 2)) * ((N : ℝ) / 2) ≤
                ((x + t) * (x + 1 + t)) * (x + 2 + t) :=
              mul_le_mul hProd12 f2 (by positivity) (mul_nonneg (by linarith [ht.1]) (by linarith [ht.1]))
            have hDenPos : 0 < (x + t) * (x + 1 + t) * (x + 2 + t) :=
              mul_pos (mul_pos (by linarith [ht.1]) (by linarith [ht.1])) (by linarith [ht.1])
            rw [div_le_div_iff₀ hDenPos (pow_pos hNPos 3)]
            nlinarith [hProd123]
          _ = 16 / (N : ℝ) ^ (3 : ℕ) := by
            rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
      rw [hCombine2, abs_of_nonneg hg2NN]
      exact hg2Le
  · intro α
    let φ : ℝ := α / 2
    have hFactor : Complex.exp ((α : ℂ) * Complex.I) - 1 =
        Complex.exp ((φ : ℂ) * Complex.I) * (((2 * Real.sin φ : ℝ) : ℂ) * Complex.I) := by
      have h1 : (α : ℂ) * Complex.I = (φ : ℂ) * Complex.I + (φ : ℂ) * Complex.I := by
        dsimp [φ]; push_cast; ring
      have h2 : (1 : ℂ) = Complex.exp ((φ : ℂ) * Complex.I) * Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]
        have hZero : (φ : ℂ) * Complex.I + ((-φ : ℝ) : ℂ) * Complex.I = 0 := by push_cast; ring
        rw [hZero, Complex.exp_zero]
      rw [h1, Complex.exp_add, h2, ← mul_sub]
      congr 1
      rw [Complex.exp_mul_I, Complex.exp_mul_I]
      push_cast
      rw [Complex.cos_neg, Complex.sin_neg]
      ring
    have hUnit : ‖Complex.exp ((φ : ℂ) * Complex.I)‖ = 1 := by
      rw [Complex.norm_exp, Complex.mul_I_re, Complex.ofReal_im, neg_zero, Real.exp_zero]
    rw [hFactor, norm_mul, hUnit, one_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hSinLe : |Real.sin φ| ≤ |φ| := Real.abs_sin_le_abs
    have hAbsφ : 2 * |φ| = |α| := by
      dsimp [φ]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
    linarith
  · intro α β
    let r1 : ℂ := Complex.exp ((α : ℂ) * Complex.I) - 1 - (α : ℂ) * Complex.I
    let r2 : ℂ := Complex.exp (((-β : ℝ) : ℂ) * Complex.I) - 1 - ((-β : ℝ) : ℂ) * Complex.I
    have hDecomp :
        (Complex.exp ((α : ℂ) * Complex.I) - 1) +
            (Complex.exp (((-β : ℝ) : ℂ) * Complex.I) - 1) =
          (r1 + r2) + ((α - β : ℝ) : ℂ) * Complex.I := by
      dsimp [r1, r2]; push_cast; ring
    have hr1 : ‖r1‖ ≤ α ^ (2 : ℕ) := exp_I_linear_remainder α
    have hr2 : ‖r2‖ ≤ β ^ (2 : ℕ) := by
      have h := exp_I_linear_remainder (-β)
      rwa [neg_sq] at h
    have hLinNorm : ‖((α - β : ℝ) : ℂ) * Complex.I‖ = |α - β| := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [hDecomp]
    have t1 := norm_add_le (r1 + r2) (((α - β : ℝ) : ℂ) * Complex.I)
    have t2 := norm_add_le r1 r2
    rw [hLinNorm] at t1
    linarith
