import OMAStatements.S_mo_243233
import Mathlib

/-!
# Proof of MO 243233: `u(x) = 1 - exp(-1 + |x|)` is a viscosity solution on `(-1, 1)`

1. For every `p : ℝ`, the image `(fun b => b * p) '' [-1, 1]` has least element `-|p|`
   (attained at `b = -1` when `p ≥ 0` and at `b = 1` when `p < 0`), so `F r p = |p| + r - 1`.
2. `u` is continuous on `[-1, 1]` and satisfies `u 1 = 0` and `u (-1) = 0`.
3. Away from `0`, `u` is differentiable with `u'(x) = -exp(-1 + x)` for `x > 0` and
   `u'(x) = exp(-1 - x)` for `x < 0`. At any local extremum `x ≠ 0` of `u - φ`, Fermat's
   theorem yields `deriv φ x = u'(x)`, giving `F (u x) (deriv φ x) = |u'(x)| + u x - 1 = 0`.
4. At `x = 0`, passing to the right (`𝓝[>] 0`) and left (`𝓝[<] 0`) difference-quotient limits
   for `uPos - φ` and `uNeg - φ`:
   * a local maximum of `u - φ` forces `-exp(-1) ≤ deriv φ 0 ≤ exp(-1)`, hence
     `F (u 0) (deriv φ 0) = |deriv φ 0| - exp(-1) ≤ 0`;
   * a local minimum of `u - φ` forces `exp(-1) ≤ deriv φ 0 ≤ -exp(-1)`, which is impossible
     since `exp(-1) > 0`.
-/

-- Credit: @Oceanswave

open OMA.S_mo_243233 Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_243233.main := by
  have hF : ∀ r p : ℝ, F r p = |p| + r - 1 := by
    intro r p
    have hleast : IsLeast ((fun b : ℝ => b * p) '' Set.Icc (-1) 1) (-|p|) := by
      constructor
      · by_cases hp : 0 ≤ p
        · refine ⟨-1, ⟨le_rfl, by norm_num⟩, ?_⟩
          rw [abs_of_nonneg hp]
          ring
        · push Not at hp
          refine ⟨1, ⟨by norm_num, le_rfl⟩, ?_⟩
          rw [abs_of_neg hp]
          ring
      · rintro _ ⟨b, ⟨hb1, hb2⟩, rfl⟩
        by_cases hp : 0 ≤ p
        · rw [abs_of_nonneg hp]
          nlinarith
        · push Not at hp
          rw [abs_of_neg hp]
          nlinarith
    unfold F
    rw [hleast.csInf_eq, neg_neg]
  let uPos : ℝ → ℝ := fun y => 1 - Real.exp (-1 + y)
  let uNeg : ℝ → ℝ := fun y => 1 - Real.exp (-1 - y)
  have huPos_deriv : ∀ x : ℝ, HasDerivAt uPos (-Real.exp (-1 + x)) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => -1 + y) 1 x := (hasDerivAt_id' x).const_add (-1)
    have h2 : HasDerivAt (fun y : ℝ => Real.exp (-1 + y)) (Real.exp (-1 + x)) x := by
      simpa only [mul_one] using h1.exp
    exact h2.const_sub 1
  have huNeg_deriv : ∀ x : ℝ, HasDerivAt uNeg (Real.exp (-1 - x)) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => -1 - y) (-1) x := (hasDerivAt_id' x).const_sub (-1)
    have h2 : HasDerivAt (fun y : ℝ => Real.exp (-1 - y)) (-Real.exp (-1 - x)) x := by
      simpa only [mul_neg, mul_one] using h1.exp
    simpa only [neg_neg] using h2.const_sub 1
  have hu_pos : ∀ x : ℝ, 0 < x → HasDerivAt u (-Real.exp (-1 + x)) x := by
    intro x hx
    have heq : u =ᶠ[𝓝 x] uPos := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      simp [u, uPos, abs_of_pos (Set.mem_Ioi.mp hy)]
    exact (huPos_deriv x).congr_of_eventuallyEq heq
  have hu_neg : ∀ x : ℝ, x < 0 → HasDerivAt u (Real.exp (-1 - x)) x := by
    intro x hx
    have heq : u =ᶠ[𝓝 x] uNeg := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      simp [u, uNeg, abs_of_neg (Set.mem_Iio.mp hy), sub_eq_add_neg]
    exact (huNeg_deriv x).congr_of_eventuallyEq heq
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (continuous_const.sub
      (Real.continuous_exp.comp (continuous_const.add continuous_abs))).continuousOn
  · simp [u]
  · simp [u]
  · intro x _ φ hφ hmax
    rw [hF]
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have h0 := hmax.hasDerivAt_eq_zero ((hu_neg x hx).fun_sub hφ.hasDerivAt)
      have hd : deriv φ x = Real.exp (-1 - x) := by linarith
      rw [hd, abs_of_pos (Real.exp_pos _), u, abs_of_neg hx, ← sub_eq_add_neg]
      linarith
    · let gPos : ℝ → ℝ := fun y => uPos y - φ y
      let gNeg : ℝ → ℝ := fun y => uNeg y - φ y
      have hgPos : HasDerivAt gPos (-Real.exp (-1) - deriv φ 0) 0 := by
        simpa only [add_zero] using (huPos_deriv 0).fun_sub hφ.hasDerivAt
      have hgNeg : HasDerivAt gNeg (Real.exp (-1) - deriv φ 0) 0 := by
        simpa only [sub_zero] using (huNeg_deriv 0).fun_sub hφ.hasDerivAt
      have hmax_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ • (gPos (0 + t) - gPos 0) ≤ 0 := by
        filter_upwards [nhdsWithin_le_nhds hmax, self_mem_nhdsWithin] with t ht hpos
        rw [Set.mem_Ioi] at hpos
        have hu_eq : u t = uPos t := by simp [u, uPos, abs_of_pos hpos]
        have hu0 : u 0 = uPos 0 := by simp [u, uPos]
        rw [zero_add, smul_eq_mul]
        change t⁻¹ * ((uPos t - φ t) - (uPos 0 - φ 0)) ≤ 0
        rw [← hu_eq, ← hu0]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hpos.le) (sub_nonpos.mpr ht)
      have hmax_neg : ∀ᶠ t in 𝓝[<] (0 : ℝ), 0 ≤ t⁻¹ • (gNeg (0 + t) - gNeg 0) := by
        filter_upwards [nhdsWithin_le_nhds hmax, self_mem_nhdsWithin] with t ht hneg
        rw [Set.mem_Iio] at hneg
        have hu_eq : u t = uNeg t := by simp [u, uNeg, abs_of_neg hneg, sub_eq_add_neg]
        have hu0 : u 0 = uNeg 0 := by simp [u, uNeg]
        rw [zero_add, smul_eq_mul]
        change 0 ≤ t⁻¹ * ((uNeg t - φ t) - (uNeg 0 - φ 0))
        rw [← hu_eq, ← hu0]
        exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hneg.le) (sub_nonpos.mpr ht)
      have hle1 : -Real.exp (-1) - deriv φ 0 ≤ 0 :=
        le_of_tendsto hgPos.tendsto_slope_zero_right hmax_pos
      have hle2 : 0 ≤ Real.exp (-1) - deriv φ 0 :=
        ge_of_tendsto hgNeg.tendsto_slope_zero_left hmax_neg
      have habs : |deriv φ 0| ≤ Real.exp (-1) := abs_le.mpr ⟨by linarith, by linarith⟩
      have hu0 : u 0 = 1 - Real.exp (-1) := by simp [u]
      rw [hu0]
      linarith
    · have h0 := hmax.hasDerivAt_eq_zero ((hu_pos x hx).fun_sub hφ.hasDerivAt)
      have hd : deriv φ x = -Real.exp (-1 + x) := by linarith
      rw [hd, abs_neg, abs_of_pos (Real.exp_pos _), u, abs_of_pos hx]
      linarith
  · intro x _ φ hφ hmin
    rw [hF]
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have h0 := hmin.hasDerivAt_eq_zero ((hu_neg x hx).fun_sub hφ.hasDerivAt)
      have hd : deriv φ x = Real.exp (-1 - x) := by linarith
      rw [hd, abs_of_pos (Real.exp_pos _), u, abs_of_neg hx, ← sub_eq_add_neg]
      linarith
    · let gPos : ℝ → ℝ := fun y => uPos y - φ y
      let gNeg : ℝ → ℝ := fun y => uNeg y - φ y
      have hgPos : HasDerivAt gPos (-Real.exp (-1) - deriv φ 0) 0 := by
        simpa only [add_zero] using (huPos_deriv 0).fun_sub hφ.hasDerivAt
      have hgNeg : HasDerivAt gNeg (Real.exp (-1) - deriv φ 0) 0 := by
        simpa only [sub_zero] using (huNeg_deriv 0).fun_sub hφ.hasDerivAt
      have hmin_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ t⁻¹ • (gPos (0 + t) - gPos 0) := by
        filter_upwards [nhdsWithin_le_nhds hmin, self_mem_nhdsWithin] with t ht hpos
        rw [Set.mem_Ioi] at hpos
        have hu_eq : u t = uPos t := by simp [u, uPos, abs_of_pos hpos]
        have hu0 : u 0 = uPos 0 := by simp [u, uPos]
        rw [zero_add, smul_eq_mul]
        change 0 ≤ t⁻¹ * ((uPos t - φ t) - (uPos 0 - φ 0))
        rw [← hu_eq, ← hu0]
        exact mul_nonneg (inv_nonneg.mpr hpos.le) (sub_nonneg.mpr ht)
      have hmin_neg : ∀ᶠ t in 𝓝[<] (0 : ℝ), t⁻¹ • (gNeg (0 + t) - gNeg 0) ≤ 0 := by
        filter_upwards [nhdsWithin_le_nhds hmin, self_mem_nhdsWithin] with t ht hneg
        rw [Set.mem_Iio] at hneg
        have hu_eq : u t = uNeg t := by simp [u, uNeg, abs_of_neg hneg, sub_eq_add_neg]
        have hu0 : u 0 = uNeg 0 := by simp [u, uNeg]
        rw [zero_add, smul_eq_mul]
        change t⁻¹ * ((uNeg t - φ t) - (uNeg 0 - φ 0)) ≤ 0
        rw [← hu_eq, ← hu0]
        exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hneg.le) (sub_nonneg.mpr ht)
      have hge1 : 0 ≤ -Real.exp (-1) - deriv φ 0 :=
        ge_of_tendsto hgPos.tendsto_slope_zero_right hmin_pos
      have hle2 : Real.exp (-1) - deriv φ 0 ≤ 0 :=
        le_of_tendsto hgNeg.tendsto_slope_zero_left hmin_neg
      linarith [Real.exp_pos (-1)]
    · have h0 := hmin.hasDerivAt_eq_zero ((hu_pos x hx).fun_sub hφ.hasDerivAt)
      have hd : deriv φ x = -Real.exp (-1 + x) := by linarith
      rw [hd, abs_neg, abs_of_pos (Real.exp_pos _), u, abs_of_pos hx]
      linarith
