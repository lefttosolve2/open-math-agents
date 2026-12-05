import OMAStatements.S_mo_243233
import Mathlib

open Filter Topology Set

namespace OMA.S_mo_243233

lemma sInf_eq (p : ℝ) : sInf ((fun b => b * p) '' Set.Icc (-1 : ℝ) 1) = -|p| := by
  apply IsLeast.csInf_eq
  constructor
  · rcases le_total 0 p with hp | hp
    · exact ⟨-1, ⟨le_refl _, by norm_num⟩, by simp [abs_of_nonneg hp]⟩
    · exact ⟨1, ⟨by norm_num, le_refl _⟩, by simp [abs_of_nonpos hp]⟩
  · rintro _ ⟨b, ⟨hb1, hb2⟩, rfl⟩
    have h1 : |b * p| ≤ |p| := by
      rw [abs_mul]
      have h2 : |b| ≤ 1 := abs_le.mpr ⟨hb1, hb2⟩
      nlinarith [abs_nonneg p]
    show -|p| ≤ b * p
    linarith [neg_abs_le (b * p)]

lemma F_eq (r p : ℝ) : F r p = |p| + r - 1 := by
  unfold F
  rw [sInf_eq]; ring

lemma hasDerivAt_gp (x : ℝ) :
    HasDerivAt (fun y : ℝ => 1 - Real.exp (-1 + y)) (-Real.exp (-1 + x)) x := by
  have h1 : HasDerivAt (fun y : ℝ => -1 + y) 1 x := by
    simpa using (hasDerivAt_id x).const_add (-1)
  have h2 := (h1.exp).const_sub 1
  simpa using h2

lemma hasDerivAt_gm (x : ℝ) :
    HasDerivAt (fun y : ℝ => 1 - Real.exp (-1 + -y)) (Real.exp (-1 + -x)) x := by
  have h1 : HasDerivAt (fun y : ℝ => -1 + -y) (-1) x := by
    simpa using ((hasDerivAt_id x).neg).const_add (-1)
  have h2 := (h1.exp).const_sub 1
  simpa using h2

lemma u_le_gp (y : ℝ) : u y ≤ 1 - Real.exp (-1 + y) := by
  unfold u
  have := Real.exp_le_exp.mpr (by linarith [le_abs_self y] : -1 + y ≤ -1 + |y|)
  linarith

lemma u_le_gm (y : ℝ) : u y ≤ 1 - Real.exp (-1 + -y) := by
  unfold u
  have := Real.exp_le_exp.mpr (by linarith [neg_le_abs y] : -1 + -y ≤ -1 + |y|)
  linarith

lemma u_eq_gp {y : ℝ} (hy : 0 ≤ y) : u y = 1 - Real.exp (-1 + y) := by
  unfold u
  rw [abs_of_nonneg hy]

lemma u_eq_gm {y : ℝ} (hy : y ≤ 0) : u y = 1 - Real.exp (-1 + -y) := by
  unfold u
  rw [abs_of_nonpos hy]

lemma cont_u : Continuous u := by
  unfold u
  fun_prop

end OMA.S_mo_243233

open OMA.S_mo_243233 in
theorem OMA.solution : type_of% @OMA.S_mo_243233.main := by
  refine ⟨cont_u.continuousOn, ?_, ?_, ?_, ?_⟩
  · simp [OMA.S_mo_243233.u]
  · simp [OMA.S_mo_243233.u]
  · intro x hx φ hφ hmax
    rw [F_eq]
    have hd := hφ.hasDerivAt
    rcases lt_trichotomy x 0 with h | h | h
    · have hmax' : IsLocalMax (fun y => (1 - Real.exp (-1 + -y)) - φ y) x := by
        filter_upwards [hmax, Iio_mem_nhds h] with y hy hy0
        have e1 := u_eq_gm (le_of_lt hy0)
        have e2 := u_eq_gm (le_of_lt h)
        show (1 - Real.exp (-1 + -y)) - φ y ≤ (1 - Real.exp (-1 + -x)) - φ x
        have hy' : u y - φ y ≤ u x - φ x := hy
        linarith
      have h0 := hmax'.hasDerivAt_eq_zero ((hasDerivAt_gm x).sub hd)
      have hp : deriv φ x = Real.exp (-1 + -x) := by linarith
      rw [hp, u_eq_gm (le_of_lt h), abs_of_pos (Real.exp_pos _)]
      linarith
    · subst h
      have hR := hd.tendsto_slope_zero_right
      have hL := hd.tendsto_slope_zero_left
      have gR := (hasDerivAt_gp 0).tendsto_slope_zero_right
      have gL := (hasDerivAt_gm 0).tendsto_slope_zero_left
      have hmax0 : ∀ᶠ y in 𝓝 (0 : ℝ), u y - φ y ≤ u 0 - φ 0 := hmax
      have u0 : u 0 = 1 - Real.exp (-1 + 0) := u_eq_gp (le_refl _)
      have u0' : u 0 = 1 - Real.exp (-1 + -0) := u_eq_gm (le_refl _)
      have b1 : -Real.exp (-1 + 0) ≤ deriv φ 0 := by
        refine le_of_tendsto_of_tendsto gR hR ?_
        filter_upwards [hmax0.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht0
        have ht0' : (0 : ℝ) < t := ht0
        have e1 := u_eq_gp (le_of_lt ht0')
        have hinv : (0 : ℝ) < t⁻¹ := inv_pos.mpr ht0'
        show t⁻¹ • ((1 - Real.exp (-1 + (0 + t))) - (1 - Real.exp (-1 + 0)))
          ≤ t⁻¹ • (φ (0 + t) - φ 0)
        rw [zero_add, smul_eq_mul, smul_eq_mul]
        apply mul_le_mul_of_nonneg_left _ hinv.le
        linarith
      have b2 : deriv φ 0 ≤ Real.exp (-1 + -0) := by
        refine le_of_tendsto_of_tendsto hL gL ?_
        filter_upwards [hmax0.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht0
        have ht0' : t < (0 : ℝ) := ht0
        have e1 := u_eq_gm (le_of_lt ht0')
        have hinv : t⁻¹ < (0 : ℝ) := inv_lt_zero.mpr ht0'
        show t⁻¹ • (φ (0 + t) - φ 0)
          ≤ t⁻¹ • ((1 - Real.exp (-1 + -(0 + t))) - (1 - Real.exp (-1 + -0)))
        rw [zero_add, smul_eq_mul, smul_eq_mul]
        apply mul_le_mul_of_nonpos_left _ hinv.le
        linarith
      have b3 : |deriv φ 0| ≤ Real.exp (-1 + 0) := by
        rw [abs_le]
        refine ⟨b1, ?_⟩
        simpa using b2
      rw [u0]
      linarith
    · have hmax' : IsLocalMax (fun y => (1 - Real.exp (-1 + y)) - φ y) x := by
        filter_upwards [hmax, Ioi_mem_nhds h] with y hy hy0
        have e1 := u_eq_gp (le_of_lt hy0)
        have e2 := u_eq_gp (le_of_lt h)
        show (1 - Real.exp (-1 + y)) - φ y ≤ (1 - Real.exp (-1 + x)) - φ x
        have hy' : u y - φ y ≤ u x - φ x := hy
        linarith
      have h0 := hmax'.hasDerivAt_eq_zero ((hasDerivAt_gp x).sub hd)
      have hp : deriv φ x = -Real.exp (-1 + x) := by linarith
      rw [hp, u_eq_gp (le_of_lt h), abs_neg, abs_of_pos (Real.exp_pos _)]
      linarith
  · intro x hx φ hφ hmin
    rw [F_eq]
    have hd := hφ.hasDerivAt
    have hmin0 : ∀ᶠ y in 𝓝 x, u x - φ x ≤ u y - φ y := hmin
    rcases le_total 0 x with h | h
    · have hmin' : IsLocalMin (fun y => (1 - Real.exp (-1 + y)) - φ y) x := by
        filter_upwards [hmin0] with y hy
        have e1 := u_le_gp y
        have e2 := u_eq_gp h
        show (1 - Real.exp (-1 + x)) - φ x ≤ (1 - Real.exp (-1 + y)) - φ y
        linarith
      have h0 := hmin'.hasDerivAt_eq_zero ((hasDerivAt_gp x).sub hd)
      have hp : deriv φ x = -Real.exp (-1 + x) := by linarith
      rw [hp, u_eq_gp h, abs_neg, abs_of_pos (Real.exp_pos _)]
      linarith
    · have hmin' : IsLocalMin (fun y => (1 - Real.exp (-1 + -y)) - φ y) x := by
        filter_upwards [hmin0] with y hy
        have e1 := u_le_gm y
        have e2 := u_eq_gm h
        show (1 - Real.exp (-1 + -x)) - φ x ≤ (1 - Real.exp (-1 + -y)) - φ y
        linarith
      have h0 := hmin'.hasDerivAt_eq_zero ((hasDerivAt_gm x).sub hd)
      have hp : deriv φ x = Real.exp (-1 + -x) := by linarith
      rw [hp, u_eq_gm h, abs_of_pos (Real.exp_pos _)]
      linarith
