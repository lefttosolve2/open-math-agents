import OMAStatements.S_mo_153004
import Mathlib

/-!
# Proof of mo-153004

Proves the boundary-normal derivative of the upper half-plane reflection Green function at
`t = 0` via `HasDerivAt.log` and linearity, and shows the area integral of the Poisson
kernel over `(0, ∞) × ℝ` is `∞` by Tonelli's theorem (`lintegral_prod`) and bounding the
inner integral over `x ∈ [0, y]` below by the positive constant `1 / (2 * π)`.
-/

open OMA.S_mo_153004 MeasureTheory Set
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_153004.main := by
  constructor
  · intro x y hy
    have hpos : 0 < x ^ 2 + y ^ 2 := by positivity
    have hne : x ^ 2 + y ^ 2 ≠ 0 := hpos.ne'
    have h1 : HasDerivAt (fun t : ℝ => x ^ 2 + (y + t) ^ 2) (2 * y) 0 := by
      have hlin : HasDerivAt (fun t : ℝ => y + t) 1 0 := by
        simpa using (hasDerivAt_const 0 y).fun_add (hasDerivAt_id 0)
      have hsq : HasDerivAt (fun t : ℝ => (y + t) ^ 2) (2 * y ^ (2 - 1) * 1) 0 := by
        simpa using hlin.fun_pow 2
      exact ((hasDerivAt_const 0 (x ^ 2)).fun_add hsq).congr_deriv (by simp)
    have h2 : HasDerivAt (fun t : ℝ => x ^ 2 + (y - t) ^ 2) (-2 * y) 0 := by
      have hlin : HasDerivAt (fun t : ℝ => y - t) (-1) 0 := by
        simpa using (hasDerivAt_const 0 y).fun_sub (hasDerivAt_id 0)
      have hsq : HasDerivAt (fun t : ℝ => (y - t) ^ 2) (2 * y ^ (2 - 1) * (-1)) 0 := by
        simpa using hlin.fun_pow 2
      exact ((hasDerivAt_const 0 (x ^ 2)).fun_add hsq).congr_deriv (by simp)
    have hl1 : HasDerivAt (fun t : ℝ => Real.log (x ^ 2 + (y + t) ^ 2))
        (2 * y / (x ^ 2 + y ^ 2)) 0 := by
      convert h1.log (by simpa using hne) using 1
      simp
    have hl2 : HasDerivAt (fun t : ℝ => Real.log (x ^ 2 + (y - t) ^ 2))
        ((-2 * y) / (x ^ 2 + y ^ 2)) 0 := by
      convert h2.log (by simpa using hne) using 1
      simp
    exact ((hl1.fun_sub hl2).div_const (4 * Real.pi)).congr_deriv (by
      field_simp [hne, Real.pi_ne_zero]
      ring)
  · have hmeas : Measurable (fun p : ℝ × ℝ =>
        ENNReal.ofReal (p.1 / (Real.pi * (p.2 ^ 2 + p.1 ^ 2)))) := by
      fun_prop
    change ∫⁻ p : ℝ × ℝ in Ioi 0 ×ˢ univ,
      ENNReal.ofReal (p.1 / (Real.pi * (p.2 ^ 2 + p.1 ^ 2))) ∂(volume.prod volume) = ∞
    rw [setLIntegral_prod _ hmeas.aemeasurable]
    have h_inner : ∀ y : ℝ, y ∈ Ioi 0 →
        ENNReal.ofReal (1 / (2 * Real.pi)) ≤
          ∫⁻ x : ℝ in univ, ENNReal.ofReal (y / (Real.pi * (x ^ 2 + y ^ 2))) := by
      intro y hy
      have hy0 : 0 < y := hy
      calc
        ENNReal.ofReal (1 / (2 * Real.pi))
            = ENNReal.ofReal (1 / (2 * Real.pi * y)) * ENNReal.ofReal y := by
              rw [← ENNReal.ofReal_mul (by positivity)]
              congr 1
              field_simp [hy0.ne']
        _ = ∫⁻ _x : ℝ in Icc 0 y, ENNReal.ofReal (1 / (2 * Real.pi * y)) := by
              rw [setLIntegral_const, Real.volume_Icc, sub_zero]
        _ ≤ ∫⁻ x : ℝ in Icc 0 y, ENNReal.ofReal (y / (Real.pi * (x ^ 2 + y ^ 2))) := by
              refine setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun x hx => ?_)
              refine ENNReal.ofReal_le_ofReal ?_
              have hx0 : 0 ≤ x := hx.1
              have hxy : x ≤ y := hx.2
              have hden : 0 < Real.pi * (x ^ 2 + y ^ 2) := by positivity
              have hle : x ^ 2 + y ^ 2 ≤ 2 * y ^ 2 := by nlinarith
              rw [div_le_div_iff₀ (by positivity) hden]
              nlinarith [Real.pi_pos]
        _ ≤ ∫⁻ x : ℝ in univ, ENNReal.ofReal (y / (Real.pi * (x ^ 2 + y ^ 2))) :=
              lintegral_mono_set (subset_univ _)
    have hconst : (∞ : ℝ≥0∞) = ∫⁻ _y : ℝ in Ioi 0, ENNReal.ofReal (1 / (2 * Real.pi)) := by
      rw [setLIntegral_const, Real.volume_Ioi]
      have hpos : ENNReal.ofReal (1 / (2 * Real.pi)) ≠ 0 :=
        ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
      exact (ENNReal.mul_top hpos).symm
    rw [eq_top_iff, hconst]
    exact lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ h_inner))
