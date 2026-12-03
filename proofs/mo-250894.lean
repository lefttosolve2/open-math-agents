import OMAStatements.S_mo_250894
import Mathlib

open MeasureTheory
open scoped ContDiff ENat

theorem OMA.solution : type_of% @OMA.S_mo_250894.main := by
  rintro ⟨C,hC,h⟩
  let b : ContDiffBump (0 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  let A := ∫ x, b x ^ 2
  let B := ∫ x, deriv b x ^ 2
  have hb0 : b 0 = 1 := b.one_of_mem_closedBall (by simp [b])
  have hAA : Continuous (fun x => b x ^ 2) := b.continuous.pow 2
  have hAS : HasCompactSupport (fun x => b x ^ 2) := by
    simp only [pow_two]
    change HasCompactSupport ((b : ℝ → ℝ) * (b : ℝ → ℝ))
    exact b.hasCompactSupport.mul_right
  have hA : 0 < A := integral_pos_of_integrable_nonneg_nonzero hAA
    (hAA.integrable_of_hasCompactSupport hAS) (fun x => sq_nonneg _) (x := 0)
    (by simp [hb0])
  have hB : 0 ≤ B := integral_nonneg (fun _ => sq_nonneg _)
  let R := 1 + C*B/A
  have hR1 : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  have hR : 0 < R := zero_lt_one.trans_le hR1
  let u (x : ℝ) := b (R⁻¹ * x)
  have huc : ContDiff ℝ ∞ u := b.contDiff.comp (by fun_prop)
  have hus : HasCompactSupport u := b.hasCompactSupport.comp_homeomorph
    (Homeomorph.mulLeft₀ R⁻¹ (inv_ne_zero hR.ne'))
  have hM : (∫ x, u x ^ 2) = R*A := by
    change (∫ x : ℝ, (fun y => b y ^ 2) (R⁻¹*x)) = R*A
    simpa only [abs_of_pos hR,smul_eq_mul,A] using
      Measure.integral_comp_inv_mul_left (fun y => b y ^ 2) R
  have hd (x : ℝ) : deriv u x = R⁻¹ * deriv b (R⁻¹*x) := by
    have hb : Differentiable ℝ b := b.contDiff.differentiable (by norm_num : (∞ : ℕ∞ω) ≠ 0)
    have hh := (hb (R⁻¹*x)).hasDerivAt.comp x ((hasDerivAt_id x).const_mul R⁻¹)
    simpa [u,Function.comp_def,mul_comm] using hh.deriv
  have hD : (∫ x, deriv u x ^ 2) = R⁻¹*B := by
    simp_rw [hd,mul_pow]
    rw [integral_const_mul,show (∫ x : ℝ, deriv b (R⁻¹*x) ^ 2) = R*B by
      change (∫ x : ℝ, (fun y => deriv b y ^ 2) (R⁻¹*x)) = R*B
      simpa only [abs_of_pos hR,smul_eq_mul,B] using
        Measure.integral_comp_inv_mul_left (fun y => deriv b y ^ 2) R]
    field_simp
  have hRA : R*A = A + C*B := by
    dsimp [R]
    field_simp
  have hbound := h u huc hus
  rw [hM,hD,hRA] at hbound
  have hinv : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR1
  have hcomp : C*(R⁻¹*B) ≤ C*B :=
    mul_le_mul_of_nonneg_left (by simpa using mul_le_mul_of_nonneg_right hinv hB) hC.le
  linarith [mul_nonneg (inv_nonneg.mpr hR.le) hB]
