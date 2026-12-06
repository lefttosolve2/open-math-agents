import OMAReductions.R_Erdos142_erdos_142_variants_lower_R22_H1_R1_H1_R1
import Mathlib

/-!
Step H2 of reduction Erdos142.erdos_142.variants.lower.R22.H1.R1.H1.R1: integer-scale inversion.

For `A, B > 0` there is room for an integer `m` between `(log log x) ^ 2` and `(log x / A) ^ (1 / B)`
once `x` is large, because `(log L) ^ 2 + 1 ≤ (L / A) ^ (1 / B)` for all large `L`
(`isLittleO_log_rpow_rpow_atTop`). Take `m = ⌈(log log x) ^ 2⌉`: then `exp (A m ^ B) ≤ x` and
`exp (-m) ≤ exp (-(log log x) ^ 2) ≤ w`, with `D ≥ 1`. On the bounded range `3 ≤ x < X₀` choose
`D = exp ((log log X₀) ^ 2)`, so that `w ≥ 1` there.
-/

namespace OMA.InvertR22

open Real

/-- `(log L) ^ 2 + 1 ≤ (L / A) ^ (1 / B)` for all large `L`. -/
theorem eventually_room (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → log L ^ (2 : ℝ) + 1 ≤ (L / A) ^ B⁻¹ := by
  have hBi : 0 < B⁻¹ := inv_pos.mpr hB
  have hcpos : 0 < (A ^ B⁻¹)⁻¹ := inv_pos.mpr (rpow_pos_of_pos hA _)
  have h1 := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) hBi).def (half_pos hcpos)
  have h2 := (tendsto_rpow_atTop hBi).eventually_ge_atTop (2 / (A ^ B⁻¹)⁻¹)
  obtain ⟨L₀, hL₀⟩ :=
    Filter.eventually_atTop.mp (h1.and (h2.and (Filter.eventually_gt_atTop (0 : ℝ))))
  refine ⟨L₀, fun L hL => ?_⟩
  obtain ⟨hlo, hbig, hpos⟩ := hL₀ L hL
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (rpow_pos_of_pos hpos _)] at hlo
  have hdiv : (L / A) ^ B⁻¹ = (A ^ B⁻¹)⁻¹ * L ^ B⁻¹ := by
    rw [div_rpow hpos.le hA.le, div_eq_inv_mul]
  rw [hdiv]
  have habs := le_abs_self (log L ^ (2 : ℝ))
  have h3 : 1 ≤ (A ^ B⁻¹)⁻¹ / 2 * L ^ B⁻¹ := by
    have hm := mul_le_mul_of_nonneg_left hbig (half_pos hcpos).le
    calc (1 : ℝ) = (A ^ B⁻¹)⁻¹ / 2 * (2 / (A ^ B⁻¹)⁻¹) := by field_simp
      _ ≤ _ := hm
  linarith

/-- `1 < log x` for `x ≥ 3`. -/
theorem one_lt_log {x : ℝ} (hx : 3 ≤ x) : 1 < log x := by
  have he := Real.exp_one_lt_d9
  have h := log_lt_log (exp_pos 1) (show exp 1 < x by linarith)
  rwa [log_exp] at h

end OMA.InvertR22

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R22_H1_R1_H1_R1.H2 := by
  intro A B hA hB
  obtain ⟨L₀, hL₀⟩ := OMA.InvertR22.eventually_room A B hA hB
  have hX₀ : 3 ≤ max 3 (Real.exp L₀) := le_max_left _ _
  have hLL₀ : 0 < Real.log (Real.log (max 3 (Real.exp L₀))) :=
    Real.log_pos (OMA.InvertR22.one_lt_log hX₀)
  have hD : 1 ≤ Real.exp (Real.log (Real.log (max 3 (Real.exp L₀))) ^ (2 : ℝ)) :=
    Real.one_le_exp (Real.rpow_nonneg hLL₀.le _)
  refine ⟨Real.exp (Real.log (Real.log (max 3 (Real.exp L₀))) ^ (2 : ℝ)), Real.exp_pos _,
    fun x hx => ?_⟩
  dsimp only
  have hlogx := OMA.InvertR22.one_lt_log hx
  have hLL : 0 < Real.log (Real.log x) := Real.log_pos hlogx
  by_cases hsmall : x < max 3 (Real.exp L₀)
  · left
    have hmono : Real.log (Real.log x) ≤ Real.log (Real.log (max 3 (Real.exp L₀))) :=
      Real.log_le_log (by linarith) (Real.log_le_log (by linarith) hsmall.le)
    have hsq : Real.log (Real.log x) ^ (2 : ℝ) ≤
        Real.log (Real.log (max 3 (Real.exp L₀))) ^ (2 : ℝ) :=
      Real.rpow_le_rpow hLL.le hmono (by norm_num)
    rw [← Real.exp_add]
    exact Real.one_le_exp (by linarith)
  · right
    push Not at hsmall
    have hL : L₀ ≤ Real.log x := by
      have h := Real.log_le_log (Real.exp_pos L₀) ((le_max_right _ _).trans hsmall)
      rwa [Real.log_exp] at h
    have hroom := hL₀ _ hL
    have hsqpos : 0 < Real.log (Real.log x) ^ (2 : ℝ) := Real.rpow_pos_of_pos hLL _
    refine ⟨⌈Real.log (Real.log x) ^ (2 : ℝ)⌉₊, Nat.one_le_ceil_iff.mpr hsqpos, ?_, ?_⟩
    · have hm : (⌈Real.log (Real.log x) ^ (2 : ℝ)⌉₊ : ℝ) ≤ (Real.log x / A) ^ B⁻¹ :=
        (Nat.ceil_lt_add_one hsqpos.le).le.trans hroom
      have hmB : (⌈Real.log (Real.log x) ^ (2 : ℝ)⌉₊ : ℝ) ^ B ≤ Real.log x / A :=
        calc (⌈Real.log (Real.log x) ^ (2 : ℝ)⌉₊ : ℝ) ^ B
            ≤ ((Real.log x / A) ^ B⁻¹) ^ B := Real.rpow_le_rpow (Nat.cast_nonneg _) hm hB.le
          _ = Real.log x / A := Real.rpow_inv_rpow (div_nonneg (by linarith) hA.le) hB.ne'
      have hAm : A * (⌈Real.log (Real.log x) ^ (2 : ℝ)⌉₊ : ℝ) ^ B ≤ Real.log x := by
        have h := mul_le_mul_of_nonneg_left hmB hA.le
        rwa [mul_div_cancel₀ _ hA.ne'] at h
      calc Real.exp (A * (⌈Real.log (Real.log x) ^ (2 : ℝ)⌉₊ : ℝ) ^ B)
          ≤ Real.exp (Real.log x) := Real.exp_le_exp.mpr hAm
        _ = x := Real.exp_log (by linarith)
    · have hceil : Real.log (Real.log x) ^ (2 : ℝ) ≤ (⌈Real.log (Real.log x) ^ (2 : ℝ)⌉₊ : ℝ) :=
        Nat.le_ceil _
      calc Real.exp (-(⌈Real.log (Real.log x) ^ (2 : ℝ)⌉₊ : ℝ))
          ≤ Real.exp (-(Real.log (Real.log x) ^ (2 : ℝ))) := Real.exp_le_exp.mpr (by linarith)
        _ ≤ Real.exp (Real.log (Real.log (max 3 (Real.exp L₀))) ^ (2 : ℝ)) *
            Real.exp (-(Real.log (Real.log x) ^ (2 : ℝ))) :=
          le_mul_of_one_le_left (Real.exp_pos _).le hD
