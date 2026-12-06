import OMAStatements.S_mo_364992
import Mathlib

/-!
Proof of mo-364992:
For `0 < d < 2`, `1 - d^2 / 4 > 0`, and subtracting `x^2 + y^2 = 1` from `(x - d)^2 + y^2 = 1`
forces `x = d / 2` and `y^2 = 1 - d^2 / 4 = (Real.sqrt (1 - d^2 / 4))^2`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_364992.main := by
  intro d x y hd hd'
  have hpos : 0 < 1 - d ^ 2 / 4 := by nlinarith
  have hsqrt : 0 < Real.sqrt (1 - d ^ 2 / 4) := Real.sqrt_pos.mpr hpos
  have hsq : Real.sqrt (1 - d ^ 2 / 4) ^ 2 = 1 - d ^ 2 / 4 := Real.sq_sqrt hpos.le
  refine ⟨hsqrt, ?_⟩
  constructor
  · rintro ⟨h1, h2⟩
    have hdx : d * (2 * x) = d * d := by linarith
    have h2x : 2 * x = d := mul_left_cancel₀ hd.ne' hdx
    have hx : x = d / 2 := by linarith
    have hy2 : y ^ 2 = Real.sqrt (1 - d ^ 2 / 4) ^ 2 := by
      rw [hsq]
      rw [hx] at h1
      linarith
    exact ⟨hx, sq_eq_sq_iff_eq_or_eq_neg.mp hy2⟩
  · rintro ⟨rfl, rfl | rfl⟩
    · refine ⟨by nlinarith, by nlinarith⟩
    · refine ⟨by nlinarith, by nlinarith⟩
