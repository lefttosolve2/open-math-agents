import OMAStatements.S_mse_1527309
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1527309.main := by
  constructor
  · intro A B C D E h
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    have hle : Real.sqrt 2 ≤ 2 := by nlinarith
    have hr2 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by linear_combination hs / 4
    have p1 := h 1 ⟨by norm_num, by norm_num⟩
    have p2 := h (-1) ⟨by norm_num, by norm_num⟩
    have p0 := h 0 ⟨by norm_num, by norm_num⟩
    have pr := h (Real.sqrt 2 / 2) ⟨by linarith, by linarith⟩
    have pm := h (-(Real.sqrt 2 / 2)) ⟨by linarith, by linarith⟩
    have er : A * (Real.sqrt 2 / 2) ^ 4 + B * (Real.sqrt 2 / 2) ^ 3 + C * (Real.sqrt 2 / 2) ^ 2 + D * (Real.sqrt 2 / 2) + E =
        A / 4 + B * (Real.sqrt 2 / 2) / 2 + C / 2 + D * (Real.sqrt 2 / 2) + E := by
      linear_combination (A * ((Real.sqrt 2 / 2) ^ 2 + 1 / 2) + B * (Real.sqrt 2 / 2) + C) * hr2
    have em : A * (-(Real.sqrt 2 / 2)) ^ 4 + B * (-(Real.sqrt 2 / 2)) ^ 3 + C * (-(Real.sqrt 2 / 2)) ^ 2 + D * (-(Real.sqrt 2 / 2)) + E =
        A / 4 - B * (Real.sqrt 2 / 2) / 2 + C / 2 - D * (Real.sqrt 2 / 2) + E := by
      linear_combination (A * ((Real.sqrt 2 / 2) ^ 2 + 1 / 2) - B * (Real.sqrt 2 / 2) + C) * hr2
    rw [er] at pr
    rw [em] at pm
    norm_num at p1 p2 p0
    linarith [p1.1, p1.2, p2.1, p2.2, p0.1, p0.2, pr.1, pr.2, pm.1, pm.2]
  · refine ⟨0, -4, 0, 1, fun x hx => ?_⟩
    have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    constructor
    · nlinarith [sq_nonneg (2 * x ^ 2 - 1)]
    · nlinarith [mul_nonneg (sq_nonneg x) (by linarith : (0 : ℝ) ≤ 1 - x ^ 2)]
