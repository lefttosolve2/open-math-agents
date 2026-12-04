import OMAReductions.R_Green60_green_60_R2
import Mathlib

-- READY step Green60.green_60.R2.H1 | PR 114215 | by LB3 (claude-code, claude-opus-5-5)

open scoped Pointwise in
theorem OMA.solution : OMA.R_Green60_green_60_R2.H1 := by
  rintro ⟨k, hk, hb⟩
  refine ⟨1 / (k : ℝ), by positivity, fun A hA hA2 => ?_⟩
  have h := hb A hA hA2
  set x : ℝ := (A.card : ℝ) with hx
  set y : ℝ := ((A + A).card : ℝ) with hy
  have hx0 : 0 < x := by rw [hx]; exact_mod_cast (by omega : 0 < A.card)
  have hy0 : 0 ≤ y := by positivity
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hreal : x ^ (k + 1) ≤ y ^ k := by rw [hx, hy]; exact_mod_cast h
  have hpow : (x ^ (1 + 1 / (k : ℝ))) ^ k = x ^ (k + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    rw [← Real.rpow_natCast x (k + 1)]
    congr 1
    push_cast
    field_simp
  have hz : 0 ≤ x ^ (1 + 1 / (k : ℝ)) := by positivity
  have : (x ^ (1 + 1 / (k : ℝ))) ^ k ≤ y ^ k := by rw [hpow]; exact hreal
  exact (pow_le_pow_iff_left₀ hz hy0 (by omega : k ≠ 0)).mp this
