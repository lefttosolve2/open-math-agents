import OMAReductions.R_Green66_green_66_R2
import Mathlib

-- READY step Green66.green_66.R2.H1 | PR 115263 | by LB3 (claude-code, claude-opus-5-5)

open Filter in
theorem OMA.solution : OMA.R_Green66_green_66_R2.H1 := by
  rintro ⟨M₀, hM⟩
  rw [Filter.eventually_atTop]
  refine ⟨(M₀ : ℝ) + 1, fun X hX => ?_⟩
  have hM0 : (0 : ℝ) ≤ M₀ := Nat.cast_nonneg _
  have hX0 : 0 ≤ X := by linarith
  have hMX : ((⌊X⌋₊ : ℕ) : ℝ) ≤ X := Nat.floor_le hX0
  have hXM : X < ((⌊X⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one X
  have hM₀ : M₀ ≤ ⌊X⌋₊ := Nat.le_floor (by linarith)
  obtain ⟨n, hn, hsq, hb⟩ := hM ⌊X⌋₊ hM₀
  refine ⟨n, hsq, ?_, ?_⟩
  · have hd : ((⌊X⌋₊ + 1 - n : ℕ) : ℝ) = ((⌊X⌋₊ : ℕ) : ℝ) + 1 - n := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hb' : (10 : ℝ) ^ 4 * ((⌊X⌋₊ + 1 - n : ℕ) : ℝ) ^ 4 ≤ ((⌊X⌋₊ : ℕ) : ℝ) := by
      exact_mod_cast hb
    set d : ℝ := ((⌊X⌋₊ + 1 - n : ℕ) : ℝ) with hdd
    have hd0 : 0 ≤ d := by rw [hdd]; positivity
    have h4 : (10 * d) ^ 4 ≤ X := by rw [mul_pow]; linarith
    have hroot : 10 * d ≤ X ^ (1 / 4 : ℝ) := by
      have h := Real.rpow_le_rpow (by positivity) h4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h
      norm_num at h
      exact h
    linarith
  · exact le_trans (by exact_mod_cast hn) hMX
