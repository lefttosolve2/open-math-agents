import OMAReductions.R_RamanujanTau_ramanujan_petersson_R2
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_RamanujanTau_ramanujan_petersson_R2.H1 := by
  unfold OMA.R_RamanujanTau_ramanujan_petersson_R2.H1
  intro h p hp
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have hb : ((RamanujanTau.τ p : ℤ) : ℝ) ^ 2 ≤ 4 * (p : ℝ) ^ 11 := by exact_mod_cast h p hp
  have e : Real.sqrt (4 * (p : ℝ) ^ 11) = 2 * (p : ℝ) ^ ((11 : ℝ) / 2) := by
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [Real.sqrt_mul (by norm_num), h4, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hp0]
    norm_num
  have key : |((RamanujanTau.τ p : ℤ) : ℝ)| ≤ 2 * (p : ℝ) ^ ((11 : ℝ) / 2) := e ▸ Real.abs_le_sqrt hb
  first
    | exact key
    | exact_mod_cast key
    | simpa [Int.cast_abs] using key
