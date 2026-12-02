import OMAReductions.R_mo_510326_R1
import Mathlib

/-!
# Proof of `mo-510326.R1.H1`

Bridge: with `w` the number of prime factors, `3^(3^w) ≤ m` gives `log m ≥ 3^w log 3 > 3^w`, hence
`log (log m) > log (3^w) = w log 3 ≥ w`.
-/

theorem OMA.solution : OMA.R_mo_510326_R1.H1 := by
  rintro ⟨N₀, h⟩
  refine ⟨N₀, fun n hn hodd => ?_⟩
  obtain ⟨k, m, hm3, hnm, hle⟩ := h n hn hodd
  refine ⟨k, m, hm3, hnm, ?_⟩
  set w := m.primeFactorsList.length
  have hlog3 : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have := Real.exp_one_lt_d9
    norm_num at this ⊢
    linarith
  have hR : (3 : ℝ) ^ (3 ^ w) ≤ (m : ℝ) := by exact_mod_cast hle
  have hpos : (0 : ℝ) < (3 : ℝ) ^ (3 ^ w) := by positivity
  have h1 : ((3 ^ w : ℕ) : ℝ) * Real.log 3 ≤ Real.log m := by
    rw [← Real.log_pow]
    exact Real.log_le_log hpos hR
  have h3w : (0 : ℝ) < ((3 ^ w : ℕ) : ℝ) := by positivity
  have h2 : ((3 ^ w : ℕ) : ℝ) < Real.log m := by nlinarith
  have h4 : Real.log ((3 ^ w : ℕ) : ℝ) < Real.log (Real.log m) := Real.log_lt_log h3w h2
  rw [Nat.cast_pow, Real.log_pow] at h4
  have hw : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
  push_cast at h4
  nlinarith
