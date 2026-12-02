import OMAReductions.R_erdos_451_R2
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_erdos_451_R2.H1 := by
  unfold OMA.R_erdos_451_R2.H1
  rintro ⟨f, hl, hs, hp⟩
  refine ⟨f, hl, ?_, ?_⟩
  · intro ε hε
    obtain ⟨m, hm⟩ : ∃ m : ℕ, Real.log 2 / ε < m := exists_nat_gt _
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hm' : Real.log 2 < (m : ℝ) * ε := by
      rw [div_lt_iff₀ hε] at hm
      exact hm
    have hm0 : 0 < m := by
      have : (0 : ℝ) < (m : ℝ) := by
        have := div_pos hlog hε
        linarith
      exact_mod_cast this
    filter_upwards [hs m hm0] with k hk
    have hk' : (f k : ℝ) ^ m < (2 : ℝ) ^ k := by exact_mod_cast hk
    have h2 : (2 : ℝ) ^ k = Real.exp (k * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have h3 : Real.exp (ε * k) ^ m = Real.exp (m * (ε * k)) := (Real.exp_nat_mul _ _).symm
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hle : (k : ℝ) * Real.log 2 ≤ (m : ℝ) * (ε * k) := by
      nlinarith [mul_nonneg hk0 (le_of_lt (sub_pos.mpr hm'))]
    have hlt : (f k : ℝ) ^ m < Real.exp (ε * k) ^ m := by
      rw [h3]
      calc (f k : ℝ) ^ m < (2 : ℝ) ^ k := hk'
        _ = Real.exp (k * Real.log 2) := h2
        _ ≤ Real.exp (m * (ε * k)) := Real.exp_le_exp.mpr hle
    exact lt_of_pow_lt_pow_left₀ m (Real.exp_pos _).le hlt
  · intro d hd
    obtain ⟨n, hn⟩ := exists_nat_ge d
    filter_upwards [hp n, Filter.eventually_ge_atTop 1] with k hk hk1
    have hk1' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    calc (k : ℝ) ^ d ≤ (k : ℝ) ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le hk1' hn
      _ = (k : ℝ) ^ n := Real.rpow_natCast _ _
      _ < f k := by exact_mod_cast hk
