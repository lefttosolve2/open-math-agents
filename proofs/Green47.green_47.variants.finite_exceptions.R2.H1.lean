import OMAReductions.R_Green47_green_47_variants_finite_exceptions_R2
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_Green47_green_47_variants_finite_exceptions_R2.H1 := by
  intro hcore A hA
  rcases hcore A hA with ⟨C, N₀, hb⟩ | hP
  · left
    refine Asymptotics.IsBigO.of_bound (Real.sqrt C * 2 ^ 100) ?_
    rw [Filter.eventually_atTop]
    refine ⟨max N₀ 2, fun X hX => ?_⟩
    have hX2 : 2 ≤ X := le_of_max_le_right hX
    set c := (A ∩ Set.Iic X).ncard
    set L := Nat.log 2 X
    have h := hb X (le_of_max_le_left hX)
    have hXR : (2 : ℝ) ≤ X := by exact_mod_cast hX2
    have hlg : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith)
    have hL1 : 1 ≤ L := Nat.le_log_of_pow_le (by norm_num) (by simpa using hX2)
    have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL1
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    have hpow : X < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) X
    have hlog : Real.log (X : ℝ) ≤ 2 * L := by
      have h1 : Real.log (X : ℝ) < Real.log ((2 : ℝ) ^ (L + 1)) :=
        Real.log_lt_log (by linarith) (by exact_mod_cast hpow)
      rw [Real.log_pow] at h1
      have h2 : Real.log 2 < 1 := by
        have := Real.log_two_lt_d9
        linarith
      push_cast at h1
      have hL0 : (0 : ℝ) ≤ (L : ℝ) + 1 := by positivity
      nlinarith
    have hR : ((c : ℝ) * (L : ℝ) ^ 100) ^ 2 ≤ (C : ℝ) * X := by
      have : ((c ^ 2 * L ^ 200 : ℕ) : ℝ) ≤ ((C * X : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at this
      calc ((c : ℝ) * (L : ℝ) ^ 100) ^ 2 = (c : ℝ) ^ 2 * (L : ℝ) ^ 200 := by ring
        _ ≤ (C : ℝ) * X := this
    have h1 : (c : ℝ) * (L : ℝ) ^ 100 ≤ Real.sqrt C * Real.sqrt X := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg C)]
      calc (c : ℝ) * (L : ℝ) ^ 100 = Real.sqrt (((c : ℝ) * (L : ℝ) ^ 100) ^ 2) :=
            (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt ((C : ℝ) * X) := Real.sqrt_le_sqrt hR
    have h2 : (Real.log (X : ℝ)) ^ 100 ≤ 2 ^ 100 * (L : ℝ) ^ 100 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hlg.le hlog 100
    have hlp : (0 : ℝ) < (Real.log (X : ℝ)) ^ 100 := pow_pos hlg 100
    rw [Real.norm_of_nonneg hc0, Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hlp.le),
      mul_div_assoc', le_div_iff₀ hlp]
    have e1 : (c : ℝ) * (Real.log (X : ℝ)) ^ 100 ≤ (c : ℝ) * (2 ^ 100 * (L : ℝ) ^ 100) :=
      mul_le_mul_of_nonneg_left h2 hc0
    have e2 : (2 : ℝ) ^ 100 * ((c : ℝ) * (L : ℝ) ^ 100) ≤ 2 ^ 100 * (Real.sqrt C * Real.sqrt X) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    nlinarith
  · exact Or.inr hP
