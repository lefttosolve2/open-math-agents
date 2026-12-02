import OMAReductions.R_mo_195250_R1
import Mathlib

open OMA.S_mo_195250

theorem OMA.solution : OMA.R_mo_195250_R1.H1 := by
  rintro ⟨A, hA, h⟩
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have l3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨A * (1 / Real.log 3 + 1 / Real.log 2), by positivity, fun N hN => ?_⟩
  obtain ⟨j, hj1, hjA, hodd⟩ := h N hN
  refine ⟨j, hj1, ?_, hodd⟩
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlogN2 : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hNR
  set L := Nat.log 3 N
  have hle : (3 : ℝ) ^ L ≤ N := by exact_mod_cast Nat.pow_log_le_self 3 (by omega : N ≠ 0)
  have hl := Real.log_le_log (by positivity) hle
  rw [Real.log_pow] at hl
  have hL : (L : ℝ) ≤ Real.log N / Real.log 3 := by
    rw [le_div_iff₀ l3]; nlinarith
  have h1 : (1 : ℝ) ≤ Real.log N / Real.log 2 := by
    rw [le_div_iff₀ l2]; linarith
  have hjR : (j : ℝ) ≤ (A : ℝ) * ((L : ℝ) + 1) := by exact_mod_cast hjA
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have key : (L : ℝ) + 1 ≤ (1 / Real.log 3 + 1 / Real.log 2) * Real.log N := by
    have e : (1 / Real.log 3 + 1 / Real.log 2) * Real.log N = Real.log N / Real.log 3 + Real.log N / Real.log 2 := by ring
    rw [e]; linarith
  calc (j : ℝ) ≤ (A : ℝ) * ((L : ℝ) + 1) := hjR
    _ ≤ (A : ℝ) * ((1 / Real.log 3 + 1 / Real.log 2) * Real.log N) := mul_le_mul_of_nonneg_left key hA0
    _ = (A : ℝ) * (1 / Real.log 3 + 1 / Real.log 2) * Real.log N := by ring
