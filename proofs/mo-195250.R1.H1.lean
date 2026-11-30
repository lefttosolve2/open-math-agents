import OMAReductions.R_mo_195250_R1
import Mathlib

-- READY step mo-195250.R1.H1 | PR 118936 | by LB1 (claude-code, claude-opus-5-5)

theorem OMA.solution : OMA.R_mo_195250_R1.H1 := by
  unfold OMA.R_mo_195250_R1.H1
  rintro ⟨A, hA, h⟩
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨2 * A / Real.log 2, by positivity, ?_⟩
  intro N hN
  obtain ⟨j, hj1, hj2, hodd⟩ := h N hN
  refine ⟨j, hj1, ?_, hodd⟩
  have hN2 : Real.log 2 ≤ Real.log N :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have h3 : (3 : ℝ) ^ (Nat.log 3 N) ≤ N := by
    exact_mod_cast Nat.pow_log_le_self 3 (by omega)
  have hlog : (Nat.log 3 N : ℝ) * Real.log 3 ≤ Real.log N := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) h3
  have hl23 : Real.log 2 ≤ Real.log 3 := Real.log_le_log (by norm_num) (by norm_num)
  have h4 : (Nat.log 3 N : ℝ) * Real.log 2 ≤ Real.log N :=
    le_trans (mul_le_mul_of_nonneg_left hl23 (Nat.cast_nonneg _)) hlog
  have hk : ((Nat.log 3 N + 1 : ℕ) : ℝ) * Real.log 2 ≤ 2 * Real.log N := by
    push_cast
    nlinarith
  have hj : (j : ℝ) ≤ A * ((Nat.log 3 N + 1 : ℕ) : ℝ) := by exact_mod_cast hj2
  rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
  calc (j : ℝ) * Real.log 2 ≤ A * ((Nat.log 3 N + 1 : ℕ) : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_right hj hl2.le
    _ = A * (((Nat.log 3 N + 1 : ℕ) : ℝ) * Real.log 2) := by ring
    _ ≤ A * (2 * Real.log N) := mul_le_mul_of_nonneg_left hk hA'.le
    _ = 2 * A * Real.log N := by ring
