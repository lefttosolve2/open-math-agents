import OMAReductions.R_Erdos933_erdos_933_R1_H2_R1
import Mathlib

-- Step Erdos933.erdos_933.R1.H2.R1.H1: hypothesis H1 of reduction Erdos933.erdos_933.R1.H2.R1

/-!
# Erdos933.erdos_933.R1.H2.R1.H1

Bridge between the real form and the integer form. With `M = ⌊C⌋`:
`M * Nat.log 3 n ≤ C * log n` (as `Nat.log 3 n ≤ log n`), and
`(C + 1) * log n ≤ (M + 2) * (Nat.log 2 n + 1)` (as `log n ≤ Nat.log 2 n + 1`).
-/

namespace Erdos933Bridge

theorem log_le_log2 (n : ℕ) : Real.log n ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h1 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have h2 : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by exact_mod_cast h1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have h3 : Real.log n < (Nat.log 2 n + 1 : ℕ) * Real.log 2 := by
    rw [← Real.log_pow]
    exact Real.log_lt_log hnpos (by exact_mod_cast h2)
  have h4 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have h5 : (0 : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

theorem log3_le_log (n : ℕ) : ((Nat.log 3 n : ℕ) : ℝ) ≤ Real.log n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h1 : 3 ^ Nat.log 3 n ≤ n := Nat.pow_log_le_self 3 (by omega)
  have h2 : ((3 : ℝ)) ^ Nat.log 3 n ≤ (n : ℝ) := by exact_mod_cast h1
  have h3 : (Nat.log 3 n : ℝ) * Real.log 3 ≤ Real.log n := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) h2
  have h4 : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  have h5 : (0 : ℝ) ≤ (Nat.log 3 n : ℝ) := Nat.cast_nonneg _
  nlinarith

end Erdos933Bridge

theorem OMA.solution : OMA.R_Erdos933_erdos_933_R1_H2_R1.H1 := by
  intro h C hC hinf
  set M := ⌊C⌋₊ with hMdef
  have hMC : (M : ℝ) ≤ C := Nat.floor_le hC.le
  have hCM : C < M + 1 := Nat.lt_floor_add_one C
  have step := h M (fun N => by
    obtain ⟨n, hn, hnN⟩ := hinf.exists_gt N
    refine ⟨n, hnN.le, ?_⟩
    rw [Set.mem_setOf_eq] at hn
    generalize 2 ^ Erdos933.k n * 3 ^ Erdos933.l n = x at hn ⊢
    have hl := Erdos933Bridge.log3_le_log n
    have hX : ((M * n * Nat.log 3 n : ℕ) : ℝ) < (x : ℝ) := by
      calc ((M * n * Nat.log 3 n : ℕ) : ℝ) = (M : ℝ) * n * ((Nat.log 3 n : ℕ) : ℝ) := by
            push_cast; ring
        _ ≤ C * n * Real.log n := by gcongr
        _ < _ := hn
    exact Nat.cast_lt.mp hX)
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨n, hn, hlt⟩ := step (N + 1)
  refine ⟨n, ?_, by omega⟩
  rw [Set.mem_setOf_eq]
  generalize 2 ^ Erdos933.k n * 3 ^ Erdos933.l n = x at hlt ⊢
  have hl := Erdos933Bridge.log_le_log2 n
  have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
  have hY := (Nat.cast_lt (α := ℝ)).mpr hlt
  calc (C + 1) * (n : ℝ) * Real.log n ≤ ((M : ℝ) + 2) * n * ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)) hl hlog0
          (by positivity)
    _ = (((M + 2) * n * (Nat.log 2 n + 1) : ℕ) : ℝ) := by push_cast; ring
    _ < _ := hY
