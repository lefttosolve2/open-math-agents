import OMAReductions.R_Erdos365_erdos_365_parts_ii_R2
import Mathlib

/-!
# Proof of `Erdos365.erdos_365.parts.ii.R2.H1`

Bridge: for `x ≥ 2`, `1 ≤ ⌊log₂ x⌋` and `⌊log₂ x⌋ log 2 ≤ log x`, so
`⌊log₂ x⌋ + 1 ≤ 2 ⌊log₂ x⌋ ≤ 3 log x`; hence `P(x) ≤ C (3 log x)^k ≤ (C + 1) 3^k (log x)^k`.
-/

open Filter in
theorem OMA.solution : OMA.R_Erdos365_erdos_365_parts_ii_R2.H1 := by
  rintro ⟨C, k, N, h⟩
  refine ⟨((C:ℝ) + 1) * 3 ^ k, by positivity, k, ?_⟩
  filter_upwards [eventually_ge_atTop (max N 2)] with x hx
  have hx2 : 2 ≤ x := le_of_max_le_right hx
  have h1 := h x (le_of_max_le_left hx)
  have hlg : 1 ≤ Nat.log 2 x := Nat.log_pos (by norm_num) hx2
  have hpow : ((2:ℝ)) ^ (Nat.log 2 x) ≤ (x:ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  have hl2 := Real.log_two_gt_d9
  have hlgR : (1:ℝ) ≤ (Nat.log 2 x : ℝ) := by exact_mod_cast hlg
  have hL : ((Nat.log 2 x + 1 : ℕ) : ℝ) ≤ 3 * Real.log x := by
    push_cast
    nlinarith
  have hL0 : (0:ℝ) ≤ ((Nat.log 2 x + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hcast : ({n : ℕ | 0 < n ∧ n ≤ x ∧ Nat.Powerful n ∧ Nat.Powerful (n + 1)}.ncard : ℝ) ≤
      (C:ℝ) * ((Nat.log 2 x + 1 : ℕ) : ℝ) ^ k := by exact_mod_cast h1
  have hlogx : 0 ≤ Real.log x := by linarith
  calc _ ≤ (C:ℝ) * ((Nat.log 2 x + 1 : ℕ) : ℝ) ^ k := hcast
    _ ≤ (C:ℝ) * (3 * Real.log x) ^ k := by gcongr
    _ = (C:ℝ) * 3 ^ k * Real.log x ^ k := by ring
    _ ≤ ((C:ℝ) + 1) * 3 ^ k * Real.log x ^ k := by gcongr; linarith
