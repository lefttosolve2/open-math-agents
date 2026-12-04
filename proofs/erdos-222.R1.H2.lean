import OMAReductions.R_erdos_222_R1
import Mathlib

/-!
# Proof of `erdos-222.R1.H2` (Bambah–Chowla Sum-of-Two-Squares Interval Bound)
Two-layer top-down integer square-root peeling (`x = ⌊√n⌋`, `y = ⌊√(n - x²)⌋ + 1`, `C = 5`).
-/

theorem OMA.solution : OMA.R_erdos_222_R1.H2 := by
  refine ⟨5, fun n hn => ?_⟩
  let x : ℕ := Nat.sqrt n
  let r : ℕ := n - x ^ 2
  let s : ℕ := Nat.sqrt r
  refine ⟨x, s + 1, ?_, ?_⟩
  · have hx_le : x ^ 2 ≤ n := by
      simpa [x, sq] using Nat.sqrt_le n
    have hs_lt : r < (s + 1) ^ 2 := by
      simpa [s, sq, Nat.succ_eq_add_one] using Nat.lt_succ_sqrt r
    omega
  · have hx_le : x ^ 2 ≤ n := by
      simpa [x, sq] using Nat.sqrt_le n
    have hx_lt : n < (x + 1) ^ 2 := by
      simpa [x, sq, Nat.succ_eq_add_one] using Nat.lt_succ_sqrt n
    have hr_eq : x ^ 2 + r = n := Nat.add_sub_of_le hx_le
    have hr_le : r ≤ 2 * x := by
      have hexp : (x + 1) ^ 2 = x ^ 2 + 2 * x + 1 := by ring
      omega
    have hs_le : s ^ 2 ≤ r := by
      simpa [s, sq] using Nat.sqrt_le r
    have hsum_nat : x ^ 2 + (s + 1) ^ 2 ≤ n + 2 * s + 1 := by
      have hexp : (s + 1) ^ 2 = s ^ 2 + 2 * s + 1 := by ring
      omega
    have hs2_le : s ^ 2 ≤ 2 * x := le_trans hs_le hr_le
    have hs4_nat : (s ^ 2) ^ 2 ≤ 16 * n := by
      calc
        (s ^ 2) ^ 2 ≤ (2 * x) ^ 2 := Nat.pow_le_pow_left hs2_le 2
        _ = 4 * x ^ 2 := by ring
        _ ≤ 16 * n := by omega
    let q : ℝ := (n : ℝ) ^ ((1 : ℝ) / 4)
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hq0 : 0 ≤ q := Real.rpow_nonneg hn0 ((1 : ℝ) / 4)
    have hq1 : 1 ≤ q := Real.one_le_rpow hn1 (by norm_num)
    have hq4 : q ^ 4 = (n : ℝ) := by
      dsimp [q]
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hn0]
      norm_num
    have hs4_real : ((s : ℝ) ^ 2) ^ 2 ≤ ((2 * q) ^ 2) ^ 2 := by
      have hcast : (((s ^ 2) ^ 2 : ℕ) : ℝ) ≤ ((16 * n : ℕ) : ℝ) := by exact_mod_cast hs4_nat
      push_cast at hcast
      have h16 : ((2 * q) ^ 2) ^ 2 = 16 * (n : ℝ) := by
        calc
          ((2 * q) ^ 2) ^ 2 = 16 * q ^ 4 := by ring
          _ = 16 * (n : ℝ) := by rw [hq4]
      linarith
    have hs_bound : (s : ℝ) ≤ 2 * q := by
      by_contra hlt
      have h1 : (2 * q) ^ 2 < (s : ℝ) ^ 2 := by nlinarith
      have h2 : ((2 * q) ^ 2) ^ 2 < ((s : ℝ) ^ 2) ^ 2 := by
        nlinarith [sq_nonneg (2 * q)]
      linarith
    have hsum_real : ((x ^ 2 + (s + 1) ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) + 2 * (s : ℝ) + 1 := by
      exact_mod_cast hsum_nat
    dsimp [q] at hs_bound hq1
    linarith
