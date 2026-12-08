import OMAReductions.R_oeis_a088104_R1_H2_R1

/-! A crude upper bound for the `n`-th prime: `pr n ≤ 100 (n - 1)²` for `n ≥ 2`.

Write `m = n - 1 ≥ 1` and `N = 100 m²`. Mathlib's Chebyshev lower bound `Chebyshev.pi_ge` gives
`(N log 2 - log (N + 1)) / log N ≤ π N`. From `log x ≤ x - 1` we get `log (10 m) ≤ 10 m - 1`,
so `log N = 2 log (10 m) ≤ 20 m - 2`, and `log (N + 1) ≤ 2 log (10 m + 1) ≤ 20 m`. Together
with `log 2 > 0.693` this gives `N log 2 - log (N + 1) > m log N`, that is `m < π N`. Since
`π N` counts the primes up to `N`, `Nat.nth_lt_of_lt_count` yields `nth Prime m < N + 1`,
which is the claim `pr n ≤ 100 (n - 1)²`. -/

open OMA.S_oeis_a088104

namespace A088104PrBound

/-- Chebyshev's bound forces more than `m` primes up to `100 m²` once `m ≥ 1`. -/
theorem lt_primeCounting (m : ℕ) (hm : 1 ≤ m) : m < Nat.primeCounting (100 * m ^ 2) := by
  have h := Chebyshev.pi_ge (100 * m ^ 2)
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hcast : ((100 * m ^ 2 : ℕ) : ℝ) = 100 * (m : ℝ) ^ 2 := by push_cast; ring
  rw [hcast] at h
  have hN : (100 : ℝ) * (m : ℝ) ^ 2 = (10 * (m : ℝ)) ^ 2 := by ring
  have hlog10m : Real.log (10 * (m : ℝ)) ≤ 10 * (m : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hlogN : Real.log (100 * (m : ℝ) ^ 2) ≤ 20 * (m : ℝ) - 2 := by
    rw [hN, Real.log_pow]
    push_cast
    linarith
  have hlog10m1 : Real.log (10 * (m : ℝ) + 1) ≤ 10 * (m : ℝ) := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 10 * (m : ℝ) + 1 by positivity)
    linarith
  have hlogN1 : Real.log (100 * (m : ℝ) ^ 2 + 1) ≤ 20 * (m : ℝ) := by
    have h1 : Real.log (100 * (m : ℝ) ^ 2 + 1) ≤ Real.log ((10 * (m : ℝ) + 1) ^ 2) :=
      Real.log_le_log (by positivity) (by nlinarith)
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith
  have hlogpos : 0 < Real.log (100 * (m : ℝ) ^ 2) := Real.log_pos (by nlinarith)
  have hlog2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hmm : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have hA : (m : ℝ) * Real.log (100 * (m : ℝ) ^ 2) ≤ (m : ℝ) * (20 * (m : ℝ) - 2) :=
    mul_le_mul_of_nonneg_left hlogN (by positivity)
  have hB : 100 * (m : ℝ) ^ 2 * 0.6931471803 < 100 * (m : ℝ) ^ 2 * Real.log 2 :=
    mul_lt_mul_of_pos_left hlog2 (by positivity)
  have key : (m : ℝ) < (100 * (m : ℝ) ^ 2 * Real.log 2 - Real.log (100 * (m : ℝ) ^ 2 + 1)) /
      Real.log (100 * (m : ℝ) ^ 2) := by
    rw [lt_div_iff₀ hlogpos]
    nlinarith
  have : (m : ℝ) < (Nat.primeCounting (100 * m ^ 2) : ℝ) := lt_of_lt_of_le key h
  exact_mod_cast this

end A088104PrBound

theorem OMA.solution : OMA.R_oeis_a088104_R1_H2_R1.H2 := by
  intro n hn
  have h := A088104PrBound.lt_primeCounting (n - 1) (by omega)
  have h2 : Nat.nth Nat.Prime (n - 1) < 100 * (n - 1) ^ 2 + 1 := Nat.nth_lt_of_lt_count h
  show Nat.nth Nat.Prime (n - 1) ≤ 100 * (n - 1) ^ 2
  omega
