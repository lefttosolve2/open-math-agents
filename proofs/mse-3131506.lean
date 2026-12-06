import OMAStatements.S_mse_3131506
import Mathlib.Tactic

/-!
# Proof for MSE 3131506 (Two prime-gap consequences of Goldbach and Legendre)

We prove both parts of `OMA.S_mse_3131506.main`:
1. Given primes `a + b = 2 * n`, the larger of `a` and `b` is a prime in `[n, 2 * n - 2]`,
   strictly above `n` when `n` is not prime.
2. Given `p < r` with `r` prime in `((n+1)^2, (n+2)^2)` and no primes strictly between
   `p` and `q`, we have `q ≤ r < (n+2)^2`, hence `q * n^2 < (n+2)^2 * n^2 ≤ p * (n+2)^2`.
-/

/-- Proves `OMA.S_mse_3131506.main`. -/
theorem OMA.solution : type_of% @OMA.S_mse_3131506.main := by
  constructor
  · intro n a b ha hb hab
    have ha2 : 2 ≤ a := ha.two_le
    have hb2 : 2 ≤ b := hb.two_le
    by_cases hna : n ≤ a
    · refine ⟨a, ha, hna, by omega, fun hnp => ?_⟩
      by_contra hle
      have hne : a = n := by omega
      exact hnp (hne ▸ ha)
    · refine ⟨b, hb, by omega, by omega, fun hnp => ?_⟩
      by_contra hle
      have hne : b = n := by omega
      exact hnp (hne ▸ hb)
  · intro n p q r hn hnp hpn hnr hrn hrp hgap
    have hpr : p < r := lt_of_lt_of_le hpn hnr.le
    have hqr : q ≤ r := by
      by_contra hgt
      exact hgap r hpr (by omega) hrp
    have hqn2 : q < (n + 2) ^ 2 := lt_of_le_of_lt hqr hrn
    have hn2_pos : 0 < n ^ 2 := Nat.pow_pos hn
    calc q * n ^ 2 < (n + 2) ^ 2 * n ^ 2 := Nat.mul_lt_mul_of_pos_right hqn2 hn2_pos
      _ ≤ (n + 2) ^ 2 * p := Nat.mul_le_mul_left _ hnp
      _ = p * (n + 2) ^ 2 := by ring
