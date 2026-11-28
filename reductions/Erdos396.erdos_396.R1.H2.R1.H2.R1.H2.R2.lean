import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1
import Mathlib

/-!
# Kummer Prefix Carry and Truncated Legendre Sum Reduction for `Erdos396.R1.H2.R1.H2.R1.H2`

We reduce the residual linear-form search `OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1.H2`
via two unconditional carry bounds on `Icc 1 (Nat.log p (2 * n))`:

1. `H1`: `p ^ L ∣ n + 1` forces at least `L` carries in `Icc 1 (Nat.log p (2 * n))`.
2. `H2`: the truncated Legendre sum on `Icc 1 (Nat.log p (2 * n))` is bounded above
   by the Kummer carry count.
3. `H3`: residual progression parameter existence equipped with `H1` and `H2`.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2

open Finset

/-- Prefix Kummer carry generation from `p ^ L ∣ n + 1`. -/
def H1 : Prop :=
  ∀ p n L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 →
    L ≤ ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card

/-- Truncated Legendre sum upper bound by Kummer carry count. -/
def H2 : Prop :=
  ∀ p n : ℕ, p.Prime →
    ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)) ≤
      ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card

/-- Residual progression parameter existence equipped with `H1` and `H2`. -/
def H3 : Prop :=
  (∀ p n L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 →
    L ≤ ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) →
  (∀ p n : ℕ, p.Prime →
    ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)) ≤
      ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) →
  ∃ t : ℕ,
    let M := 2431 * Nat.factorial 18
    let n := M * (t + 1) - 1
    ∀ i ∈ range 18, let q := M / (i + 1) * (t + 1) - 1
      ∀ p ∈ q.primeFactors, q.factorization p ≤
        ((Ico 1 (Nat.log p (n + n) + 1)).filter fun a =>
          p ^ a ≤ n % p ^ a + n % p ^ a).card

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3
  exact h3 h1 h2

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2
