import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3
import Mathlib

/-!
# Large-Prime Single-Hit Collapse and Logarithmic Legendre Window for `R3.H2.R3.H2`

We split `OMA.R_Erdos396_erdos_396_R3_H2_R3.H2` into three steps:
1. `H1`: for primes `p > k + 1`, at most one shift `n - i` (`i ≤ k`) is divisible by `p`,
   collapsing `∑ i ∈ range (k + 1), padicValNat p (n - i)` to a pointwise bound.
2. `H2`: monotonicity of the Legendre quotient-difference sum from `Icc 1 (Nat.log p (2 * n))`
   to `Ico 1 (2 * n + 1)`.
3. `H3`: split small-prime (`p ≤ k + 1`) and pointwise large-prime (`k + 1 < p`) Legendre-sum
   solvability over the logarithmic window `Icc 1 (Nat.log p (2 * n))`.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1

open Finset

/-- Large-prime single-hit collapse of shifted `p`-adic valuations over `Finset.range (k + 1)`. -/
def H1 : Prop :=
  ∀ k n p m : ℕ, p.Prime → k < n → k + 1 < p →
    (∀ i ≤ k, padicValNat p (n - i) ≤ m) →
    ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ m

/-- Monotonicity of Legendre's floor-quotient difference sum from the logarithmic window
`Icc 1 (Nat.log p (2 * n))` to `Ico 1 (2 * n + 1)`. -/
def H2 : Prop :=
  ∀ p n : ℕ,
    ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)) ≤
      ∑ j ∈ Ico 1 (2 * n + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j))

/-- Split small-prime and pointwise large-prime Legendre-sum inequalities on the logarithmic window. -/
def H3 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 →
      ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤
        ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j))) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → ∀ i ≤ k,
      padicValNat p (n - i) ≤
        ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)))

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R3_H2_R3.H2 := by
  intro h1 h2 h3 k
  obtain ⟨n, hkn, hsmall, hlarge⟩ := h3 k
  refine ⟨n, hkn, fun p hp => ?_⟩
  by_cases hpk : p ≤ k + 1
  · exact (hsmall p hp hpk).trans (h2 p n)
  · have hcol := h1 k n p
      (∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)))
      hp hkn (by omega) (hlarge p hp (by omega))
    exact hcol.trans (h2 p n)

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1
