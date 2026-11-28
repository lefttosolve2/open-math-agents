import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1
import Mathlib

/-!
# Large-Prime Single-Hit Collapse and Logarithmic Carry Window for `R3.H2.R1.H2`

We split `OMA.R_Erdos396_erdos_396_R3_H2_R1.H2` into three steps:
1. `H1`: for primes `p > k + 1`, at most one shift `n - i` (`i ≤ k`) is divisible by `p`,
   collapsing `∑ i ∈ range (k + 1), padicValNat p (n - i)` to a pointwise bound.
2. `H2`: logarithmic carry window inclusion `Icc 1 (Nat.log p (2 * n)) ⊆ Ico 1 (2 * n + 1)`.
3. `H3`: smooth-prefix plus pointwise logarithmic-window carry existence with `k + 1 ≤ B`.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1

open Finset

/-- Large-prime single-hit collapse of shifted `p`-adic valuations over `Finset.range (k + 1)`. -/
def H1 : Prop :=
  ∀ k n p m : ℕ, p.Prime → k < n → k + 1 < p →
    (∀ i ≤ k, padicValNat p (n - i) ≤ m) →
    ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ m

/-- Logarithmic carry-window cardinality is bounded by the `Finset.Ico 1 (2 * n + 1)` count. -/
def H2 : Prop :=
  ∀ p n : ℕ,
    ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card ≤
      ((Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card

/-- Smooth-prefix plus pointwise large-prime logarithmic-window carry existence (`k + 1 ≤ B`). -/
def H3 : Prop :=
  ∀ k : ℕ, ∃ B n : ℕ, k + 1 ≤ B ∧ k < n ∧ ∃ L : ℕ → ℕ,
    (∀ p : ℕ, p.Prime → p ≤ B →
      p ^ L p ∣ n + 1 ∧ ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ L p) ∧
    (∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
      padicValNat p (n - i) ≤
        ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card)

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R3_H2_R1.H2 := by
  intro h1 h2 h3 k
  obtain ⟨B, n, hkB, hkn, L, hsmall, hlarge⟩ := h3 k
  refine ⟨B, n, hkn, L, hsmall, fun p hp hBp => ?_⟩
  have hcol := h1 k n p
    (((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card)
    hp hkn (by omega) (hlarge p hp hBp)
  exact hcol.trans (h2 p n)

end OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1
