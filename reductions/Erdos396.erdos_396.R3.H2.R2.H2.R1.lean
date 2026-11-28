import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2
import Mathlib

/-!
# Smooth-Prefix Logarithmic Carry & Legendre Quotient-Sum Reduction for `R3.H2.R2.H2`

We split `OMA.R_Erdos396_erdos_396_R3_H2_R2.H2` into three steps:
1. `H1`: when `p ^ L ∣ n + 1` with `0 < n`, every `j ∈ Icc 1 L` lies inside
   `Icc 1 (Nat.log p (2 * n))` and produces a carry `p ^ j ≤ 2 * (n % p ^ j)`.
2. `H2`: Legendre's quotient-difference sum over `Icc 1 (Nat.log p (2 * n))` lower-bounds
   the logarithmic carry count.
3. `H3`: smooth-prefix small-prime alignment combined with large-prime Legendre sums.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1

open Finset

/-- Prefix all-`(p - 1)` carry theorem inside the logarithmic window `Icc 1 (Nat.log p (2 * n))`. -/
def H1 : Prop :=
  ∀ p n L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 →
    L ≤ ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card

/-- Legendre's quotient-difference sum over `Icc 1 (Nat.log p (2 * n))` is bounded above by the
base-`p` carry count on the same window. -/
def H2 : Prop :=
  ∀ p n : ℕ, p.Prime →
    ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)) ≤
      ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card

/-- Smooth-prefix alignment for small primes `p ≤ k + 1` paired with pointwise Legendre-sum
bounds for large primes `k + 1 < p`. -/
def H3 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, k < n ∧ ∃ L : ℕ → ℕ,
    (∀ p : ℕ, p.Prime → p ≤ k + 1 →
      p ^ L p ∣ n + 1 ∧ ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ L p) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → ∀ i ≤ k,
      padicValNat p (n - i) ≤
        ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)))

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R3_H2_R2.H2 := by
  intro h1 h2 h3 k
  obtain ⟨n, hkn, L, hsmall, hlarge⟩ := h3 k
  refine ⟨n, hkn, ?_, ?_⟩
  · intro p hp hpk
    obtain ⟨hdvd, hval⟩ := hsmall p hp hpk
    exact hval.trans (h1 p n (L p) hp (by omega) hdvd)
  · intro p hp hkp i hik
    exact (hlarge p hp hkp i hik).trans (h2 p n hp)

end OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1
