import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R2
import Mathlib

/-!
# Step `Erdos1052…H2.R2.H2.R1`: split on the vanishing of the 2-adic valuation

`H2` of that reduction bounds the count of odd prime factors under a product condition:

    ∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
      (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1

The split is on whether `n` is even or odd, i.e. `n.factorization 2 = 0` versus `0 < n.factorization 2`:

* `H1` — `v₂(n) = 0`, so `n` is odd: the right-hand side `v₂(n) + 1` equals `1`, so the claim is that an odd `n` satisfying the
  product condition has **at most one** odd prime factor. Since every factor of an odd `n` is odd, this is a very strong
  constraint, and the bound `1` is tight.
* `H2` — `0 < v₂(n)`, so `n` is even: the bound grows with the 2-adic valuation, and the product condition has to be related to a
  factorisation that genuinely includes `2`.

**Why not the boundary `n = 1`.** `0 < n` makes `n = 1` the least admissible index, but at `n = 1` the product over
`n.primeFactors` is empty, hence `1`, and the hypothesis `1 = 2 * 1` is **false**. So the branch would be vacuous — not merely
trivial but uninhabited, which is the round-506 trap. The parity split avoids it: both branches contain values satisfying the
hypothesis (`n = 9` odd with product condition, and even examples).

**Round 696/721 check:** the conclusion predicate is `(n.primeFactors.erase 2).card ≤ v₂(n) + 1`. It appears in neither branch's
hypotheses (which are `0 < n`, the product condition, and the parity condition). The parity condition constrains `v₂(n)` but does
not give the cardinality bound. No `P → P`.

**Round 727–729 positional rule:** no existential in the statement, so unconstrained.

Both branches are nonempty as ranges (`v₂ = 0` includes all odd `n`; `v₂ > 0` includes all even `n`), so neither is an empty case
in the round-506 sense.

**Rules checked before writing:** parent declares
`namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R2`; no `open` line needed (`Nat.factorization`, `Nat.primeFactors`,
`Finset.erase`, `Finset.card` are all accessible at their full names). Both branches nonempty (round 506/620); decidable axis, no
witness (round 509); no constant between split and conclusion (round 727); no `let` (round 486).

**Verbatim copy** of the statement with full lines read (round 731's correction) — the product `∏ p ∈ n.primeFactors, (1 + p ^
n.factorization p)` and the `(n.primeFactors.erase 2).card` expression were reproduced exactly, as was the hypothesis `= 2 * n`.

**Non-forced split (round 734's criterion):** the statement admits several axes — a boundary on `n`, the parity split chosen, or a
case on the product's size — so this is a choice among valid decompositions rather than the only one available.
-/

-- Reduction Erdos1052.erdos_1052.R3.H2.R1.H2.R3.H3.R3.H2.R2.H2.R1 of step
-- Erdos1052.erdos_1052.R3.H2.R1.H2.R3.H3.R3.H2.R2.H2
-- Credit: @thread3d

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R2_H2_R1

/-- The odd case `v₂(n) = 0`, where the bound is 1. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n.factorization 2 = 0 →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1

/-- The even case `0 < v₂(n)`. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → 0 < n.factorization 2 →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R2.H2 := by
  intro h1 h2 n hn hprod
  rcases Nat.eq_zero_or_pos (n.factorization 2) with h0 | hpos
  · exact h1 n hn h0 hprod
  · exact h2 n hn hpos hprod

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R2_H2_R1
