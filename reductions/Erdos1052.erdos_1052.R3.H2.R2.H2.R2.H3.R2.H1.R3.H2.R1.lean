import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2_H1_R3
import Mathlib

/-!
# Step `Erdos1052…H1.R3.H2.R1`: split on whether `3` divides the product

`H2` of that reduction bounds a filtered cardinality by the 3-adic valuation of a product:

    ∀ (P : Finset ℕ) (e : ℕ → ℕ),
      (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card  ≤  (∏ p ∈ P, (1 + p ^ (e p))).factorization 3

The split is on whether **`3` divides the product** `∏ p ∈ P, (1 + p^(e p))`:

* `H1` — `3 ∣ ∏ …`: the 3-adic valuation is at least `1` and may be as large as the number of contributing factors.
  Here the inequality has to be established by relating each filtered `p` (those with `p ≡ 2 (mod 3)` and `e p` odd) to
  a factor of `3` in `1 + p^(e p)` — the substantive counting argument.
* `H2` — `¬ 3 ∣ ∏ …`: then `(∏ …).factorization 3 = 0`, so the right-hand side vanishes and the inequality forces
  `(P.filter …).card = 0`. This is a **different** argument: it must show that *no* `p ∈ P` can simultaneously satisfy
  `p ≡ 2 (mod 3)` and `Odd (e p)`, because such a `p` would contribute a factor of `3`.

The dichotomy is informative on **both** sides, unlike a split on `P = ∅` (where one branch would reduce to `0 ≤ 0` and
carry no content — the round-638 guard). Both branches are reachable: `P = {2}` with `e ≡ 1` gives divisibility, while
`P = ∅` (or a `P` of primes `≡ 1 (mod 3)`) does not.

**Rules checked before writing:** parent declares `namespace OMA.R_Erdos1052_…_H1_R3` (round 619); it has **no `open`
line** of its own at this node — the `open Finset` lives in the sibling file, and no unqualified `Finset` name appears in
the statement, so nothing needs repeating (round 621 — verified, not assumed); both branches reachable (round 506/620);
the axis is decidable and touches no witness (round 509).

Node chosen from the Erdos1052 tree, which round 645's corrected measure showed holds **66** splittable files — the
largest runway of any family.
-/

-- Reduction Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H3.R2.H1.R3.H2.R1 of step
-- Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H3.R2.H1.R3.H2
-- Credit: @thread3d

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2_H1_R3_H2_R1

/-- The case where `3` divides the product. -/
def H1 : Prop :=
  ∀ (P : Finset ℕ) (e : ℕ → ℕ), 3 ∣ (∏ p ∈ P, (1 + p ^ (e p))) →
    (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤
      (∏ p ∈ P, (1 + p ^ (e p))).factorization 3

/-- The case where `3` does not divide the product, so the right-hand side vanishes. -/
def H2 : Prop :=
  ∀ (P : Finset ℕ) (e : ℕ → ℕ), ¬ 3 ∣ (∏ p ∈ P, (1 + p ^ (e p))) →
    (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤
      (∏ p ∈ P, (1 + p ^ (e p))).factorization 3

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2_H1_R3.H2 := by
  intro h1 h2 P e
  by_cases h : 3 ∣ (∏ p ∈ P, (1 + p ^ (e p)))
  · exact h1 P e h
  · exact h2 P e h

end OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2_H1_R3_H2_R1
