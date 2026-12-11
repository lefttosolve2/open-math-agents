import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2_H1_R3
import Mathlib

/-!
# Step `Erdos1052…H1.R3.H1.R1`: eliminate the disjunctive hypothesis

`H1` of that reduction bounds the 2-adic valuation of `1 + p^e`:

    ∀ p e, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) → ((1 + p^e).factorization 2) = 1

The hypothesis `Even e ∨ p % 4 = 1` is a **top-level disjunction in the premise**, which is the one situation where
splitting a disjunction is sound: `main` does not have to choose, because it is *given* which side holds and may case on
it. (Contrast the round-509 rule, which forbids splitting a disjunction in the *conclusion*.)

The two branches correspond to the two classical reasons why `1 + p^e` is exactly once divisible by `2`:

* `H1` — `e` even. Then `p^e` is a perfect square, so `p^e ≡ 1`, giving `1 + p^e ≡ 2 (mod 4)` for odd `p` — the
  valuation is `1` by the parity of a square plus one.
* `H2` — `p ≡ 1 (mod 4)`. Then every power of `p` is `≡ 1 (mod 4)`, so `1 + p^e ≡ 2 (mod 4)` regardless of `e`'s
  parity — a different mechanism reaching the same conclusion.

The branches are not redundant: `e` even with `p ≡ 3 (mod 4)` is only covered by the first, and `e` odd with
`p ≡ 1 (mod 4)` only by the second. `main` eliminates the given disjunction with `rcases`, consuming each hypothesis in
its own branch.

**Rules checked before writing:** parent declares `namespace OMA.R_Erdos1052_…_H1_R3` (round 619); its `open Finset` is
repeated below (round 621); the disjunction is in the **premise**, not the conclusion, so the split is sound (round 509);
both branches are nonempty, being genuine arithmetic alternatives.

This family was chosen using round 643's corrected runway measure — Erdos1052 has **66** splittable files across its tree,
the largest of any family, and it is cache-warm from earlier rounds.
-/

-- Reduction Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H3.R2.H1.R3.H1.R1 of step
-- Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H3.R2.H1.R3.H1
-- Credit: @thread3d

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2_H1_R3_H1_R1

open Finset

/-- The branch where `e` is even. -/
def H1 : Prop :=
  ∀ p e : ℕ, p.Prime → p ≠ 2 → Even e → (1 + p ^ e).factorization 2 = 1

/-- The branch where `p ≡ 1 (mod 4)`. -/
def H2 : Prop :=
  ∀ p e : ℕ, p.Prime → p ≠ 2 → p % 4 = 1 → (1 + p ^ e).factorization 2 = 1

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2_H1_R3.H1 := by
  intro h1 h2 p e hp hp2 hd
  rcases hd with he | hp4
  · exact h1 p e hp hp2 he
  · exact h2 p e hp hp2 hp4

end OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2_H1_R3_H1_R1
