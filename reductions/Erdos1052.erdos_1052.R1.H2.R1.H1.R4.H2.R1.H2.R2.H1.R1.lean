import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R1_H2_R2
import Mathlib

/-!
# Step `Erdos1052…H2.R2.H1.R1`: split evenness from divisibility

`H1` of that reduction is a **two-way conclusion-conjunction** about unitary perfect numbers `n`:

    ∀ n, IsUnitaryPerfect n →
      0 < n.factorization 2   ∧   (2 ^ (n.factorization 2) + 1) ∣ (n / 2 ^ (n.factorization 2))

The conjunction is at the top level of the conclusion, so it splits into the two facts, which are of quite different
kinds:

* `H1` — `0 < n.factorization 2`: `n` is **even**, i.e. its 2-adic valuation is positive. This is a statement about the
  prime factorisation of `n` and nothing else.
* `H2` — `(2 ^ (n.factorization 2) + 1) ∣ (n / 2 ^ (n.factorization 2))`: a **divisibility** claim, saying the odd part
  of `n` (after removing the full power of 2) is divisible by the Fermat-like number `2^k + 1` where `k = v₂(n)`. This
  is the arithmetic heart of the reduction.

Neither implies the other: positivity of `v₂(n)` says nothing about divisibility of the odd part, and the divisibility
statement is not even well-formed as a claim about "the odd part" unless `n` is even — so the first conjunct is what makes
the second meaningful, but it is strictly weaker than it.

Both conjuncts are used by `main`, which is the pair constructor, so no branch is decorative.

**Rules checked before writing:** parent declares `namespace OMA.R_Erdos1052_…_H2_R2` (round 619); it has no `open` line
in scope for this statement's names (round 621 — verified); the conjunction is in the **conclusion**, not a premise, so
the split is not circular (round 487).

Node selected from the Erdos1052 tree by requiring a `∀`-only statement with no existential constant — the round-582/594
monotonicity rule warns that splitting a `∃ A, ∀ … ≤ A` shape would force `main` to combine two different constants.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R4.H2.R1.H2.R2.H1.R1 of step
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R4.H2.R1.H2.R2.H1
-- Credit: @thread3d

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R1_H2_R2_H1_R1

/-- The evenness of `n`: its 2-adic valuation is positive. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < n.factorization 2

/-- The divisibility of the odd part by `2^(v₂ n) + 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (2 ^ (n.factorization 2) + 1) ∣ (n / 2 ^ (n.factorization 2))

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R1_H2_R2.H1 := by
  intro h1 h2 n hup
  exact ⟨h1 n hup, h2 n hup⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R1_H2_R2_H1_R1
