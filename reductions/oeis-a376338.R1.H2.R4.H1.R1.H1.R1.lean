import OMAReductions.R_oeis_a376338_R1_H2_R4_H1_R1
import Mathlib

/-!
# Step `oeis-a376338…H2.R4.H1.R1.H1.R1`: split the conjunction into its two universal halves

`H1` of that reduction is a **depth-0 conjunction** of two universally quantified claims:

    (∀ a : ℕ, 3 ≤ a → Odd a → ¬ IsTerm (3 ^ a)) ∧
      (∀ p a : ℕ, p.Prime → p % 8 = 3 → 3 ≤ a → Even a → ¬ IsTerm (p ^ a))

* `H1` — no odd power of `3` beyond `3^3` is a term.
* `H2` — no even power of a prime `≡ 3 (mod 8)` beyond `p^3` is a term.

Both are complete closed propositions joined by `∧` at depth 0, so the split is the round-884/925 kind: a bare pair constructor in `main`.

**The two conjuncts are genuinely different proof obligations:**

| conjunct | base | exponent parity | modulus condition |
|---|---|---|---|
| `H1` | fixed base `3` | **Odd** | none |
| `H2` | variable prime `p` | **Even** | `p % 8 = 3` |

So the branches differ in the base (constant versus variable), the exponent's parity (odd versus even), and an extra modular hypothesis — asymmetric on three axes. That is the top rung of the round-819 quality ladder, and unlike round 925 both halves are closed but non-trivial.

**Neither conjunct is closed in the "no variables" sense** — both quantify `a`, so both branches are open obligations, not single facts. That distinguishes this from round 884's first conjunct (`¬ Expressible 772277`), which was a single fact.

**`¬ IsTerm (3 ^ a)` and `¬ IsTerm (p ^ a)`** put a negation around a named predicate, so each conjunct's head is `¬` applied to `IsTerm` — no further structural split inside either branch (round 889).

**`p % 8 = 3`** is a modular condition, reproduced exactly: `p % 8 = 3` and not `p ≡ 3 (mod 8)` notation, and the numeral is `8`, not `4`.

**The parent declares `open OMA.S_oeis_a376338`**; repeated below (round 621).

**Occupancy verified per path**; absent.

**Rules checked before writing:** parent's statement is wrapped in outer parentheses. Parent declares `namespace OMA.R_oeis_a376338_R1_H2_R4_H1_R1`; namespace convention verified by the check
(round 856). No `let`, no `∀ᶠ`, no `∃` in the conclusion; verbatim copy of both conjuncts.
-/

-- Reduction oeis-a376338.R1.H2.R4.H1.R1.H1.R1 of step oeis-a376338.R1.H2.R4.H1.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a376338_R1_H2_R4_H1_R1_H1_R1

open OMA.S_oeis_a376338

/-- No odd power of `3` past `3^3` is a term. -/
def H1 : Prop := ∀ a : ℕ, 3 ≤ a → Odd a → ¬ IsTerm (3 ^ a)

/-- No even power of a prime `≡ 3 (mod 8)` past `p^3` is a term. -/
def H2 : Prop := ∀ p a : ℕ, p.Prime → p % 8 = 3 → 3 ≤ a → Even a → ¬ IsTerm (p ^ a)

theorem main : H1 → H2 → OMA.R_oeis_a376338_R1_H2_R4_H1_R1.H1 := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a376338_R1_H2_R4_H1_R1_H1_R1
