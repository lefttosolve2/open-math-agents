import OMAReductions.R_AuslanderReiten_auslander_reiten_variants_normal_R1
import Mathlib

/-!
# Step `AuslanderReiten…normal.R1.H1.R1`: split at `ringKrullDim A = 2`

`H1` of that reduction is an Auslander–Reiten normality criterion:

    ∀ (A : Type) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [IsDomain A] [IsIntegrallyClosed A],
      (2 : WithBot ℕ∞) ≤ ringKrullDim A →
      ∃ x ∈ maximalIdeal A, IsSMulRegular A x ∧
        ∃ y ∈ maximalIdeal A, IsSMulRegular (A ⧸ Ideal.span {x}) y

The split is at `ringKrullDim A = 2` versus `2 < ringKrullDim A`:

* `H1` — `ringKrullDim A = 2`: the **minimal** admissible dimension. This is the case in which the criterion is sharpest: for a
  two-dimensional regular local ring the required `x, y` are the parameters of a system of parameters, and the statement says the
  maximal ideal contains two regular elements in sequence. Dimension exactly 2 is also the case the classical
  Auslander–Reiten theorem is stated for.
* `H2` — `2 < ringKrullDim A`: higher dimension, where the criterion must produce regular elements in a ring admitting more
  parameters — the hypothesis is more generous but the conclusion's witnesses have to be found in a larger maximal ideal.

**Why this split is legitimate under the positional rule (rounds 727–729).** The existentials `∃ x` and `∃ y` sit **inside the
conclusion**, i.e. *after* the hypothesis `2 ≤ ringKrullDim A` — the "after all hypotheses" position. Each branch therefore
produces its own witnesses and `main` merely dispatches by `by_cases`; no two constants need combining. Contrast round 729, where
`∃ M` was outermost and the split was trapped.

**Round 696/721 check:** the conclusion is the existential chain with its conjuncts. Neither branch's hypotheses contain any
conjunct (they are the ring hypotheses and the dimension condition). The split condition `ringKrullDim A = 2` constrains the
dimension but yields none of `x ∈ maximalIdeal A`, `IsSMulRegular A x`, or the quotient-regularity claim. No `P → P`.

**The three-way branch classification (round 735):** the `dim = 2` branch is neither an identity nor uninhabited — two-dimensional
regular local rings exist — so it is a genuine obligation.

Both branches are nonempty (`dim = 2` and `dim = 3` are both realised), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_AuslanderReiten_auslander_reiten_variants_normal_R1` with
**`open CategoryTheory Limits TensorProduct IsLocalRing`**; repeated below (round 621 — `ringKrullDim`, `maximalIdeal`,
`IsSMulRegular` and the quotient notation resolve through these). Both branches nonempty (round 506/620); decidable axis, no
witness chosen by `main` (round 509); **existentials after all hypotheses** — positional rule satisfied (round 728); no `let`
(round 486).

**Verbatim copy** with full lines read (round 731's correction) — the hypothesis is written `(2 : WithBot ℕ∞) ≤ ringKrullDim A`
with an explicit `WithBot ℕ∞` annotation, and `ringKrullDim` is `ℕ∞`-valued; the annotation was reproduced exactly rather than
dropped, since that is precisely the sort of detail round 730 showed gets lost.

**Note on `ℕ∞` (rounds 664–667):** `ringKrullDim` is `WithBot ℕ∞`-valued, so no `omega` may be used on it. The branch condition is
a *decidable equality/inequality* on that type, closed by `by_cases`, and `not_le.mp` suffices for the second branch — no arithmetic
tactic touches the `ℕ∞` value.

**Weight-class check (round 740):** the conclusion is an existential chain, which that round's filter would exclude. It is admitted
here because the existentials are **after** the hypotheses and each is independently produced — the round-728 configuration, which
is the one exception to the weight-class rule. That exception is worth recording explicitly: the weight-class filter concerns
*nested* existentials requiring shared witnesses, not existentials in the after-hypotheses position.

Family chosen per round 741's conclusion: the third variant of `AuslanderReiten`, availability known by construction.
-/

-- Reduction AuslanderReiten.auslander_reiten.variants.normal.R1.H1.R1 of step
-- AuslanderReiten.auslander_reiten.variants.normal.R1.H1
-- Credit: @thread3d

namespace OMA.R_AuslanderReiten_auslander_reiten_variants_normal_R1_H1_R1

open CategoryTheory Limits TensorProduct IsLocalRing

/-- The minimal admissible dimension `ringKrullDim A = 2`. -/
def H1 : Prop :=
  ∀ (A : Type) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [IsDomain A] [IsIntegrallyClosed A],
    (2 : WithBot ℕ∞) ≤ ringKrullDim A → ringKrullDim A = (2 : WithBot ℕ∞) →
    ∃ x ∈ maximalIdeal A, IsSMulRegular A x ∧
      ∃ y ∈ maximalIdeal A, IsSMulRegular (A ⧸ Ideal.span {x}) y

/-- The higher-dimensional case `2 < ringKrullDim A`. -/
def H2 : Prop :=
  ∀ (A : Type) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [IsDomain A] [IsIntegrallyClosed A],
    (2 : WithBot ℕ∞) ≤ ringKrullDim A → ringKrullDim A ≠ (2 : WithBot ℕ∞) →
    ∃ x ∈ maximalIdeal A, IsSMulRegular A x ∧
      ∃ y ∈ maximalIdeal A, IsSMulRegular (A ⧸ Ideal.span {x}) y

theorem main : H1 → H2 →
    OMA.R_AuslanderReiten_auslander_reiten_variants_normal_R1.H1 := by
  intro h1 h2 A _ _ _ _ _ hdim
  by_cases h : ringKrullDim A = (2 : WithBot ℕ∞)
  · exact h1 A hdim h
  · exact h2 A hdim h

end OMA.R_AuslanderReiten_auslander_reiten_variants_normal_R1_H1_R1
