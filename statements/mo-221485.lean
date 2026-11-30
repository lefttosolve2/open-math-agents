import Mathlib

/-!
# Weakly null sequences in $X^{**}/X$

Source: https://mathoverflow.net/questions/221485 (tag `banach-spaces`; no answers there)
Listed on the desk as https://lefttosolve.com/p/mo-221485

The question. Let `X` be a Banach space, sitting inside its bidual `X**` through the canonical
evaluation embedding, and let `Q_X : X** → X**/X` be the canonical quotient map. Given a weakly
null sequence `(f_n)` in `X**/X`, is there a weakly Cauchy sequence `(x**_n)` in `X**` with
`Q_X(x**_n) = f_n` for all `n`? The source then asks: if this is false, what about spaces `X`
that contain no copy of `ℓ_1`?

Which part is stated. `main` states the first question in its universal reading: for EVERY
(real) Banach space `X` and EVERY weakly null sequence `f` in `X**/X` there is a sequence `x`
in `X**` with `Q_X (x n) = f n` for every `n` (the whole sequence is lifted, not a subsequence)
such that `x` is weakly Cauchy. A proof answers the question yes; a disproof is a Banach space
`X` and a weakly null sequence in `X**/X` with no weakly Cauchy lift. The follow-up about spaces
containing no copy of `ℓ_1` is asked only in case the answer is no; it is a separate, weaker
claim and is not stated here.

Conventions.
- "Space" is read as a Banach space: the question is tagged `banach-spaces`, and `X**/X` with
  its quotient map `Q_X` is the Banach-space construction. (One comment asks whether a locally
  convex space was meant; it got no reply.) So `X` is a real normed space with `CompleteSpace X`.
- Scalars are real. The source does not name the field. A complex Banach space is also a real
  Banach space with the same weak topology, and identifying complex functionals with their real
  parts identifies its `X**/X` and its weak notions with those of the underlying real space, so
  the complex case reduces to the real one.
- `X**` is `StrongDual ℝ (StrongDual ℝ X)`, the canonical embedding is
  `NormedSpace.inclusionInDoubleDual ℝ X` (`x ↦ (x* ↦ x* x)`), `X**/X` is the quotient of `X**`
  by its range, and `Q_X` is the quotient map `Submodule.mkQ`. The quotient carries Mathlib's
  quotient topology (`QuotientModule.Quotient.topologicalSpace`), which for a subspace of a
  normed space is the topology of the quotient norm; the range is closed (the embedding is an
  isometry and `X` is complete), so `X**/X` is the Banach space of the source.
- Weakly null: `φ (f n) → 0` for every continuous linear functional `φ` on `X**/X`.
  Weakly Cauchy: `(ψ (x n))` is a Cauchy (equivalently convergent) sequence of reals for every
  continuous linear functional `ψ` on `X**`, i.e. every `ψ ∈ X***`. These are the usual notions
  for the weak topology, written out with the functionals that define it.
- Sequences are indexed by `ℕ`; `X` ranges over `Type`.
-/

namespace OMA.S_mo_221485

open Filter Topology NormedSpace

noncomputable section

/-- The quotient `X**/X` of the bidual of `X` by the range of the canonical embedding
`X → X**`. -/
abbrev BidualQuotient (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] : Type :=
  StrongDual ℝ (StrongDual ℝ X) ⧸ LinearMap.range (inclusionInDoubleDual ℝ X).toLinearMap

/-- The canonical quotient map `Q_X : X** → X**/X`. -/
abbrev quotientMap (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    StrongDual ℝ (StrongDual ℝ X) →ₗ[ℝ] BidualQuotient X :=
  (LinearMap.range (inclusionInDoubleDual ℝ X).toLinearMap).mkQ

/-- A sequence `f` in a real topological vector space `E` is weakly null: `φ (f n) → 0` for
every continuous linear functional `φ` on `E`. -/
def IsWeaklyNull {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (f : ℕ → E) : Prop :=
  ∀ φ : StrongDual ℝ E, Tendsto (fun n => φ (f n)) atTop (𝓝 0)

/-- A sequence `x` in a real topological vector space `E` is weakly Cauchy: `(φ (x n))` is a
Cauchy sequence of reals for every continuous linear functional `φ` on `E`. -/
def IsWeaklyCauchy {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (x : ℕ → E) : Prop :=
  ∀ φ : StrongDual ℝ E, CauchySeq (fun n => φ (x n))

/-- For every real Banach space `X`, every weakly null sequence `f` in `X**/X` has a lift
`x` in `X**` (`Q_X (x n) = f n` for all `n`) that is weakly Cauchy in `X**`. -/
theorem main :
    ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      (f : ℕ → BidualQuotient X), IsWeaklyNull f →
      ∃ x : ℕ → StrongDual ℝ (StrongDual ℝ X),
        (∀ n, quotientMap X (x n) = f n) ∧ IsWeaklyCauchy x := by
  sorry

end

end OMA.S_mo_221485
