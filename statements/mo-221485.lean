import Mathlib

/-!
# Weakly null sequences in $X^{**}/X$

Source: https://mathoverflow.net/questions/221485
Credit: @SirMacke

The question, verbatim: Let $X$ be a space and $Q_X : X^{**} \to X^{**}/X$ be the canonical
quotient map. Given a weakly null sequence $(f_n)_n$ in $X^{**}/X$. Is there a weakly Cauchy
sequence $(x^{**}_n)_n$ in $X^{**}$ such that $Q_X(x^{**}_n) = f_n$ for all $n$? If it is false,
how about for a space $X$ containing no copy of $\ell_1$?

Status on the page: no answer, no comment.

Encoding.
* "A space" is a Banach space (the question is about the bidual and the quotient `X**/X` of
  Banach space theory). Scalars are real, the usual convention there.
* `X**` is `StrongDual ℝ (StrongDual ℝ X)` (named `Bidual X`, a type synonym with the same norm); `X` sits in it through the canonical embedding
  `NormedSpace.inclusionInDoubleDual ℝ X`, and `X**/X` is the quotient of `X**` by the range
  of that embedding (a closed subspace, since the embedding is an isometry), with the quotient
  norm. `Q_X` is the quotient map `Submodule.mkQ`.
* `WeaklyNull f`: `φ (f n) → 0` for every continuous linear functional `φ` on the space.
* `WeaklyCauchy x`: `(φ (x n))_n` is a Cauchy sequence of reals for every continuous linear
  functional `φ` on the space (here `φ ∈ X***`).
* `ContainsL1 X`: `X` contains an (isomorphic) copy of `ℓ₁`, i.e. there is a bounded linear
  `T : ℓ₁ → X` and `c > 0` with `c ‖a‖ ≤ ‖T a‖` for all `a` (an isomorphism onto its image,
  which is then closed).
* `LiftProperty X`: every weakly null sequence in `X**/X` has a weakly Cauchy lift to `X**`.

What `main` states: the primary question, with a positive answer: every real Banach space has
`LiftProperty`. The source's follow-up ("if it is false, how about for a space containing no copy
of `ℓ₁`?") is the weaker statement `∀ X, ¬ ContainsL1 X → LiftProperty X`, recorded below as
`followUp`; a proof of `main` gives it, while a refutation of `main` leaves it open.
-/

namespace OMA.S_mo_221485

universe u

open Filter Topology

/-- A sequence in a real seminormed space is weakly null if every continuous linear functional
tends to `0` along it. -/
def WeaklyNull {Y : Type u} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (f : ℕ → Y) : Prop :=
  ∀ φ : Y →L[ℝ] ℝ, Tendsto (fun n => φ (f n)) atTop (𝓝 0)

/-- A sequence in a real seminormed space is weakly Cauchy if its image under every continuous
linear functional is a Cauchy sequence of reals. -/
def WeaklyCauchy {Y : Type u} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (x : ℕ → Y) : Prop :=
  ∀ φ : Y →L[ℝ] ℝ, CauchySeq (fun n => φ (x n))

/-- The bidual `X** = StrongDual ℝ (StrongDual ℝ X)`, as a type synonym carrying the same normed
space structure (the synonym only helps instance search find the quotient `X** ⧸ _`). -/
def Bidual (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] : Type u :=
  StrongDual ℝ (StrongDual ℝ X)

noncomputable instance (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedAddCommGroup (Bidual X) :=
  inferInstanceAs (NormedAddCommGroup (StrongDual ℝ (StrongDual ℝ X)))

noncomputable instance (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedSpace ℝ (Bidual X) :=
  inferInstanceAs (NormedSpace ℝ (StrongDual ℝ (StrongDual ℝ X)))

/-- The canonical embedding `X → X**`, `x ↦ (φ ↦ φ x)` (Mathlib's
`NormedSpace.inclusionInDoubleDual`). -/
noncomputable def canonicalEmbedding (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    X →L[ℝ] Bidual X :=
  NormedSpace.inclusionInDoubleDual ℝ X

/-- The canonical copy of `X` inside its bidual `X**`: the range of the canonical embedding. -/
noncomputable def canonicalCopy (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    Submodule ℝ (Bidual X) :=
  LinearMap.range (canonicalEmbedding X : X →ₗ[ℝ] Bidual X)

/-- `X` contains a copy of `ℓ₁`: an isomorphic embedding of `ℓ₁ = lp (fun _ : ℕ => ℝ) 1`. -/
def ContainsL1 (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∃ T : lp (fun _ : ℕ => ℝ) 1 →L[ℝ] X, ∃ c : ℝ, 0 < c ∧ ∀ a, c * ‖a‖ ≤ ‖T a‖

/-- Every weakly null sequence `(f_n)` in `X**/X` has a weakly Cauchy sequence `(x**_n)` in `X**`
with `Q_X (x**_n) = f_n` for all `n`. -/
def LiftProperty (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ f : ℕ → Bidual X ⧸ canonicalCopy X, WeaklyNull f →
    ∃ x : ℕ → Bidual X, WeaklyCauchy x ∧
      ∀ n, (canonicalCopy X).mkQ (x n) = f n

/-- The source's follow-up question: the lift property for spaces containing no copy of `ℓ₁`. -/
def followUp : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
    ¬ ContainsL1 X → LiftProperty X

theorem main : ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
    LiftProperty X := by
  sorry

end OMA.S_mo_221485
