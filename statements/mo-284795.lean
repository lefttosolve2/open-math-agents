import Mathlib

/-!
# Is a holomorphic function on a subvariety of $\mathbb C^n$ locally a restriction?

Source: https://mathoverflow.net/questions/284795
Credit: @thomasfredrickson

Question (Mikhail): let `X ⊆ ℂ^n` be a subvariety (locally given by holomorphic equations) and
`f : X → ℂ` a function which is (1) continuous and (2) holomorphic on the smooth part of `X`.
Is it true that for every `x ∈ X` there are an open `U ⊆ ℂ^n` containing `x` and a holomorphic
`F : U → ℂ` with `f = F` on `U ∩ X`?

Known context: in a comment, Mohan Ramachandran suggested the cusp `y^2 = x^3` in `ℂ^2` with
the function `y/x`.

Formalization notes:
* `ℂ^n` is `Fin n → ℂ`. "Holomorphic on an open set" is `AnalyticOnNhd ℂ` (for functions of
  several complex variables, holomorphic = complex analytic).
* `IsAnalyticSubset X`: every point of `ℂ^n` has an open neighbourhood `V` and finitely many
  holomorphic functions on `V` whose common zero set in `V` is `X ∩ V` (a closed analytic subset,
  i.e. a subvariety of `ℂ^n` locally given by holomorphic equations).
* The smooth part of `X` is the set of points near which `X` is a complex submanifold. By the
  holomorphic implicit function theorem this means: `p ∈ X` has an open neighbourhood `V` and a
  holomorphic map `g : V → ℂ^k` with `X ∩ V = {g = 0}` and `dg(p)` surjective
  (`IsRegularPoint`).
* A function on a complex submanifold is holomorphic iff near each of its points it is the
  restriction of a holomorphic function on an open subset of `ℂ^n`; this is how condition (2)
  is encoded (`HolomorphicOnRegularPart`).
* `f` is given as a function on all of `ℂ^n`; only its values on `X` enter the hypotheses and
  the conclusion, so this is the same as a function `X → ℂ`.
* `main` is the post's main question. Its follow-up (the same question for locally irreducible
  `X`) is not part of this statement.
-/

namespace OMA.S_mo_284795

/-- `X ⊆ ℂ^n` is an analytic subset: locally (around every point of `ℂ^n`) the common zero set
of finitely many holomorphic functions. -/
def IsAnalyticSubset {n : ℕ} (X : Set (Fin n → ℂ)) : Prop :=
  ∀ p : Fin n → ℂ, ∃ V : Set (Fin n → ℂ), IsOpen V ∧ p ∈ V ∧
    ∃ (k : ℕ) (g : Fin k → (Fin n → ℂ) → ℂ), (∀ i, AnalyticOnNhd ℂ (g i) V) ∧
      X ∩ V = {z | z ∈ V ∧ ∀ i, g i z = 0}

/-- `p` is a smooth (regular) point of `X`: near `p`, `X` is the zero set of a holomorphic
submersion, i.e. `X` is a complex submanifold near `p`. -/
def IsRegularPoint {n : ℕ} (X : Set (Fin n → ℂ)) (p : Fin n → ℂ) : Prop :=
  p ∈ X ∧ ∃ V : Set (Fin n → ℂ), IsOpen V ∧ p ∈ V ∧
    ∃ (k : ℕ) (g : (Fin n → ℂ) → (Fin k → ℂ)), AnalyticOnNhd ℂ g V ∧
      X ∩ V = {z | z ∈ V ∧ g z = 0} ∧ Function.Surjective (fderiv ℂ g p)

/-- `f` is holomorphic on the smooth part of `X`: near each smooth point it is the restriction
to `X` of a holomorphic function on an open subset of `ℂ^n`. -/
def HolomorphicOnRegularPart {n : ℕ} (X : Set (Fin n → ℂ)) (f : (Fin n → ℂ) → ℂ) : Prop :=
  ∀ p, IsRegularPoint X p → ∃ V : Set (Fin n → ℂ), IsOpen V ∧ p ∈ V ∧
    ∃ G : (Fin n → ℂ) → ℂ, AnalyticOnNhd ℂ G V ∧ ∀ z ∈ X ∩ V, f z = G z

theorem main : ∀ (n : ℕ) (X : Set (Fin n → ℂ)) (f : (Fin n → ℂ) → ℂ),
    IsAnalyticSubset X → ContinuousOn f X → HolomorphicOnRegularPart X f →
    ∀ x ∈ X, ∃ U : Set (Fin n → ℂ), IsOpen U ∧ x ∈ U ∧
      ∃ F : (Fin n → ℂ) → ℂ, AnalyticOnNhd ℂ F U ∧ ∀ z ∈ U ∩ X, f z = F z := by
  sorry

end OMA.S_mo_284795
