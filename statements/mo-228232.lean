import Mathlib.Data.Real.Basic
import Mathlib.Data.EReal.Basic
import Mathlib.Data.Set.Card
import Mathlib.Order.LiminfLimsup
import Mathlib.Order.Interval.Finset.Nat

/-!
# A limsup representation for the upper Buck density

Source: https://mathoverflow.net/questions/228232
Credit: @gawydion

The upper Buck density of a subset `X ⊆ ℕ⁺` is the infimum of the upper asymptotic densities
`d*(A)` over all finite unions `A` of arithmetic progressions in `ℕ⁺` containing `X`.
The question asks whether there exists a sequence of functions `fₙ` on subsets of `{1, ..., n}`
such that `b*(X) = limsup_{n → ∞} fₙ(X ∩ {1, ..., n})` for every `X ⊆ ℕ⁺`.
-/

namespace OMA.S_mo_228232

open scoped Classical

/-- The classical upper asymptotic density of `X ⊆ ℕ` as an extended real number. -/
noncomputable def upperDensity (X : Set ℕ) : EReal :=
  Filter.limsup (fun n : ℕ => (((X ∩ Set.Icc 1 n).ncard : ℝ) / (n : ℝ) : EReal)) Filter.atTop

/-- A subset of `ℕ⁺` is a finite union of infinite arithmetic progressions in `ℕ⁺`. -/
def IsFiniteUnionAP (A : Set ℕ) : Prop :=
  ∃ (m : ℕ) (a d : Fin m → ℕ),
    (∀ i : Fin m, 1 ≤ a i ∧ 1 ≤ d i) ∧
    A = ⋃ i : Fin m, {k : ℕ | ∃ t : ℕ, k = a i + t * d i}

/-- The upper Buck density of `X ⊆ ℕ⁺`. -/
noncomputable def upperBuckDensity (X : Set ℕ) : EReal :=
  sInf {r : EReal | ∃ A : Set ℕ, IsFiniteUnionAP A ∧ X ⊆ A ∧ r = upperDensity A}

theorem main :
    ∃ f : (n : ℕ) → Finset ℕ → ℝ,
      ∀ X : Set ℕ, X ⊆ {k : ℕ | 1 ≤ k} →
        upperBuckDensity X =
          Filter.limsup (fun n : ℕ => (f n ((Finset.Icc 1 n).filter (· ∈ X)) : EReal)) Filter.atTop := by
  sorry

end OMA.S_mo_228232
