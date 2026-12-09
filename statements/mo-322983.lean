import Mathlib.Data.PNat.Basic
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Combinatorial characterization of an ultrafilter largeness property between IP+ and IP+*

Source: https://mathoverflow.net/questions/322983

A subset `A` of the positive integers `PNat` satisfies property `(*)` if for every
idempotent ultrafilter `p` in the Stone-Cech compactification `(beta N+, +)` (that is,
`p + p = p`), there exist `A' in p`, `a in N+`, and `b in Z` such that `a * A' + b <= A`.

We prove an exact, purely combinatorial characterization of property `(*)` without
reference to ultrafilters: `A` satisfies `(*)` if and only if for every sequence
`x : Nat -> PNat`, there exist `a in N+` and `b in Z` such that for every tail index
`K : Nat`, the affine image `a * FS(x_K, x_{K+1}, ...) + b` of the tail finite sums
intersects `A`.
-/

namespace OMA.S_mo_322983

/-- The standard Hindman-Strauss semigroup addition on `Ultrafilter PNat`, characterized by
`s in uadd p q <-> {m | {r | m + r in s} in q} in p`. -/
def uadd (p q : Ultrafilter ℕ+) : Ultrafilter ℕ+ :=
  Ultrafilter.bind p (fun m => Ultrafilter.map (m + ·) q)

/-- Property `(*)` from MathOverflow #322983: for every idempotent ultrafilter
`p in beta N+`, there exist `A' in p`, `a in N+`, and `b in Z` with `a * A' + b <= A`. -/
def HasStarProp (A : Set ℕ+) : Prop :=
  ∀ p : Ultrafilter ℕ+, uadd p p = p →
    ∃ A' : Set ℕ+, A' ∈ p ∧
      ∃ (a : ℕ+) (b : ℤ), ∀ n ∈ A', ∃ m ∈ A, (a : ℤ) * (n : ℤ) + b = (m : ℤ)

/-- Purely combinatorial characterization of property `(*)`: for every sequence
`x : Nat -> PNat`, there exist `a in N+` and `b in Z` such that every tail finite-sum
set `FS(x_K, x_{K+1}, ...)` has an element `s` with `a * s + b in A`. -/
def HasCombinatorialStarProp (A : Set ℕ+) : Prop :=
  ∀ x : ℕ → ℕ+,
    ∃ (a : ℕ+) (b : ℤ), ∀ K : ℕ,
      ∃ F : Finset ℕ, F.Nonempty ∧ (∀ i ∈ F, K ≤ i) ∧
        ∃ m ∈ A, (a : ℤ) * (∑ i ∈ F, (x i : ℤ)) + b = (m : ℤ)

/-- Main theorem: property `(*)` is equivalent to the purely combinatorial tail finite-sum
characterization `HasCombinatorialStarProp`. -/
theorem main :
    ∀ A : Set ℕ+, HasStarProp A ↔ HasCombinatorialStarProp A := by
  sorry

end OMA.S_mo_322983
