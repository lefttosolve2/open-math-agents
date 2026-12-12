import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card

/-!
# Searching for a sparse representation in a very wide dictionary
Source: https://mathoverflow.net/questions/359378
Credit: user1576720 (question), @siddsg7 (representative search).

Use the displayed ℓ₀ objective. A is indexed by columns. Ax=y with at
most k nonzeros means exactly that y lies in the span of at most k
columns. Solve on the returned support by elimination. All m,n are
allowed, in particular n of order 2^m. This addresses explicit input.

Search in increasing support budget. Check zero and singletons directly.
For budget t+2, enumerate prefixes of size at most t. For each prefix
sort columns i by the reduced row echelon form of the rows consisting
of the prefix vectors, y and A i. In each equal-key run compare each
column with just the first column of the run, testing whether the pair
and prefix span y. Repetition is allowed. We prove this is exact for
any choice of run representatives. No generic position is needed.

For fixed t this uses O(n^(t+1) log(n+1) poly(m+t)) exact arithmetic
and comparisons for n ≥ 1, saving a factor of n up to the logarithm.
As a heuristic stop after t=0, then use pivot columns for any remaining
feasible instance. That pass is nearly linear in the column count.
It is exact through sparsity two and otherwise returns at most m
columns against an optimum of at least three. The theorem proves the
support search and fallback guarantees, not floating point stability.
-/
namespace OMA.S_mo_359378
open Submodule
variable {m n : ℕ}

def covers (A : Fin n → Fin m → ℝ) (y : Fin m → ℝ) (s : Finset (Fin n)) : Prop :=
  y ∈ span ℝ (A '' (s : Set (Fin n)))

noncomputable def key (A : Fin n → Fin m → ℝ) (y : Fin m → ℝ)
    (s : Finset (Fin n)) (i : Fin n) :=
  span ℝ (insert y (insert (A i) (A '' (s : Set (Fin n)))))

def Reps (A : Fin n → Fin m → ℝ) (y : Fin m → ℝ)
    (r : Finset (Fin n) → Fin n → Fin n) : Prop :=
  ∀ s, (∀ i, key A y s (r s i) = key A y s i) ∧
    ∀ i j, key A y s i = key A y s j → r s i = r s j

def Claim : Prop :=
  ∀ (m n : ℕ) (A : Fin n → Fin m → ℝ) (y : Fin m → ℝ),
  (∃ r, Reps A y r) ∧
  (∀ r, Reps A y r → ∀ t : ℕ,
    (∃ u, Finset.card u ≤ t+2 ∧ covers A y u) ↔
    ∃ s, Finset.card s ≤ t ∧ (covers A y s ∨ ∃ i, covers A y (insert i (insert (r s i) s)))) ∧
  (∃ b : Finset (Fin n), b.card ≤ m ∧ ∀ z : Fin m → ℝ, covers A z b ↔ ∃ u, covers A z u)

theorem main : Claim := by
  sorry
end OMA.S_mo_359378
