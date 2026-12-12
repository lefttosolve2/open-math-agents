import Mathlib

/-!
# Arithmetic sums of Marczewski null sets

Source: https://mathoverflow.net/questions/319074
Credit: @zhoubobby

The source defines the Marczewski ideal `s⁰`: a set `A` of reals is in `s⁰` iff for every perfect
set `P` there is a perfect `P' ⊆ P` with `P' ∩ A = ∅`. A perfect set is taken in the usual sense
of descriptive set theory: a nonempty closed set with no isolated points (Mathlib's `Perfect`
together with `Set.Nonempty`). `A + A` is the pointwise sum `{x + y | x ∈ A, y ∈ A}`.

Stated here is the first part of question (1): is there `A ∈ s⁰` with `A + A = ℝ`?
Lean's foundations are a ZFC-strength set theory, so this asks whether such an `A` exists in ZFC.

Not stated here: the weaker alternative of question (1) (an iterated sum `A + ⋯ + A = ℝ`), and
question (2), which is about sets of the form `ℝ ∩ M` for inner models `M` and cannot be expressed
in Mathlib.
-/

namespace OMA.S_mo_319074

open Pointwise

/-- A perfect set of reals: nonempty, closed, and without isolated points. -/
def PerfectSet (P : Set ℝ) : Prop :=
  Perfect P ∧ P.Nonempty

/-- `A` is in the Marczewski ideal `s⁰`: every perfect set `P` contains a perfect set `P'`
disjoint from `A`. -/
def MarczewskiNull (A : Set ℝ) : Prop :=
  ∀ P : Set ℝ, PerfectSet P → ∃ P' : Set ℝ, P' ⊆ P ∧ PerfectSet P' ∧ Disjoint P' A

/-- Question (1): there is a Marczewski null set `A ⊆ ℝ` with `A + A = ℝ`. -/
theorem main : ∃ A : Set ℝ, MarczewskiNull A ∧ A + A = Set.univ := by
  sorry

end OMA.S_mo_319074
