import Mathlib

/-!
# Zeta functions for infinite abelian extensions

Source: https://mathoverflow.net/questions/135350

For each positive integer `N`, let `ζ_N` be the analytic continuation of the Dedekind zeta
function of the `N`-th cyclotomic extension `ℚ(ζ_N)` of `ℚ`, and let
`Z_N := {s ∈ ℂ | 0 < Re s < 1 ∧ ζ_N(s) = 0}` be its set of non-trivial zeros.

MO 135350 asks whether `Z := ⋃_{N ≥ 1} Z_N` is a discrete subset of `ℂ` (i.e., closed and
discrete in `ℂ`, having no accumulation point in `ℂ`, so that one could construct a nonzero
meromorphic function on `ℂ` having `Z` as its zero set).

Formalization notes:
* `IsDedekindZetaContinuation N ζ` characterizes the unique analytic continuation of
  Mathlib's `NumberField.dedekindZeta (CyclotomicField N ℚ)` to `ℂ \ {1}`.
* `cyclotomicZetaZeros N` is the set of non-trivial zeros `Z_N` in the open critical strip
  `0 < Re s < 1`, and `cyclotomicAllZeros` is `Z = ⋃_{N : ℕ+} Z_N`.
* In complex analysis (matching the source's "a discrete subset of `ℂ`, so that we could
  construct a meromorphic function having `Z` as its zero set"), a discrete subset of `ℂ`
  means a closed discrete subset `IsClosed Z ∧ DiscreteTopology Z` (equivalently, no
  accumulation point in `ℂ`, or finite intersection with every compact subset of `ℂ`).
-/

namespace OMA.S_mo_135350

/-- `ζ` is the analytic continuation of the Dedekind zeta function of the `N`-th cyclotomic
field `CyclotomicField N ℚ` to `ℂ \ {1}`. By the identity theorem on the connected open set
`ℂ \ {1}`, such a continuation is unique when it exists. -/
def IsDedekindZetaContinuation (N : ℕ) [NeZero N] (ζ : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ ζ {s : ℂ | s ≠ 1} ∧
    ∀ s : ℂ, 1 < s.re → ζ s = NumberField.dedekindZeta (CyclotomicField N ℚ) s

/-- The set `Z_N` of non-trivial zeros of the Dedekind zeta function of `CyclotomicField N ℚ`
in the open critical strip `0 < Re s < 1`. -/
def cyclotomicZetaZeros (N : ℕ) [NeZero N] : Set ℂ :=
  {s : ℂ | 0 < s.re ∧ s.re < 1 ∧ ∃ ζ : ℂ → ℂ, IsDedekindZetaContinuation N ζ ∧ ζ s = 0}

/-- The union `Z = ⋃_{N ≥ 1} Z_N` of all non-trivial zeros of Dedekind zeta functions of
cyclotomic extensions of `ℚ`. -/
def cyclotomicAllZeros : Set ℂ :=
  ⋃ N : ℕ+, cyclotomicZetaZeros (N : ℕ)

/-- MathOverflow 135350: is `Z = ⋃_{N ≥ 1} Z_N` a closed discrete subset of `ℂ` (having no
accumulation point in `ℂ`, so that a nonzero meromorphic function on `ℂ` can have zero set `Z`)? -/
theorem main :
    IsClosed cyclotomicAllZeros ∧ DiscreteTopology cyclotomicAllZeros := by
  sorry

end OMA.S_mo_135350
