import Mathlib

/-!
# Measurability of the eigenvalues of a positive compact operator

Source: https://mathoverflow.net/questions/436240
Credit: @crapimge

Let `H` be a separable real Hilbert space and let `A` be the set of positive compact linear operators
on `H`. By the spectral theorem, each `a ∈ A` has eigenvalues `λ_{1,a} ≥ λ_{2,a} ≥ ⋯ ≥ 0` counted
with multiplicity, with an orthonormal basis of eigenvectors. The question asks whether the maps
`a ↦ λ_{k,a}` are Borel measurable, the σ-field on `A` being any reasonable one. The statement below
answers the first question affirmatively: with `A` topologised by the operator norm (and its Borel
σ-field), each `a ↦ λ_{k+1,a}` is measurable.

The source also asks a second question, whether the eigenvectors `Φ_a` can be chosen so that the maps
`a ↦ φ_{k,a}` are measurable. That question is not part of this statement: it quantifies over the
choice of an orthonormal basis, and stating it faithfully would require adding an infinite-dimensional
or countably-indexed structure on `H` that the source does not impose (for a finite-dimensional `H`
an orthonormal basis cannot be indexed by `ℕ`).

Conventions:
* `H` ranges over complete real inner product spaces with a countable dense subset
  (`TopologicalSpace.SeparableSpace H`), as in the source.
* A positive compact operator is a compact (`IsCompactOperator`) self-adjoint continuous linear map
  that is positive semidefinite: `∀ x, 0 ≤ ⟪a x, x⟫`; self-adjointness is written as
  `∀ x y, ⟪a x, y⟫ = ⟪x, a y⟫`, and positivity is `⟪a x, x⟫ ≥ 0` for all `x`.
* `PosCompactOp H` is the subtype `A` of such operators with the topology (hence the Borel σ-field)
  inherited from the operator norm on `H →L[ℝ] H`; the source allows any reasonable σ-field on `A`.
* `eigenvalue a k` is the `(k+1)`-st eigenvalue of `a` counted with multiplicity, defined by the
  Courant–Fischer min-max principle: the supremum over `(k+1)`-dimensional subspaces `E` of `H` of
  the infimum of the Rayleigh quotient `⟪a v, v⟫` over unit vectors `v ∈ E`. The index `k` counts
  from `0`, so `eigenvalue a 0 = lt_{1,a}`. For `k` past the rank the infimum is `0`: a
  `(k+1)`-dimensional subspace inside the kernel of `a` has Rayleigh quotient `0` on unit vectors,
  and the infimum cannot be negative, so the supremum is taken over a nonempty set and matches
  `lt_{k,a} = 0` past the rank (in infinite dimension such subspaces always exist).
* Small cases were checked numerically (Python): in dimensions 1, 2, 3 the min-max value reproduces the
  eigenvalues with multiplicity in decreasing order and equals 0 past the dimension (exact for the
  `1`- and `n`-dimensional cases, sampled for intermediate ones). In dimension 1 the operator is
  `x ↦ c x` with `c ≥ 0`, so `a ↦ λ_{1,a} = c` is continuous, hence measurable, and `λ_{k,a} = 0` for
  `k ≥ 2`; no counterexample to the statement occurs in these cases.
-/

namespace OMA.S_mo_436240

open scoped InnerProductSpace

/-- `a` is a positive compact operator: compact, self-adjoint, and positive semidefinite. -/
def IsPositiveCompactOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a : H →L[ℝ] H) : Prop :=
  IsCompactOperator a ∧ (∀ x : H, 0 ≤ ⟪a x, x⟫_ℝ) ∧
    (∀ x y : H, ⟪a x, y⟫_ℝ = ⟪x, a y⟫_ℝ)

/-- The set `A` of positive compact operators, with the topology and Borel σ-field inherited from the
operator norm on `H →L[ℝ] H`. -/
abbrev PosCompactOp (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] : Type _ :=
  {a : H →L[ℝ] H // IsPositiveCompactOp a}

/-- The `(k+1)`-st eigenvalue (counted with multiplicity, in decreasing order) of a positive compact
operator, by the Courant–Fischer min-max principle: the supremum over `(k+1)`-dimensional subspaces
of the infimum of the Rayleigh quotient over unit vectors of the subspace. -/
noncomputable def eigenvalue {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a : H →L[ℝ] H) (k : ℕ) : ℝ :=
  sSup {c : ℝ | ∃ E : Submodule ℝ H, Module.finrank ℝ E = k + 1 ∧
    ∀ v : E, ‖(v : H)‖ = 1 → c ≤ ⟪a (v : H), (v : H)⟫_ℝ}

/-- The eigenvalues of a positive compact operator depend Borel measurably on the operator: for each
`k ≥ 0` the map sending `a` to its `(k+1)`-st eigenvalue (counted with multiplicity, in decreasing
order) is measurable for the Borel σ-fields given by the operator norm. -/
theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [TopologicalSpace.SeparableSpace H] (k : ℕ),
      Measurable (fun a : PosCompactOp H => eigenvalue (a : H →L[ℝ] H) k) := by
  sorry

end OMA.S_mo_436240
