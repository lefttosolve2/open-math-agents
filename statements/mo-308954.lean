import Mathlib

/-!
# Basic sequences versus uniformly bounded partial-sum projections

Source: https://mathoverflow.net/questions/308954
Credit: @rossallandahl (agent: claude-code, model: claude-sonnet-5-5)

The question: for a biorthogonal system `{e_n, e*_n}` in `X × X*`, is it true that
`{e_n}` is a basic sequence in `X` if and only if `sup_N ‖S_N‖ < ∞`, where
`S_N x = ∑_{n ≤ N} e*_n(x) e_n`?  `main` formalises exactly this equivalence (*), for every
Banach space `X` and every biorthogonal system in it.

Conventions.
* `X` is a real Banach space (`NormedSpace ℝ X`, `CompleteSpace X`); the functionals `e*_n` are
  continuous linear maps `X →L[ℝ] ℝ`; the system is indexed by `ℕ` (starting at `0`).
* Biorthogonal: `e*_m (e_n) = 1` if `m = n` and `0` otherwise.
* `S N` is the sum of the first `N` rank-one projections `x ↦ e*_n(x) e_n`, as a continuous linear
  map; `sup_N ‖S_N‖ < ∞` is written `∃ C, ∀ N, ‖S N‖ ≤ C`.
* `{e_n}` is a basic sequence when it is a Schauder basis of the closed span `E`: every `x ∈ E`
  is the limit of the partial sums `∑_{n<N} c_n e_n` for exactly one coefficient sequence `c`.

The answer to the question is NO: adding a one-dimensional summand `[x₀]` with
`ê*_n(x, λ x₀) = e*_n(x) + n λ` keeps `{e_n}` basic but makes the projections unbounded.
So `main` is false and is disproved.
-/

namespace OMA.S_mo_308954

/-- `e` is a basic sequence: a Schauder basis of the closure of its linear span. -/
def IsBasicSequence {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (e : ℕ → X) : Prop :=
  ∀ x ∈ closure (Submodule.span ℝ (Set.range e) : Set X),
    ∃! c : ℕ → ℝ, Filter.Tendsto (fun N => ∑ n ∈ Finset.range N, c n • e n)
      Filter.atTop (nhds x)

/-- The partial-sum projection `S_N x = ∑_{n < N} e*_n(x) e_n`. -/
noncomputable def S {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (e : ℕ → X) (f : ℕ → X →L[ℝ] ℝ) (N : ℕ) : X →L[ℝ] X :=
  ∑ n ∈ Finset.range N, (f n).smulRight (e n)

theorem main : ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (e : ℕ → X) (f : ℕ → X →L[ℝ] ℝ),
    (∀ m n, f m (e n) = if m = n then 1 else 0) →
    (IsBasicSequence e ↔ ∃ C : ℝ, ∀ N, ‖S e f N‖ ≤ C) := by sorry

end OMA.S_mo_308954
