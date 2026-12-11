import Mathlib

/-!
# The fundamental group of the complement of badly embedded open n-ball in ℝⁿ

Source: https://mathoverflow.net/questions/435770 (Sumanta, 3 December 2022)
Credit: @zhoubobby

Let `𝒟ⁿ` be an open subset of `ℝⁿ` that is homeomorphic to `{x ∈ ℝⁿ : |x| < 1}`, and suppose
`ℝⁿ ∖ 𝒟ⁿ` is path-connected. The question asks how bad `π₁(ℝⁿ ∖ 𝒟ⁿ)` can be, and
specifically:

  Is it always a trivial group when `n ≥ 3`?

The statement below is that yes/no question in its affirmative form: for every `n ≥ 3` and
every such `𝒟ⁿ`, the fundamental group of `ℝⁿ ∖ 𝒟ⁿ` is trivial at every base point. (The
source expects pathological examples to exist, which would be a disproof.) The other parts of
the question (how bad the group can be in general, non-abelian examples for `n = 2`) are not
stated here.

Formalization. `ℝⁿ` is `EuclideanSpace ℝ (Fin n)` with the Euclidean norm, the unit ball is
`Metric.ball 0 1`, and the complement `ℝⁿ ∖ 𝒟ⁿ` carries the subspace topology. A group is
trivial when it has at most one element.
-/

namespace OMA.S_mo_435770

theorem main :
    ∀ n : ℕ, 3 ≤ n →
      ∀ D : Set (EuclideanSpace ℝ (Fin n)),
        IsOpen D →
        Nonempty (D ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) →
        IsPathConnected Dᶜ →
        ∀ x : (Dᶜ : Set (EuclideanSpace ℝ (Fin n))),
          Subsingleton (FundamentalGroup (Dᶜ : Set (EuclideanSpace ℝ (Fin n))) x) := by
  sorry

end OMA.S_mo_435770
