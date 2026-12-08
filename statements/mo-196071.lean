import Mathlib

/-!
# Piecewise smooth simple closed curves on the 2-sphere

Source: https://mathoverflow.net/questions/196071
Credit: @SirMacke

Question, as the source states it: "It is known that given any smooth (`C^∞`) simple closed
curve `γ` in the 2-sphere, there is a smooth diffeomorphism of `𝕊²` taking `γ` to the standard
equator `x² + y² = 1`. Question: if `γ` is instead piecewise smooth, is there a homeomorphism of
`𝕊²` taking `γ` to the standard equator, whose restriction to the complement in `𝕊²` of the set
of non-smooth points of `γ` is a smooth diffeomorphism?"

Formalization notes (standard readings; the source gives no further conventions).
* `𝕊²` is the unit sphere `S2` of `ℝ³ = EuclideanSpace ℝ (Fin 3)` with Mathlib's smooth manifold
  structure modelled on `EuclideanSpace ℝ (Fin 2)`. The standard equator is the great circle
  `{z = 0}` of `S2` (its points satisfy `x² + y² = 1`).
* A piecewise smooth simple closed curve is a `1`-periodic map `γ : ℝ → ℝ³` with values in
  `S2`, injective on `[0, 1)`, together with a partition `0 = t₀ < t₁ < ⋯ < t_m = 1` such that
  on each closed piece `[tᵢ, tᵢ₊₁]` the map `γ` is `C^∞` (`ContDiffOn` on the closed interval,
  that is, with one-sided derivatives of all orders at the ends) and regular: its derivative
  within the piece never vanishes. Regular pieces are the usual convention for "piecewise
  smooth" curves in this context: the smooth case in the question is that of a smoothly
  embedded circle.
* A point `p` of the curve `C = γ(ℝ)` is a smooth point when, near `p`, `C` is a smoothly
  embedded arc: there are an open set `U ∋ p` of `ℝ³` and a `C^∞` map `c : ℝ → ℝ³` with nowhere
  vanishing derivative, injective on `(-1, 1)`, with `C ∩ U = c((-1, 1))`. The non-smooth points
  `N` of `γ` are the points of `C` that are not smooth points. (This depends only on the set
  `C`, not on the parametrization.)
* "A homeomorphism of `𝕊²` taking `γ` to the equator" is `h : S2 ≃ₜ S2` with `h(C) = equator`.
  "Its restriction to `S2 \ N` is a smooth diffeomorphism" is: `h` is `C^∞` on `S2 \ N` and
  its inverse is `C^∞` on `h(S2 \ N) = S2 \ h(N)`.
* `main` states the positive answer: such an `h` exists for every such curve.
-/

namespace OMA.S_mo_196071

open scoped Manifold ContDiff

/-- `ℝ³`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The unit 2-sphere in `ℝ³`. -/
abbrev S2 := Metric.sphere (0 : E3) 1

instance : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩

/-- The standard equator `{z = 0}` of the sphere. -/
def equator : Set S2 := {p | (p : E3) 2 = 0}

/-- `γ : ℝ → ℝ³` is a piecewise smooth (piecewise regular `C^∞`) simple closed curve on `S2`,
parametrized with period `1`. -/
def IsPiecewiseSmoothSimpleClosedCurve (γ : ℝ → E3) : Prop :=
  Function.Periodic γ 1 ∧ (∀ t, γ t ∈ S2) ∧ Set.InjOn γ (Set.Ico 0 1) ∧
    ∃ (m : ℕ) (τ : Fin (m + 1) → ℝ), StrictMono τ ∧ τ 0 = 0 ∧ τ (Fin.last m) = 1 ∧
      ∀ i : Fin m,
        ContDiffOn ℝ ∞ γ (Set.Icc (τ i.castSucc) (τ i.succ)) ∧
        ∀ s ∈ Set.Icc (τ i.castSucc) (τ i.succ),
          derivWithin γ (Set.Icc (τ i.castSucc) (τ i.succ)) s ≠ 0

/-- `p` is a smooth point of the set `C ⊆ ℝ³`: near `p`, `C` is a smoothly embedded arc. -/
def IsSmoothPoint (C : Set E3) (p : E3) : Prop :=
  ∃ (U : Set E3) (c : ℝ → E3), IsOpen U ∧ p ∈ U ∧ ContDiff ℝ ∞ c ∧ (∀ s, deriv c s ≠ 0) ∧
    Set.InjOn c (Set.Ioo (-1) 1) ∧ C ∩ U = c '' Set.Ioo (-1) 1

/-- The non-smooth points of the curve `γ`, as points of `S2`. -/
def nonSmoothPoints (γ : ℝ → E3) : Set S2 :=
  {p | (p : E3) ∈ Set.range γ ∧ ¬ IsSmoothPoint (Set.range γ) p}

theorem main :
    ∀ γ : ℝ → E3, IsPiecewiseSmoothSimpleClosedCurve γ →
      ∃ h : S2 ≃ₜ S2,
        h '' {p : S2 | (p : E3) ∈ Set.range γ} = equator ∧
        ContMDiffOn (𝓡 2) (𝓡 2) ∞ h (nonSmoothPoints γ)ᶜ ∧
        ContMDiffOn (𝓡 2) (𝓡 2) ∞ h.symm (h '' nonSmoothPoints γ)ᶜ := by
  sorry

end OMA.S_mo_196071
