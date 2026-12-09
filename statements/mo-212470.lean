import Mathlib

/-!
# Are functions whose partial derivatives are simple functions dense in $W^{1,\infty}$?

Source: https://mathoverflow.net/questions/212470
Credit: @ogaarden

The source asks: in a 2D domain, are the functions whose partial derivatives are simple
functions dense in `W^{1,∞}`? (A comment there: the answer is yes in one dimension, and
false in every dimension for piecewise linear functions instead.)

Translation notes.

* "A 2D domain" is a nonempty connected open set `Ω ⊆ ℝ²`; the question is asked for every
  such `Ω`. Functions are real valued.
* `W^{1,∞}(Ω)` is identified, as usual, with the functions that are locally Lipschitz on
  `Ω`, bounded on `Ω`, and have essentially bounded gradient on `Ω`: every element of
  `W^{1,∞}(Ω)` has such a (continuous) representative, and for locally Lipschitz functions
  the weak gradient is the a.e. classical gradient (Rademacher), which is `fderiv ℝ u`.
  Values outside `Ω` play no role.
* "Partial derivatives are simple functions": each `∂_i v` agrees a.e. on `Ω` with a
  simple function (a measurable function taking finitely many values), `MeasureTheory.SimpleFunc`.
* The `W^{1,∞}(Ω)` distance is `‖u - v‖_{L^∞(Ω)} + ‖|∇(u - v)|‖_{L^∞(Ω)}`; dense means
  every `u ∈ W^{1,∞}(Ω)` is within any `ε > 0` of such a `v`. Any other standard choice of
  the `W^{1,∞}` norm is equivalent to this one, so density does not depend on the choice.
-/

namespace OMA.S_mo_212470

open MeasureTheory

/-- The plane `ℝ²`. -/
abbrev E := EuclideanSpace ℝ (Fin 2)

/-- `u ∈ W^{1,∞}(Ω)` (continuous representative): locally Lipschitz on `Ω`, bounded on `Ω`,
with essentially bounded gradient on `Ω`. -/
def MemW1Infty (Ω : Set E) (u : E → ℝ) : Prop :=
  LocallyLipschitzOn Ω u ∧ (∃ M : ℝ, ∀ x ∈ Ω, |u x| ≤ M) ∧
    ∃ L : ℝ, ∀ᵐ x ∂(volume.restrict Ω), ‖fderiv ℝ u x‖ ≤ L

/-- The `W^{1,∞}(Ω)` distance `‖u - v‖_{L^∞(Ω)} + ‖|∇(u - v)|‖_{L^∞(Ω)}`. -/
noncomputable def w1InftyDist (Ω : Set E) (u v : E → ℝ) : ENNReal :=
  eLpNorm (u - v) ⊤ (volume.restrict Ω) +
    eLpNorm (fun x => ‖fderiv ℝ (u - v) x‖) ⊤ (volume.restrict Ω)

/-- `∂_i v`, the partial derivative of `v` in the `i`-th coordinate direction. -/
noncomputable def partialDeriv (v : E → ℝ) (i : Fin 2) (x : E) : ℝ :=
  fderiv ℝ v x (EuclideanSpace.single i 1)

/-- The source's question: on every 2D domain `Ω`, the functions in `W^{1,∞}(Ω)` whose
partial derivatives are simple functions are dense in `W^{1,∞}(Ω)`. -/
theorem main : ∀ Ω : Set E, IsOpen Ω → IsConnected Ω →
    ∀ u : E → ℝ, MemW1Infty Ω u → ∀ ε : ℝ, 0 < ε →
      ∃ v : E → ℝ, MemW1Infty Ω v ∧
        (∀ i : Fin 2, ∃ s : SimpleFunc E ℝ, partialDeriv v i =ᵐ[volume.restrict Ω] s) ∧
        w1InftyDist Ω u v < ENNReal.ofReal ε := by
  sorry

end OMA.S_mo_212470
