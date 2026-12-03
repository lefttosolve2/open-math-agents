import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Is there a better function (linear or even a projection) with an essential value?

Source: https://mathoverflow.net/questions/129486
Credit: @gawydion

For a continuous map `h : X → ℝⁿ`, a point `y ∈ ℝⁿ` is called essential with respect to `h`
if there exists `ε > 0` such that every continuous `g : X → ℝⁿ` satisfying `‖g x - h x‖ < ε`
for all `x ∈ X` attains the value `y`. Given continuous maps `f : X → ℝᵐ` and `φ : ℝᵐ → ℝⁿ`
with `m > n` such that `φ ∘ f` has an essential value, the question asks whether there exists
a linear map `λ : ℝᵐ → ℝⁿ` such that `λ ∘ f` has an essential value.
-/

namespace OMA.S_mo_129486

/-- A point `y ∈ ℝⁿ` is an essential value of `h : X → ℝⁿ` if every continuous map uniformly
sufficiently close to `h` hits `y`. -/
def IsEssentialValue {X : Type} [TopologicalSpace X] {n : ℕ}
    (h : X → EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧
    ∀ g : X → EuclideanSpace ℝ (Fin n),
      Continuous g →
      (∀ x : X, ‖g x - h x‖ < ε) →
      ∃ x : X, g x = y

theorem main :
    ∀ (X : Type) [TopologicalSpace X] (m n : ℕ), n < m →
      ∀ (f : X → EuclideanSpace ℝ (Fin m))
        (φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)),
        Continuous f →
        Continuous φ →
        (∃ y : EuclideanSpace ℝ (Fin n), IsEssentialValue (φ ∘ f) y) →
        ∃ (L : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
          (y : EuclideanSpace ℝ (Fin n)),
          IsEssentialValue (L ∘ f) y := by
  sorry

end OMA.S_mo_129486
