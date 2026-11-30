import Mathlib

/-!
# Sectional curvature of a linearly transformed Euclidean immersion

https://mathoverflow.net/questions/314345#314351

The answer computes the second fundamental form by projecting the second
derivative onto the normal space and applies the computation to the changed
parametrization. Invariantly, take the old second fundamental form, apply
the ambient linear map, and project onto the new normal space. The Gauss
formula then gives the transformed sectional curvature with the transformed
metric in its denominator.
-/

namespace OMA.S_mo_314345

open scoped InnerProductSpace

abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def secondDerivative {k n : ℕ} (f : Euclidean k → Euclidean n)
    (x u v : Euclidean k) : Euclidean n :=
  fderiv ℝ (fun y => fderiv ℝ f y v) x u

noncomputable def secondForm {k n : ℕ} (f : Euclidean k → Euclidean n)
    (x u v : Euclidean k) : Euclidean n :=
  (fderiv ℝ f x).rangeᗮ.starProjection (secondDerivative f x u v)

noncomputable def gaussSection {k n : ℕ} (f : Euclidean k → Euclidean n)
    (x u v : Euclidean k) : ℝ :=
  (⟪secondForm f x u u, secondForm f x v v⟫_ℝ - ‖secondForm f x u v‖ ^ 2) /
    (‖fderiv ℝ f x u‖ ^ 2 * ‖fderiv ℝ f x v‖ ^ 2 -
      ⟪fderiv ℝ f x u, fderiv ℝ f x v⟫_ℝ ^ 2)

theorem main :
    ∀ (k n : ℕ) (f : Euclidean k → Euclidean n) (x : Euclidean k),
      ContDiffAt ℝ 2 f x → Function.Injective (fderiv ℝ f x) →
      ∀ (A : Euclidean n ≃L[ℝ] Euclidean n),
        let D := A.toContinuousLinearMap.comp (fderiv ℝ f x)
        let H := fun u v => D.rangeᗮ.starProjection (A (secondForm f x u v))
        (∀ u v, secondForm (A ∘ f) x u v = H u v) ∧
        (∀ u v, LinearIndependent ℝ ![u, v] →
          gaussSection (A ∘ f) x u v =
            (⟪H u u, H v v⟫_ℝ - ‖H u v‖ ^ 2) /
              (‖D u‖ ^ 2 * ‖D v‖ ^ 2 - ⟪D u, D v⟫_ℝ ^ 2)) := by
  sorry

end OMA.S_mo_314345
