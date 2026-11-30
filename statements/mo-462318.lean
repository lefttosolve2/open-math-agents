import Mathlib

/-!
# Stable homeomorphism theorem for bi-Lipschitz mappings

Source https://mathoverflow.net/questions/462318
-/

namespace OMA.S_mo_462318

open AlgebraicTopology CategoryTheory

/-- The unit sphere with the metric inherited from Euclidean space. -/
abbrev Sphere (n : ℕ) :=
  ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)

/-- Orientation preservation is identity action on top-degree integral singular homology.
In dimension zero, this also detects whether the two points are fixed. -/
noncomputable def PreservesOrientation {n : ℕ} (f : Sphere n ≃ₜ Sphere n) : Prop :=
  let H := (singularHomologyFunctor (ModuleCat ℤ) n).obj (ModuleCat.of ℤ ℤ)
  let continuousMap : ContinuousMap (Sphere n) (Sphere n) := ⟨f, f.continuous⟩
  H.map (TopCat.ofHom continuousMap) = 𝟙 (H.obj (TopCat.of (Sphere n)))

/-- A homeomorphism is bi-Lipschitz when it and its inverse are Lipschitz. -/
def IsBiLipschitz {n : ℕ} (f : Sphere n ≃ₜ Sphere n) : Prop :=
  (∃ K : NNReal, LipschitzWith K f) ∧ (∃ K : NNReal, LipschitzWith K f.symm)

theorem main :
    ∀ (n : ℕ) (f : Sphere n ≃ₜ Sphere n),
      PreservesOrientation f → IsBiLipschitz f →
        ∃ factors : List (Sphere n ≃ₜ Sphere n), factors ≠ [] ∧
          (∀ g ∈ factors, IsBiLipschitz g ∧
            ∃ U : Set (Sphere n), IsOpen U ∧ U.Nonempty ∧ Set.EqOn g id U) ∧
          (f : Sphere n → Sphere n) =
            factors.foldr (fun g h => (g : Sphere n → Sphere n) ∘ h) id := by
  sorry

end OMA.S_mo_462318
