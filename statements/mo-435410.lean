import Mathlib

namespace OMA.S_mo_435410

open scoped Manifold ContDiff

def HasExample {n : ℕ} {H : Type} [TopologicalSpace H]
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H) : Prop :=
  ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M)
    (_ : SecondCountableTopology M) (_ : ChartedSpace H M) (_ : IsManifold I ∞ M)
    (_ : Monoid M) (_ : ContMDiffMul I ∞ M),
    ¬ ∃ s : Fin n → (x : M) → TangentSpace I x,
      IsLocalFrameOn I (EuclideanSpace ℝ (Fin n)) ∞ s Set.univ

theorem main : (∃ n : ℕ, HasExample (𝓡 n)) ∨
    (∃ n : ℕ, HasExample (𝓡∂ (n + 1))) := by sorry

end OMA.S_mo_435410
