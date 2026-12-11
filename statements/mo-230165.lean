import Mathlib

/-!
# Local criterion for extending functions on symplectic leaves

https://mathoverflow.net/questions/230165
The images of the leaf immersions partition the manifold, as encoded by the
equivalence from the disjoint union of leaves. On an open foliation patch the
plaque data assemble to a real-valued function. A simultaneous smooth extension
exists exactly when the assembled functions are smooth on a covering by patches.
-/

open Set
open scoped Manifold ContDiff

namespace OMA.S_mo_230165

theorem main : ∀ {E H M A J : Type*} {L : A → Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
    (leaves : (Σ a, L a) ≃ M) (f : (a : A) → L a → ℝ)
    (U : J → Set M) (hopen : ∀ j, IsOpen (U j))
    (hcover : ∀ x, ∃ j, x ∈ U j),
    (∃ F : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ F ∧
      ∀ a y, F (leaves ⟨a, y⟩) = f a y) ↔
    ∀ j, ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun x => f (leaves.symm x).1 (leaves.symm x).2) (U j) := by
  sorry

end OMA.S_mo_230165
