import Mathlib

/-!
# A question about the approximation of convex cones

Source: https://mathoverflow.net/questions/218935
Credit: @marcusbuffett

Polyhedral cones are represented in their finitely generated form.
The boundary integrals use the stated restriction of ambient Lebesgue
measure. The approximants are increasing and their union is dense in
the closure of the given cone.
-/

namespace OMA.S_mo_218935

open Filter MeasureTheory
open scoped Topology

theorem main :
    ∀ (n : ℕ) (K : ConvexCone ℝ (EuclideanSpace ℝ (Fin n))),
      (K : Set (EuclideanSpace ℝ (Fin n))).Nonempty →
      ∃ Kseq : ℕ → PointedCone ℝ (EuclideanSpace ℝ (Fin n)),
        Monotone Kseq ∧ (∀ m, (Kseq m).FG) ∧
        closure (⋃ m, (Kseq m : Set (EuclideanSpace ℝ (Fin n)))) = closure (K : Set _) ∧
        ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, Continuous f → HasCompactSupport f →
          Tendsto (fun m => ∫ x in frontier (Kseq m : Set _), f x) atTop
            (𝓝 (∫ x in frontier (K : Set _), f x)) := by
  sorry

end OMA.S_mo_218935
