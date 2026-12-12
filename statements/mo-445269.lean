import Mathlib.Analysis.BoxIntegral.DivergenceTheorem
import Mathlib.Analysis.BoxIntegral.Integrability
import Mathlib.Analysis.Convex.Combination

/-!
# Closed convex constraints on the divergence of a field with prescribed drift

Source: Timothy Chow, https://mathoverflow.net/questions/445269
Credit: @siddsg7

The question requests additional examples of problems admitting an elegant
Henstock–Kurzweil proof. Here is one whose statement only involves derivatives,
convexity and boundary values.

On the unit cube, take a continuous field with values in a real Banach space
in each coordinate direction. Suppose it is differentiable except at countably
many points. On each pair of opposite faces the corresponding component has
a constant difference dᵢ. If the divergence lies in a given nonempty closed
convex set wherever the derivative is prescribed, must the sum of the dᵢ
belong to the same set? No integrability of derivatives is assumed.

For example, in the plane of values take the epigraph y ≥ x². A pointwise
quadratic constraint on the divergences of two fields then forces the same
quadratic constraint on their total drifts.

The gauge proof uses the GP generalization of the Henstock–Kurzweil integral
to several variables. In one dimension this is ordinary Henstock–Kurzweil
integration. Every tagged sum on the unit cube is already a convex combination.
-/

namespace OMA.S_mo_445269
noncomputable section

def Claim : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (n : ℕ) (C : Set E), C.Nonempty → IsClosed C → Convex ℝ C →
    ∀ (f : (Fin (n + 1) → ℝ) → Fin (n + 1) → E)
      (D : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → E))
      (s : Set (Fin (n + 1) → ℝ)) (d : Fin (n + 1) → E),
      s.Countable → ContinuousOn f (Set.Icc 0 1) →
      (∀ x ∈ Set.Icc 0 1 \ s, HasFDerivWithinAt f (D x) (Set.Icc 0 1) x) →
      (∀ i : Fin (n + 1), ∀ y : Fin n → ℝ, y ∈ Set.Icc 0 1 →
        f (i.insertNth 1 y) i - f (i.insertNth 0 y) i = d i) →
      (∀ x ∈ Set.Icc 0 1 \ s, (∑ i, D x (Pi.single i 1) i) ∈ C) →
      (∑ i, d i) ∈ C

theorem main : Claim := by
  sorry

end
end OMA.S_mo_445269
