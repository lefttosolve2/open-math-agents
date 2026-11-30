import Mathlib

/-!
# Direct-product integration of a sum of Lie ideals

Steven Sam's answer to dh35jvn, https://mathoverflow.net/questions/15229/23233

The sum map from the direct sum of two spanning Lie ideals is a Lie algebra
homomorphism exactly when the ideals commute. For normal subgroups spanning a
group, the corresponding multiplication map gives a short exact sequence with
the intersection embedded by the anti-diagonal exactly when the subgroups commute.
-/

namespace OMA.S_mo_15229

theorem main :
    (∀ (L : Type*) [LieRing L] [LieAlgebra ℚ L]
        (I J : LieIdeal ℚ L) (_ : I ⊔ J = ⊤),
      (∃ f : (I × J) →ₗ⁅ℚ⁆ L, Function.Surjective f ∧
        ∀ p : I × J, f p = (p.1 : L) + (p.2 : L)) ↔
      ∀ x : I, ∀ y : J, ⁅(x : L), (y : L)⁆ = 0) ∧
    (∀ (G : Type*) [Group G] (H K : Subgroup G) [H.Normal] [K.Normal]
        (_ : H ⊔ K = ⊤),
      (∃ (i : (H ⊓ K : Subgroup G) →* H × K) (f : (H × K) →* G),
        Function.Injective i ∧ Function.Surjective f ∧ i.range = f.ker ∧
        (∀ a, ((i a).1 : G) = (a : G) ∧ ((i a).2 : G) = (a : G)⁻¹) ∧
        ∀ p : H × K, f p = (p.1 : G) * (p.2 : G)) ↔
      ∀ h : H, ∀ k : K, Commute (h : G) (k : G)) := by
  sorry

end OMA.S_mo_15229
