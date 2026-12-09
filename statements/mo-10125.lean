import Mathlib

/-!
# Ring-valued points of locally ringed spaces
Source: https://mathoverflow.net/questions/10125

The functor on affine points is not faithful, already for one-point
locally ringed spaces. This answers the faithfulness question using
the ring-map formulation in the post. For a one-point space with local
ring B, a map from Spec R is encoded by B →+* R sending the nonunits of
B into the nilradical of R (the standard description of morphisms
Spec R → (pt, B) of locally ringed spaces, stated in the post and corrected to the
nilradical in its comments; this identification is not re-proved in Lean).
Precomposition of these ring maps is the
induced map on affine points. The two local homomorphisms agree on every
such precomposition while differing as ring homomorphisms.

The post's discussion of fullness is separate. The comments explain
the affine-point condition but give no faithfulness counterexample.
-/

namespace OMA.S_mo_10125

def affinePoint {B R : Type*} [CommRing B] [CommRing R] (p : B →+* R) : Prop :=
  ∀ b, ¬ IsUnit b → IsNilpotent (p b)

theorem main :
    ∃ (A B : Type) (ra : CommRing A) (rb : CommRing B),
      letI := ra
      letI := rb
      IsLocalRing A ∧ IsLocalRing B ∧
        ∃ f g : A →+* B, IsLocalHom f ∧ IsLocalHom g ∧ f ≠ g ∧
          ∀ (R : Type) [CommRing R] (p : B →+* R),
            affinePoint p → p.comp f = p.comp g := by
  sorry

end OMA.S_mo_10125
