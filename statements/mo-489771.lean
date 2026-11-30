import Mathlib

/-!
# The periodic K-theory cooperation ratio is group-like

MathOverflow question 489771, periodic calculation in answer 490094.
https://mathoverflow.net/a/490094

For the periodic cooperation ratio, write u and v for the images of
the invertible Bott coefficient under the left and right unit maps.
The tensor product of cooperations uses the right unit on its first
copy and the left unit on its second copy. In that tensor product,
the displayed coproduct u⁻¹ ⊗ v equals w ⊗ w for w = u⁻¹v.
We state the balanced-tensor calculation with separate ring copies.
-/

namespace OMA.S_mo_489771

open scoped TensorProduct

theorem main : ∀ (R A B : Type*) [CommRing R] [CommRing A] [CommRing B]
    (leftA rightA : R →+* A) (leftB rightB : R →+* B) (t : Rˣ),
    letI : Algebra R A := rightA.toAlgebra
    letI : Algebra R B := leftB.toAlgebra
    let u := Units.map leftA.toMonoidHom t
    let v := Units.map rightA.toMonoidHom t
    let u' := Units.map leftB.toMonoidHom t
    let v' := Units.map rightB.toMonoidHom t
    (↑u⁻¹ : A) ⊗ₜ[R] (↑v' : B) =
      (↑(u⁻¹ * v) : A) ⊗ₜ[R] (↑(u'⁻¹ * v') : B) := by
  sorry

end OMA.S_mo_489771
