import Mathlib

/-!
# Module algebras and comodule algebras

Source: https://mathoverflow.net/questions/293640
Credit: @marcusbuffett

The proposed change of handedness fails for the canonical pairing.
Use the function Hopf algebra on the finite group S₃ as both H and A,
with its coproduct as the left coaction. In function coordinates the
coproduct is a ↦ ((g, h) ↦ a (g * h)). Its dual is the group algebra.
The functional given by the basis vector at g evaluates the first
coordinate at g. Contracting in that coordinate reverses multiplication.
-/

open scoped MonoidAlgebra

namespace OMA.S_mo_293640

abbrev G := Equiv.Perm (Fin 3)

noncomputable def contraction (f : ℚ[G]) (a : G → ℚ) (h : G) : ℚ :=
  f.coeff.sum fun g c => c * a (g * h)

theorem main :
    (∀ f g : ℚ[G], ∀ a : G → ℚ,
      contraction (f * g) a = contraction g (contraction f a)) ∧
    ∃ (f g : ℚ[G]) (a : G → ℚ),
      contraction (f * g) a ≠ contraction f (contraction g a) := by
  sorry

end OMA.S_mo_293640
