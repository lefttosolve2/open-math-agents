import Mathlib

/-!
# The commutative ring structure on a reflection of the base ring

The derived completion of a ring is a ring, Proposition 4(1).
https://mathoverflow.net/a/491089

A full reflective class of modules is assumed closed under taking linear maps
into its objects. The reflection of the base ring has a unique compatible
commutative multiplication. Bilinearity supplies distributivity and fixes
compatibility with the original scalar action on the reflected module.
-/

namespace OMA.S_mo_489837

universe u

theorem main : ∀ (A B : Type u) [CommRing A] [AddCommGroup B] [Module A B]
    (complete : ∀ (M : Type u) [AddCommGroup M] [Module A M], Prop)
    (η : A →ₗ[A] B), complete B →
    (∀ (N M : Type u) [AddCommGroup N] [Module A N] [AddCommGroup M] [Module A M],
      complete M → complete (N →ₗ[A] M)) →
    (∀ (M : Type u) [AddCommGroup M] [Module A M], complete M →
      ∀ m : M, ∃! lift : B →ₗ[A] M, lift (η 1) = m) →
    ∃! mul : B →ₗ[A] B →ₗ[A] B,
      (∀ x, mul (η 1) x = x ∧ mul x (η 1) = x) ∧
      (∀ x y, mul x y = mul y x) ∧
      (∀ x y z, mul (mul x y) z = mul x (mul y z)) ∧
      (∀ a b, mul (η a) (η b) = η (a * b)) := by
  sorry

end OMA.S_mo_489837
