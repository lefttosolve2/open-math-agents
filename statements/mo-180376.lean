import Mathlib

namespace OMA.S_mo_180376

/-- The product from the question, with the additive coordinate first. -/
def twisted {A B : Type*} [AddCommMonoid A] [CommMonoid B] [DistribMulAction B A]
    (x y : A × B) : A × B :=
  (y.2 • x.1 + x.2 • y.1, x.2 * y.2)

/-- Extend the monoid action by linearity over the natural monoid semiring. -/
noncomputable def extendAction (A B : Type*) [AddCommMonoid A] [CommMonoid B] [DistribMulAction B A] :
    MonoidAlgebra ℕ B →+* AddMonoid.End A :=
  (MonoidAlgebra.lift ℕ (AddMonoid.End A) B
    { toFun := fun b =>
        { toFun := fun a => b • a
          map_zero' := smul_zero b
          map_add' := smul_add b }
      map_one' := AddMonoidHom.ext (one_smul B)
      map_mul' := fun b c => AddMonoidHom.ext (mul_smul b c) }).toRingHom

/-- Every such product embeds in a trivial square-zero extension of a monoid
semiring. An action by a group makes the product isomorphic to the direct product,
by rescaling the additive coordinate. For a module over a commutative
semiring, the same product is exactly the multiplicative operation of
the trivial square-zero extension, with the coordinates exchanged. -/
theorem main :
    (∀ (A B : Type*) [AddCommMonoid A] [CommGroup B] [DistribMulAction B A],
      ∃ e : (A × B) ≃ (Additive B × A),
        ∀ x y, (e (twisted x y)).1 = (e x).1 + (e y).1 ∧
          (e (twisted x y)).2 = (e x).2 + (e y).2) ∧
    (∀ (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M],
      let _ : SMul (MulOpposite R) M := ⟨fun r m => r.unop • m⟩
      ∃ e : (M × R) ≃ TrivSqZeroExt R M, ∀ x y, e (twisted x y) = e x * e y) ∧
    (∀ (A B : Type*) [AddCommMonoid A] [CommMonoid B] [DistribMulAction B A],
      let _ : Module (MonoidAlgebra ℕ B) A := Module.compHom A (extendAction A B)
      let _ : SMul (MulOpposite (MonoidAlgebra ℕ B)) A := ⟨fun r a => r.unop • a⟩
      ∃ f : A × B → TrivSqZeroExt (MonoidAlgebra ℕ B) A,
        Function.Injective f ∧ ∀ x y, f (twisted x y) = f x * f y) := by
  sorry

end OMA.S_mo_180376
