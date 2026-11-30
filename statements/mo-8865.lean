import Mathlib

/-!
# When a quotient pushout is an injective hull

MathOverflow question 8865, https://mathoverflow.net/questions/8865.
Use the scalar criterion in answer 195039 for the pushout of the product of
copies of the injective hull embedding along a surjection. Modules are written
on the left, equivalently using the opposite ring for right modules.
-/

namespace OMA.S_mo_8865

universe u

variable {R I E M : Type u} [Ring R]
  [AddCommGroup E] [Module R E] [AddCommGroup M] [Module R M]

def IsInjectiveHull {A B : Type u} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] (f : A →ₗ[R] B) : Prop :=
  Function.Injective f ∧ Module.Injective R B ∧
    ∀ b : B, b ≠ 0 → ∃ (r : R) (a : A), r • b = f a ∧ f a ≠ 0

def productEmbedding (j : R →ₗ[R] E) : (I → R) →ₗ[R] (I → E) :=
  LinearMap.piMap fun _ => j

/-- The pushout along the surjection is the quotient by the image of its kernel. -/
def pushoutKernel (j : R →ₗ[R] E) (p : (I → R) →ₗ[R] M) : Submodule R (I → E) :=
  p.ker.map (productEmbedding j)

noncomputable def pushoutMap (j : R →ₗ[R] E) (p : (I → R) →ₗ[R] M)
    (hp : Function.Surjective p) : M →ₗ[R] ((I → E) ⧸ pushoutKernel j p) :=
  (p.ker.liftQ ((pushoutKernel j p).mkQ.comp (productEmbedding j)) (by
    intro a ha
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact ⟨a, ha, rfl⟩)).comp (p.quotKerEquivOfSurjective hp).symm.toLinearMap

theorem main : ∀ {R I E M : Type u} [Ring R]
    [AddCommGroup E] [Module R E] [AddCommGroup M] [Module R M]
    (hereditary : ∀ (A : Type u) [AddCommGroup A] [Module R A],
      Module.Injective R A → ∀ K : Submodule R A, Module.Injective R (A ⧸ K))
    (j : R →ₗ[R] E) (hj : IsInjectiveHull j)
    (p : (I → R) →ₗ[R] M) (hp : Function.Surjective p),
    IsInjectiveHull (pushoutMap j p hp) ↔
      ∀ e : I → E, e ∉ LinearMap.range (productEmbedding j) → ∀ m : M,
        ∃ (r : R) (x : I → R), productEmbedding j x = r • e ∧ r • m + p x ≠ 0 := by
  sorry

end OMA.S_mo_8865
