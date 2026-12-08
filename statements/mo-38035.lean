import Mathlib

/-!
# Direct summand property for the iterated smash product A # H # H*

Source: https://mathoverflow.net/questions/38035

Let K be an algebraically closed field, H a finite-dimensional semisimple and
cosemisimple Hopf K-algebra, A a finite-dimensional left H-module algebra, and
H* = Hom_K(H, K) the dual of H. Is A a direct summand of A # H # H* as
A-bimodules?

We state the affirmative answer. As a K-vector space, the iterated smash
product (A # H) # H* has underlying space (A ⊗_K H) ⊗_K H*, with A embedded
via a ↦ (a ⊗ 1_H) ⊗ ε_H. Since H* acts trivially on A ⊆ A # H, the left and
right A-bimodule actions on (A ⊗_K H) ⊗_K H* are given on pure tensors by
  x · ((a ⊗ h) ⊗ p) = ((x * a) ⊗ h) ⊗ p,
  ((a ⊗ h) ⊗ p) · x = ∑ ((a * (h_(1) · x)) ⊗ h_(2)) ⊗ p.
By the Larson-Sweedler / Maschke theorem for Hopf algebras, cosemisimplicity
of H is characterized by the existence of a normalized left integral λ ∈ H*
with λ(1_H) = 1. A being a direct summand of (A # H) # H* as A-bimodules is
equivalent to the existence of an A-bimodule retraction π : (A # H) # H* → A
splitting the canonical embedding.
-/

namespace OMA.S_mo_38035

open scoped TensorProduct

/-- Left multiplication by `x` as a `K`-linear endomorphism of `A`. -/
def mulLeftK {K A : Type} [Field K] [Ring A] [Algebra K A] (x : A) : A →ₗ[K] A where
  toFun a := x * a
  map_add' := mul_add x
  map_smul' c a := by simp [mul_smul_comm]

/-- A left `H`-module algebra structure on a `K`-algebra `A`. -/
structure HModuleAlgebra (K H A : Type) [Field K] [Ring H] [HopfAlgebra K H]
    [Ring A] [Algebra K A] where
  act : H →ₗ[K] (A →ₗ[K] A)
  act_one : ∀ a : A, act 1 a = a
  act_mul : ∀ (h k : H) (a : A), act (h * k) a = act h (act k a)
  act_one_right : ∀ h : H, act h 1 = Coalgebra.counit (R := K) h • (1 : A)
  act_mul_right : ∀ (h : H) (a b : A),
    act h (a * b) =
      TensorProduct.lift
        (LinearMap.mk₂ K (fun h₁ h₂ : H => act h₁ a * act h₂ b)
          (fun h₁ h₂ k => by simp [add_mul])
          (fun c h₁ h₂ => by simp [smul_mul_assoc])
          (fun h₁ h₂ k => by simp [mul_add])
          (fun c h₁ h₂ => by simp [mul_smul_comm]))
        (Coalgebra.comul (R := K) h)

/-- Cosemisimplicity of a Hopf `K`-algebra `H`, characterized via Maschke's theorem
by the existence of a normalized left integral `λ ∈ H*` with `λ(1) = 1`. -/
def IsCosemisimple (K H : Type) [Field K] [Ring H] [HopfAlgebra K H] : Prop :=
  ∃ lam : Module.Dual K H, lam 1 = 1 ∧
    (TensorProduct.rid K H).toLinearMap ∘ₗ lam.lTensor H ∘ₗ Coalgebra.comul (R := K) =
      (Algebra.linearMap K H) ∘ₗ lam

/-- The underlying `K`-vector space of the iterated smash product `(A # H) # H*`. -/
abbrev DoubleSmash (K H A : Type) [Field K] [Ring H] [HopfAlgebra K H]
    [Ring A] [Algebra K A] : Type :=
  (A ⊗[K] H) ⊗[K] Module.Dual K H

/-- The left `A`-action on `(A # H) # H*`. -/
noncomputable def leftAction {K H A : Type} [Field K] [Ring H] [HopfAlgebra K H]
    [Ring A] [Algebra K A] (x : A) :
    DoubleSmash K H A →ₗ[K] DoubleSmash K H A :=
  ((mulLeftK (K := K) x).rTensor H).rTensor (Module.Dual K H)

/-- Helper map `a ⊗ h ↦ a * (h · x)` used in the right `A`-action on `A # H`. -/
noncomputable def rightActionStep {K H A : Type} [Field K] [Ring H] [HopfAlgebra K H]
    [Ring A] [Algebra K A] (M : HModuleAlgebra K H A) (x : A) :
    A ⊗[K] H →ₗ[K] A :=
  TensorProduct.lift
    (LinearMap.mk₂ K (fun (a : A) (h : H) => a * M.act h x)
      (fun a₁ a₂ h => by simp [add_mul])
      (fun c a h => by simp [smul_mul_assoc])
      (fun a h₁ h₂ => by simp [mul_add])
      (fun c a h => by simp [mul_smul_comm]))

/-- The right `A`-action on `A # H`. -/
noncomputable def rightActionAH {K H A : Type} [Field K] [Ring H] [HopfAlgebra K H]
    [Ring A] [Algebra K A] (M : HModuleAlgebra K H A) (x : A) :
    A ⊗[K] H →ₗ[K] A ⊗[K] H :=
  (rightActionStep M x).rTensor H ∘ₗ
    (TensorProduct.assoc K A H H).symm.toLinearMap ∘ₗ
    (Coalgebra.comul (R := K) (A := H)).lTensor A

/-- The right `A`-action on `(A # H) # H*`. -/
noncomputable def rightAction {K H A : Type} [Field K] [Ring H] [HopfAlgebra K H]
    [Ring A] [Algebra K A] (M : HModuleAlgebra K H A) (x : A) :
    DoubleSmash K H A →ₗ[K] DoubleSmash K H A :=
  (rightActionAH M x).rTensor (Module.Dual K H)

/-- For a finite-dimensional semisimple and cosemisimple Hopf algebra `H` over an
algebraically closed field `K` and a finite-dimensional `H`-module algebra `A`,
`A` is a direct summand of `(A # H) # H*` as an `A`-bimodule. -/
theorem main :
    ∀ (K H A : Type) [Field K] [IsAlgClosed K]
      [Ring H] [HopfAlgebra K H] [FiniteDimensional K H] [IsSemisimpleRing H]
      [Ring A] [Algebra K A] [FiniteDimensional K A],
      IsCosemisimple K H →
      ∀ (M : HModuleAlgebra K H A),
        ∃ π : DoubleSmash K H A →ₗ[K] A,
          (∀ a : A, π ((a ⊗ₜ[K] (1 : H)) ⊗ₜ[K] Coalgebra.counit (R := K)) = a) ∧
          (∀ (x : A) (m : DoubleSmash K H A), π (leftAction x m) = x * π m) ∧
          (∀ (x : A) (m : DoubleSmash K H A), π (rightAction M x m) = π m * x) := by
  sorry

end OMA.S_mo_38035
