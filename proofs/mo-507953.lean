import OMAStatements.S_mo_507953
import Mathlib

open scoped TensorProduct
open Polynomial

namespace P507
section

def fam (R S : Type) : Bool → Type := fun b => Bool.rec (motive := fun _ => Type) S R b

variable (R S : Type) [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]

local instance famCR : ∀ b, CommRing (fam R S b) := fun b =>
  Bool.rec (motive := fun b => CommRing (fam R S b)) (inferInstanceAs (CommRing S))
    (inferInstanceAs (CommRing R)) b

local instance famAlg : ∀ b, Algebra ℚ (fam R S b) := fun b =>
  Bool.rec (motive := fun b => Algebra ℚ (fam R S b)) (inferInstanceAs (Algebra ℚ S))
    (inferInstanceAs (Algebra ℚ R)) b

def famEquiv : (Π b, fam R S b) ≃ₐ[ℚ] R × S where
  toFun f := (f true, f false)
  invFun p b := Bool.rec (motive := fun b => fam R S b) p.2 p.1 b
  left_inv f := funext fun b => by cases b <;> rfl
  right_inv p := rfl
  map_mul' f g := rfl
  map_add' f g := rfl
  commutes' c := rfl

lemma fs_prod [Algebra.FormallySmooth ℚ R] [Algebra.FormallySmooth ℚ S] :
    Algebra.FormallySmooth ℚ (R × S) := by
  have : ∀ b, Algebra.FormallySmooth ℚ (fam R S b) := fun b =>
    Bool.rec (motive := fun b => Algebra.FormallySmooth ℚ (fam R S b))
      (inferInstanceAs (Algebra.FormallySmooth ℚ S)) (inferInstanceAs (Algebra.FormallySmooth ℚ R)) b
  exact Algebra.FormallySmooth.of_equiv (famEquiv R S)

lemma smooth_prod [Algebra.Smooth ℚ R] [Algebra.Smooth ℚ S] : Algebra.Smooth ℚ (R × S) := by
  have := fs_prod R S
  have : Algebra.FiniteType ℚ (R × S) := inferInstance
  exact ⟨inferInstance, (Algebra.FinitePresentation.of_finiteType).1 this⟩

end


end P507

open P507 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_507953.main) := by
  intro h
  letI algBA : Algebra (ℚ × ℚ) (ℚ × ℚ[X]) := (RingHom.prodMap (RingHom.id ℚ) Polynomial.C).toAlgebra
  haveI tBA : IsScalarTower ℚ (ℚ × ℚ) (ℚ × ℚ[X]) := IsScalarTower.of_algebraMap_eq fun c =>
    Prod.ext rfl (by change algebraMap ℚ ℚ[X] c = Polynomial.C c; rw [Polynomial.algebraMap_eq])
  letI algBC : Algebra (ℚ × ℚ) (ULift.{0} ℚ) :=
    ((ULift.ringEquiv (R := ℚ)).symm.toRingHom.comp (RingHom.fst ℚ ℚ)).toAlgebra
  haveI tBC : IsScalarTower ℚ (ℚ × ℚ) (ULift.{0} ℚ) := IsScalarTower.of_algebraMap_eq fun c => rfl
  haveI sP : Algebra.Smooth ℚ ℚ[X] := ⟨inferInstance, inferInstance⟩
  haveI sQ0 : Algebra.Smooth ℚ ℚ := ⟨inferInstance, inferInstance⟩
  haveI sQ : Algebra.Smooth ℚ (ULift.{0} ℚ) := Algebra.Smooth.of_equiv ULift.algEquiv.symm
  haveI sB : Algebra.Smooth ℚ (ℚ × ℚ) := smooth_prod ℚ ℚ
  haveI sA : Algebra.Smooth ℚ (ℚ × ℚ[X]) := smooth_prod ℚ ℚ[X]
  let f0 : (ℚ × ℚ[X]) →ₐ[ℚ × ℚ] ULift.{0} ℚ :=
    { (ULift.ringEquiv (R := ℚ)).symm.toRingHom.comp (RingHom.fst ℚ ℚ[X]) with
      commutes' := fun b => rfl }
  let φ : ((ℚ × ℚ[X]) ⊗[ℚ × ℚ] ULift.{0} ℚ) →ₐ[ℚ × ℚ] ULift.{0} ℚ :=
    Algebra.TensorProduct.lift f0 (AlgHom.id (ℚ × ℚ) _) (fun _ _ => Commute.all _ _)
  let ψ : ULift.{0} ℚ →ₐ[ℚ] ((ℚ × ℚ[X]) ⊗[ℚ × ℚ] ULift.{0} ℚ) :=
    (Algebra.ofId ℚ _).comp ULift.algEquiv.toAlgHom
  have hsm : ∀ (b : ℚ × ℚ) (a : ℚ × ℚ[X]), b • a = (b.1 * a.1, Polynomial.C b.2 * a.2) := by
    intro b a; rw [Algebra.smul_def]; rfl
  have hsmC : ∀ (b : ℚ × ℚ) (c : ULift.{0} ℚ), b • c = ULift.up b.1 * c := by
    intro b c; rw [Algebra.smul_def]; rfl
  have halg : ∀ q : ℚ, (algebraMap ℚ ((ℚ × ℚ[X]) ⊗[ℚ × ℚ] ULift.{0} ℚ) q) =
      (1 : ℚ × ℚ[X]) ⊗ₜ ULift.up q := by
    intro q
    rw [Algebra.TensorProduct.algebraMap_apply]
    have : (algebraMap ℚ (ℚ × ℚ[X]) q) = (q, q) • (1 : ℚ × ℚ[X]) := by
      rw [hsm]; ext <;> simp [Polynomial.algebraMap_eq]
    rw [this, TensorProduct.smul_tmul, hsmC, mul_one]
  have htm : ∀ (a : ℚ × ℚ[X]) (c : ULift.{0} ℚ),
      a ⊗ₜ[ℚ × ℚ] c = (1 : ℚ × ℚ[X]) ⊗ₜ (ULift.up a.1 * c) := by
    rintro ⟨a1, a2⟩ c
    have e1 : ((a1, a2) : ℚ × ℚ[X]) = ((a1, 0) : ℚ × ℚ) • (1 : ℚ × ℚ[X]) +
        ((0, 1) : ℚ × ℚ) • ((0, a2) : ℚ × ℚ[X]) := by
      rw [hsm, hsm]; ext <;> simp
    have z : (ULift.up ((0, 1) : ℚ × ℚ).1 : ULift.{0} ℚ) = 0 := rfl
    calc ((a1, a2) : ℚ × ℚ[X]) ⊗ₜ[ℚ × ℚ] c
        = (((a1, 0) : ℚ × ℚ) • (1 : ℚ × ℚ[X]) + ((0, 1) : ℚ × ℚ) • ((0, a2) : ℚ × ℚ[X]))
            ⊗ₜ[ℚ × ℚ] c := by rw [← e1]
      _ = (1 : ℚ × ℚ[X]) ⊗ₜ (ULift.up a1 * c) := by
        rw [TensorProduct.add_tmul, TensorProduct.smul_tmul, TensorProduct.smul_tmul, hsmC, hsmC, z,
          zero_mul, TensorProduct.tmul_zero, add_zero]
  have h1 : (φ.restrictScalars ℚ).comp ψ = AlgHom.id ℚ _ := by
    apply AlgHom.ext; rintro ⟨q⟩
    exact (φ.restrictScalars ℚ).commutes q
  have h2 : ψ.comp (φ.restrictScalars ℚ) = AlgHom.id ℚ _ := by
    apply AlgHom.ext; intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add] at hx hy ⊢; rw [hx, hy]
    | tmul a c =>
      rw [htm a c]
      obtain ⟨c⟩ := c
      have hφ : ∀ y, φ ((1 : ℚ × ℚ[X]) ⊗ₜ y) = y := by
        intro y; simp [φ]
      change ψ (φ ((1 : ℚ × ℚ[X]) ⊗ₜ (ULift.up a.1 * ULift.up c))) = _
      rw [hφ]
      exact halg (a.1 * c)
  let e := AlgEquiv.ofAlgHom (φ.restrictScalars ℚ) ψ h1 h2
  have hT0 : ringKrullDim ((ℚ × ℚ[X]) ⊗[ℚ × ℚ] ULift.{0} ℚ) = 0 := by
    rw [ringKrullDim_eq_of_ringEquiv (e.toRingEquiv.trans ULift.ringEquiv),
      ringKrullDim_eq_zero_of_field]
  have hC0 : ringKrullDim (ULift.{0} ℚ) = 0 := by
    rw [ringKrullDim_eq_of_ringEquiv ULift.ringEquiv, ringKrullDim_eq_zero_of_field]
  haveI : Nontrivial ((ℚ × ℚ[X]) ⊗[ℚ × ℚ] ULift.{0} ℚ) := e.symm.injective.nontrivial
  have key := h ℚ (ℚ × ℚ[X]) (ℚ × ℚ) (ULift.{0} ℚ)
    ⟨AlgHom.prod (AlgHom.fst ℚ ℚ ℚ[X]) ((Polynomial.aeval (0 : ℚ)).comp (AlgHom.snd ℚ ℚ ℚ[X])),
      by ext x <;> simp [RingHom.algebraMap_toAlgebra]⟩
    (Or.inl ⟨(Algebra.ofId ℚ (ℚ × ℚ)).comp ULift.algEquiv.toAlgHom, by
      apply AlgHom.ext; rintro ⟨q⟩; rfl⟩)
    (Algebra.Smooth.of_equiv e.symm) inferInstance
  rw [hT0, hC0, zero_add, add_zero] at key
  have hB : ringKrullDim (ℚ × ℚ) ≤ 0 := by
    have : Ring.KrullDimLE 0 (ℚ × ℚ) :=
      (isArtinianRing_iff_isNoetherianRing_krullDimLE_zero.1 inferInstance).2
    exact_mod_cast Ring.krullDimLE_iff.1 this
  have hA : 1 ≤ ringKrullDim (ℚ × ℚ[X]) := by
    have := ringKrullDim_le_of_surjective (RingHom.snd ℚ ℚ[X]) Prod.snd_surjective
    rw [Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add] at this
    exact this
  rw [key] at hB
  have := hA.trans hB
  exact absurd this (by decide)
