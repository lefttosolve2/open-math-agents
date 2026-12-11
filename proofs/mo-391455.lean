import OMAStatements.S_mo_391455

/-!
# Proof of Majid's ribbon Hopf algebra axiom implications

We prove both Claim 1 (`(1) ∧ (2) → (4)`) and Claim 2 (`(2) ∧ (3) ∧ (4) → (1)`)
from `OMA.S_mo_391455.main` over any commutative ring `k` via the identity
`m((S ⊗ id)((R₂₁ R)⁻¹)) = (u * S(u))⁻¹`, which transforms axiom `(2)` together with
centrality of `v` into `ε(v) • 1 = S(v) * v * (u * S(u))⁻¹`.
-/

noncomputable section

open scoped TensorProduct
open Coalgebra HopfAlgebra OMA.S_mo_391455

namespace OMA.P_mo_391455

section Helpers

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

private def R₁₂Hom (k H : Type*) [CommRing k] [Ring H] [Algebra k H] :
    H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H :=
  Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := H ⊗[k] H) (B := H)

private def R₂₃Hom (k H : Type*) [CommRing k] [Ring H] [Algebra k H] :
    H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H :=
  (Algebra.TensorProduct.assoc k k k H H H).symm.toAlgHom.comp Algebra.TensorProduct.includeRight

private def R₁₃Hom (k H : Type*) [CommRing k] [Ring H] [Algebra k H] :
    H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H :=
  Algebra.TensorProduct.map
    (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := H) (B := H))
    (AlgHom.id k H)

private def R₂₁Hom (k H : Type*) [CommRing k] [Ring H] [Algebra k H] :
    H ⊗[k] H →ₐ[k] H ⊗[k] H :=
  (Algebra.TensorProduct.comm k H H).toAlgHom

@[simp] private lemma mul'_tmul (a b : H) : LinearMap.mul' k H (a ⊗ₜ[k] b) = a * b := rfl

@[simp] private lemma R₁₂_zero : R₁₂ k H 0 = 0 := map_zero (R₁₂Hom k H)
@[simp] private lemma R₁₂_add (x y : H ⊗[k] H) : R₁₂ k H (x + y) = R₁₂ k H x + R₁₂ k H y :=
  map_add (R₁₂Hom k H) x y
@[simp] private lemma R₁₂_smul (r : k) (x : H ⊗[k] H) : R₁₂ k H (r • x) = r • R₁₂ k H x :=
  map_smul (R₁₂Hom k H) r x
@[simp] private lemma R₁₂_tmul (a b : H) :
    R₁₂ k H (a ⊗ₜ[k] b) = (a ⊗ₜ[k] b) ⊗ₜ[k] (1 : H) := rfl
private lemma R₁₂_one : R₁₂ k H 1 = 1 := map_one (R₁₂Hom k H)
private lemma R₁₂_mul (x y : H ⊗[k] H) : R₁₂ k H (x * y) = R₁₂ k H x * R₁₂ k H y :=
  map_mul (R₁₂Hom k H) x y

@[simp] private lemma R₂₃_zero : R₂₃ k H 0 = 0 := map_zero (R₂₃Hom k H)
@[simp] private lemma R₂₃_add (x y : H ⊗[k] H) : R₂₃ k H (x + y) = R₂₃ k H x + R₂₃ k H y :=
  map_add (R₂₃Hom k H) x y
@[simp] private lemma R₂₃_smul (r : k) (x : H ⊗[k] H) : R₂₃ k H (r • x) = r • R₂₃ k H x :=
  map_smul (R₂₃Hom k H) r x
@[simp] private lemma R₂₃_tmul (a b : H) :
    R₂₃ k H (a ⊗ₜ[k] b) = ((1 : H) ⊗ₜ[k] a) ⊗ₜ[k] b := rfl

@[simp] private lemma R₁₃_zero : R₁₃ k H 0 = 0 := map_zero (R₁₃Hom k H)
@[simp] private lemma R₁₃_add (x y : H ⊗[k] H) : R₁₃ k H (x + y) = R₁₃ k H x + R₁₃ k H y :=
  map_add (R₁₃Hom k H) x y
@[simp] private lemma R₁₃_smul (r : k) (x : H ⊗[k] H) : R₁₃ k H (r • x) = r • R₁₃ k H x :=
  map_smul (R₁₃Hom k H) r x
@[simp] private lemma R₁₃_tmul (a b : H) :
    R₁₃ k H (a ⊗ₜ[k] b) = (a ⊗ₜ[k] (1 : H)) ⊗ₜ[k] b := rfl
private lemma R₁₃_one : R₁₃ k H 1 = 1 := map_one (R₁₃Hom k H)
private lemma R₁₃_mul (x y : H ⊗[k] H) : R₁₃ k H (x * y) = R₁₃ k H x * R₁₃ k H y :=
  map_mul (R₁₃Hom k H) x y

@[simp] private lemma R₂₁_zero : R₂₁ k H 0 = 0 := map_zero (R₂₁Hom k H)
@[simp] private lemma R₂₁_add (x y : H ⊗[k] H) : R₂₁ k H (x + y) = R₂₁ k H x + R₂₁ k H y :=
  map_add (R₂₁Hom k H) x y
@[simp] private lemma R₂₁_smul (r : k) (x : H ⊗[k] H) : R₂₁ k H (r • x) = r • R₂₁ k H x :=
  map_smul (R₂₁Hom k H) r x
@[simp] private lemma R₂₁_tmul (a b : H) : R₂₁ k H (a ⊗ₜ[k] b) = b ⊗ₜ[k] a := rfl
private lemma R₂₁_one : R₂₁ k H 1 = 1 := map_one (R₂₁Hom k H)
private lemma R₂₁_mul (x y : H ⊗[k] H) : R₂₁ k H (x * y) = R₂₁ k H x * R₂₁ k H y :=
  map_mul (R₂₁Hom k H) x y

private def epsL (k H : Type*) [CommRing k] [Ring H] [HopfAlgebra k H] :
    H ⊗[k] H →ₐ[k] H :=
  (Algebra.TensorProduct.lid k H).toAlgHom.comp
    (Algebra.TensorProduct.map (Bialgebra.counitAlgHom k H) (AlgHom.id k H))

@[simp]
private lemma epsL_tmul (a b : H) : epsL k H (a ⊗ₜ[k] b) = counit (R := k) a • b := by
  simp [epsL]

private def epsR (k H : Type*) [CommRing k] [Ring H] [HopfAlgebra k H] :
    H ⊗[k] H →ₐ[k] H :=
  (Algebra.TensorProduct.rid k k H).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id k H) (Bialgebra.counitAlgHom k H))

@[simp]
private lemma epsR_tmul (a b : H) : epsR k H (a ⊗ₜ[k] b) = counit (R := k) b • a := by
  simp [epsR]

private lemma epsL_comul (a : H) : epsL k H (comul (R := k) a) = a := by
  have h : ∀ X : H ⊗[k] H,
      epsL k H X = Algebra.TensorProduct.lid k H (counit.rTensor H X) := fun X => by
    induction X using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [LinearMap.rTensor_tmul]
    | add x y hx hy => simp [map_add, hx, hy]
  rw [h, rTensor_counit_comul]
  simp

private def eps1 (k H : Type*) [CommRing k] [Ring H] [HopfAlgebra k H] :
    (H ⊗[k] H) ⊗[k] H →ₐ[k] H ⊗[k] H :=
  Algebra.TensorProduct.map (epsL k H) (AlgHom.id k H)

@[simp]
private lemma eps1_tmul (a b c : H) :
    eps1 k H ((a ⊗ₜ[k] b) ⊗ₜ[k] c) = (counit (R := k) a • b) ⊗ₜ[k] c := by
  simp [eps1]

private def eps3 (k H : Type*) [CommRing k] [Ring H] [HopfAlgebra k H] :
    (H ⊗[k] H) ⊗[k] H →ₐ[k] H ⊗[k] H :=
  (Algebra.TensorProduct.rid k k (H ⊗[k] H)).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id k (H ⊗[k] H)) (Bialgebra.counitAlgHom k H))

@[simp]
private lemma eps3_tmul (a b c : H) :
    eps3 k H ((a ⊗ₜ[k] b) ⊗ₜ[k] c) = counit (R := k) c • (a ⊗ₜ[k] b) := by
  simp [eps3]

private lemma eps1_comul_tensor_id (X : H ⊗[k] H) :
    eps1 k H (LinearMap.rTensor H (comul (R := k) (A := H)) X) = X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    change (epsL k H (comul (R := k) a)) ⊗ₜ[k] b = a ⊗ₜ[k] b
    rw [epsL_comul]
  | add x y hx hy => simp [map_add, hx, hy]

private lemma eps1_R₁₃ (X : H ⊗[k] H) :
    eps1 k H (R₁₃ k H X) = Algebra.TensorProduct.includeRight (epsL k H X) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp [Algebra.TensorProduct.includeRight_apply, TensorProduct.smul_tmul']
  | add x y hx hy => simp [map_add, hx, hy]

private lemma eps1_R₂₃ (X : H ⊗[k] H) : eps1 k H (R₂₃ k H X) = X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add x y hx hy => simp [map_add, hx, hy]

private lemma eps3_id_tensor_comul (X : H ⊗[k] H) :
    eps3 k H ((Algebra.TensorProduct.assoc k k k H H H).symm
      (LinearMap.lTensor H (comul (R := k) (A := H)) X)) = X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    let r := ℛ k b
    rw [LinearMap.lTensor_tmul, ← r.eq, TensorProduct.tmul_sum, map_sum, map_sum]
    have hterm : ∀ i ∈ r.index,
        eps3 k H ((Algebra.TensorProduct.assoc k k k H H H).symm
          (a ⊗ₜ[k] (r.left i ⊗ₜ[k] r.right i))) =
          a ⊗ₜ[k] (counit (R := k) (r.right i) • r.left i) := fun i _ => by
      rw [Algebra.TensorProduct.assoc_symm_tmul, eps3_tmul, TensorProduct.smul_tmul',
        TensorProduct.smul_tmul]
    rw [Finset.sum_congr rfl hterm, ← TensorProduct.tmul_sum]
    have hsum : ∑ i ∈ r.index, counit (R := k) (r.right i) • r.left i = b := by
      have hl := congrArg (Algebra.TensorProduct.rid k k H) (lTensor_counit_comul (R := k) b)
      rw [← r.eq, map_sum, map_sum] at hl
      have hterm2 : ∀ i ∈ r.index,
          Algebra.TensorProduct.rid k k H (counit.lTensor H (r.left i ⊗ₜ[k] r.right i)) =
            counit (R := k) (r.right i) • r.left i := fun i _ => by
        simp [LinearMap.lTensor_tmul]
      rw [Finset.sum_congr rfl hterm2] at hl
      exact hl.trans (by simp)
    rw [hsum]
  | add x y hx hy => simp [map_add, hx, hy]

private lemma eps3_R₁₃ (X : H ⊗[k] H) :
    eps3 k H (R₁₃ k H X) =
      Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := H) (B := H) (epsR k H X) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp [Algebra.TensorProduct.includeLeft_apply, TensorProduct.smul_tmul']
  | add x y hx hy => simp [map_add, hx, hy]

private lemma eps3_R₁₂ (X : H ⊗[k] H) : eps3 k H (R₁₂ k H X) = X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add x y hx hy => simp [map_add, hx, hy]

private lemma epsL_R_eq_one {R : H ⊗[k] H} (hQT : IsQuasitriangular k H R) :
    epsL k H R = 1 := by
  have h1 := congrArg (eps1 k H) hQT.comul_tensor_id
  rw [eps1_comul_tensor_id, map_mul, eps1_R₁₃, eps1_R₂₃] at h1
  have h2 : Algebra.TensorProduct.includeRight (epsL k H R) * R = 1 * R := by
    simpa using h1.symm
  have h3 := hQT.isUnit_R.mul_right_cancel h2
  have h4 := congrArg (epsL k H) h3
  simpa [Algebra.TensorProduct.includeRight_apply] using h4

private lemma epsR_R_eq_one {R : H ⊗[k] H} (hQT : IsQuasitriangular k H R) :
    epsR k H R = 1 := by
  have h1 := congrArg (eps3 k H) hQT.id_tensor_comul
  rw [eps3_id_tensor_comul, map_mul, eps3_R₁₃, eps3_R₁₂] at h1
  have h2 : Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := H) (B := H)
      (epsR k H R) * R = 1 * R := by
    simpa using h1.symm
  have h3 := hQT.isUnit_R.mul_right_cancel h2
  have h4 := congrArg (epsR k H) h3
  simpa [Algebra.TensorProduct.includeLeft_apply] using h4

private lemma epsL_R₂₁_eq_one {R : H ⊗[k] H} (hQT : IsQuasitriangular k H R) :
    epsL k H (R₂₁ k H R) = 1 := by
  have h : ∀ X : H ⊗[k] H, epsL k H (R₂₁ k H X) = epsR k H X := fun X => by
    induction X using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add x y hx hy => simp [map_add, hx, hy]
  rw [h R, epsR_R_eq_one hQT]

private def S₁ (k H : Type*) [CommRing k] [Ring H] [HopfAlgebra k H] :
    H ⊗[k] H →ₗ[k] H ⊗[k] H :=
  (antipode k).rTensor H

@[simp] private lemma S₁_zero : S₁ k H 0 = 0 := map_zero _
@[simp] private lemma S₁_add (x y : H ⊗[k] H) : S₁ k H (x + y) = S₁ k H x + S₁ k H y := map_add _ x y
@[simp] private lemma S₁_tmul (a b : H) : S₁ k H (a ⊗ₜ[k] b) = antipode k a ⊗ₜ[k] b := rfl

private def S₂ (k H : Type*) [CommRing k] [Ring H] [HopfAlgebra k H] :
    H ⊗[k] H →ₗ[k] H ⊗[k] H :=
  (antipode k).lTensor H

@[simp] private lemma S₂_zero : S₂ k H 0 = 0 := map_zero _
@[simp] private lemma S₂_add (x y : H ⊗[k] H) : S₂ k H (x + y) = S₂ k H x + S₂ k H y := map_add _ x y
@[simp] private lemma S₂_tmul (a b : H) : S₂ k H (a ⊗ₜ[k] b) = a ⊗ₜ[k] antipode k b := rfl

private def SS (k H : Type*) [CommRing k] [Ring H] [HopfAlgebra k H] :
    H ⊗[k] H →ₗ[k] H ⊗[k] H :=
  TensorProduct.map (antipode k) (antipode k)

@[simp] private lemma SS_zero : SS k H 0 = 0 := map_zero _
@[simp] private lemma SS_add (x y : H ⊗[k] H) : SS k H (x + y) = SS k H x + SS k H y := map_add _ x y
@[simp] private lemma SS_tmul (a b : H) :
    SS k H (a ⊗ₜ[k] b) = antipode k a ⊗ₜ[k] antipode k b := rfl

private def mul12Antipode (k H : Type*) [CommRing k] [Ring H] [HopfAlgebra k H] :
    (H ⊗[k] H) ⊗[k] H →ₗ[k] H ⊗[k] H :=
  (LinearMap.mul' k H).rTensor H ∘ₗ ((antipode k).rTensor H).rTensor H

@[simp]
private lemma mul12Antipode_tmul (a b c : H) :
    mul12Antipode k H ((a ⊗ₜ[k] b) ⊗ₜ[k] c) = (antipode k a * b) ⊗ₜ[k] c := rfl

private def mul23Antipode (k H : Type*) [CommRing k] [Ring H] [HopfAlgebra k H] :
    (H ⊗[k] H) ⊗[k] H →ₗ[k] H ⊗[k] H :=
  (LinearMap.mul' k H).lTensor H ∘ₗ ((antipode k).lTensor H).lTensor H ∘ₗ
    (Algebra.TensorProduct.assoc k k k H H H).toLinearMap

@[simp]
private lemma mul23Antipode_tmul (a b c : H) :
    mul23Antipode k H ((a ⊗ₜ[k] b) ⊗ₜ[k] c) = a ⊗ₜ[k] (b * antipode k c) := rfl

private lemma mul12Antipode_R₁₃_R₂₃ (X Y : H ⊗[k] H) :
    mul12Antipode k H (R₁₃ k H X * R₂₃ k H Y) = S₁ k H X * Y := by
  let L : H ⊗[k] H →ₗ[k] H ⊗[k] H →ₗ[k] H ⊗[k] H :=
    { toFun := fun x =>
        mul12Antipode k H ∘ₗ LinearMap.mulLeft k (R₁₃ k H x) ∘ₗ
          (R₂₃Hom k H).toLinearMap
      map_add' := fun x₁ x₂ => by ext y; simp [add_mul]
      map_smul' := fun r x => by ext y; simp [smul_mul_assoc] }
  have hL : L =
      { toFun := fun x => LinearMap.mulLeft k (S₁ k H x)
        map_add' := fun x₁ x₂ => by ext y; simp [add_mul]
        map_smul' := fun r x => by ext y; simp } := by
    ext a b c d
    simp [L, R₂₃Hom, Algebra.TensorProduct.tmul_mul_tmul]
  exact congrArg (fun f => f X Y) hL

private lemma mul23Antipode_R₁₂_R₁₃ (X Y : H ⊗[k] H) :
    mul23Antipode k H (R₁₂ k H X * R₁₃ k H Y) = X * S₂ k H Y := by
  let L : H ⊗[k] H →ₗ[k] H ⊗[k] H →ₗ[k] H ⊗[k] H :=
    { toFun := fun x =>
        mul23Antipode k H ∘ₗ LinearMap.mulLeft k (R₁₂ k H x) ∘ₗ
          (R₁₃Hom k H).toLinearMap
      map_add' := fun x₁ x₂ => by ext y; simp [add_mul]
      map_smul' := fun r x => by ext y; simp [smul_mul_assoc] }
  have hL : L =
      { toFun := fun x => LinearMap.mulLeft k x ∘ₗ S₂ k H
        map_add' := fun x₁ x₂ => by ext y; simp [add_mul]
        map_smul' := fun r x => by ext y; simp } := by
    ext a b c d
    simp [L, R₁₃Hom, Algebra.TensorProduct.tmul_mul_tmul]
  exact congrArg (fun f => f X Y) hL

private lemma S₁_R_eq_inv {R : H ⊗[k] H} (hQT : IsQuasitriangular k H R) :
    S₁ k H R = (hQT.isUnit_R.unit⁻¹ : (H ⊗[k] H)ˣ).val := by
  have h1 := congrArg (mul12Antipode k H) hQT.comul_tensor_id
  have hlhs : ∀ X : H ⊗[k] H,
      mul12Antipode k H (LinearMap.rTensor H (comul (R := k) (A := H)) X) =
        Algebra.TensorProduct.includeRight (epsL k H X) := fun X => by
    induction X using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      change (LinearMap.mul' k H ((antipode k).rTensor H (comul (R := k) a))) ⊗ₜ[k] b =
        (1 : H) ⊗ₜ[k] (counit (R := k) a • b)
      rw [mul_antipode_rTensor_comul_apply (R := k) a, Algebra.algebraMap_eq_smul_one,
        TensorProduct.smul_tmul]
    | add x y hx hy => simp [map_add, hx, hy]
  rw [hlhs R, epsL_R_eq_one hQT, map_one, mul12Antipode_R₁₃_R₂₃] at h1
  have hmul : S₁ k H R * R = 1 := h1.symm
  calc
    S₁ k H R = (S₁ k H R * R) * (hQT.isUnit_R.unit⁻¹ : (H ⊗[k] H)ˣ).val := by
      rw [mul_assoc, hQT.isUnit_R.mul_val_inv, mul_one]
    _ = (hQT.isUnit_R.unit⁻¹ : (H ⊗[k] H)ˣ).val := by rw [hmul, one_mul]

private lemma S₂_Rinv_eq_R {R : H ⊗[k] H} (hQT : IsQuasitriangular k H R) :
    S₂ k H (hQT.isUnit_R.unit⁻¹ : (H ⊗[k] H)ˣ).val = R := by
  let Rinv := (hQT.isUnit_R.unit⁻¹ : (H ⊗[k] H)ˣ).val
  have hRRinv : R * Rinv = 1 := hQT.isUnit_R.mul_val_inv
  let idComul : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H :=
    (Algebra.TensorProduct.assoc k k k H H H).symm.toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id k H) (Bialgebra.comulAlgHom k H))
  have hidR : idComul R = R₁₃ k H R * R₁₂ k H R := hQT.id_tensor_comul
  have hidInv : idComul Rinv = R₁₂ k H Rinv * R₁₃ k H Rinv := by
    have hmul : (R₁₃ k H R * R₁₂ k H R) * (R₁₂ k H Rinv * R₁₃ k H Rinv) = 1 := by
      calc
        (R₁₃ k H R * R₁₂ k H R) * (R₁₂ k H Rinv * R₁₃ k H Rinv)
            = R₁₃ k H R * ((R₁₂ k H R * R₁₂ k H Rinv) * R₁₃ k H Rinv) := by
              simp only [mul_assoc]
        _ = R₁₃ k H R * R₁₃ k H Rinv := by
              rw [← R₁₂_mul, hRRinv, R₁₂_one, one_mul]
        _ = 1 := by
              rw [← R₁₃_mul, hRRinv, R₁₃_one]
    have hprod : idComul R * idComul Rinv = 1 := by
      rw [← map_mul, hRRinv, map_one]
    rw [hidR] at hprod
    have hunit : IsUnit (R₁₃ k H R * R₁₂ k H R) := by
      rw [← hidR]
      exact hQT.isUnit_R.map idComul.toRingHom
    exact hunit.mul_left_cancel (hprod.trans hmul.symm)
  have hmul23 : ∀ a : H, ∀ Y : H ⊗[k] H,
      mul23Antipode k H ((Algebra.TensorProduct.assoc k k k H H H).symm (a ⊗ₜ[k] Y)) =
        a ⊗ₜ[k] LinearMap.mul' k H ((antipode k).lTensor H Y) := by
    intro a Y
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | tmul b c => simp [LinearMap.lTensor_tmul]
    | add y₁ y₂ hy₁ hy₂ => simp [TensorProduct.tmul_add, map_add, hy₁, hy₂]
  have h1 := congrArg (mul23Antipode k H) hidInv
  have hlhs : ∀ X : H ⊗[k] H,
      mul23Antipode k H (idComul X) =
        Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := H) (B := H)
          (epsR k H X) := fun X => by
    induction X using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      change mul23Antipode k H
        ((Algebra.TensorProduct.assoc k k k H H H).symm (a ⊗ₜ[k] comul (R := k) b)) =
        (counit (R := k) b • a) ⊗ₜ[k] (1 : H)
      rw [hmul23, mul_antipode_lTensor_comul_apply (R := k) b, Algebra.algebraMap_eq_smul_one,
        ← TensorProduct.smul_tmul]
    | add x y hx hy => simp [map_add, hx, hy]
  rw [hlhs, show epsR k H Rinv = 1 from by
      have he : epsR k H R * epsR k H Rinv = 1 := by
        rw [← map_mul, hRRinv, map_one]
      rw [epsR_R_eq_one hQT, one_mul] at he
      exact he,
    map_one, mul23Antipode_R₁₂_R₁₃] at h1
  have hmul : Rinv * S₂ k H Rinv = 1 := h1.symm
  calc
    S₂ k H Rinv = R * (Rinv * S₂ k H Rinv) := by
      rw [← mul_assoc, hRRinv, one_mul]
    _ = R := by rw [hmul, mul_one]

private lemma SS_R_eq_R {R : H ⊗[k] H} (hQT : IsQuasitriangular k H R) :
    SS k H R = R := by
  have hcomp : ∀ X : H ⊗[k] H, SS k H X = S₂ k H (S₁ k H X) := fun X => by
    induction X using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rfl
    | add x y hx hy => simp [hx, hy]
  rw [hcomp R, S₁_R_eq_inv hQT, S₂_Rinv_eq_R hQT]

private lemma SS_mul (X Y : H ⊗[k] H) : SS k H (X * Y) = SS k H Y * SS k H X := by
  let L : H ⊗[k] H →ₗ[k] H ⊗[k] H →ₗ[k] H ⊗[k] H :=
    { toFun := fun x => SS k H ∘ₗ LinearMap.mulLeft k x
      map_add' := fun x₁ x₂ => by ext y; simp [add_mul]
      map_smul' := fun r x => by ext y; simp }
  have hL : L =
      { toFun := fun x => LinearMap.mulRight k (SS k H x) ∘ₗ SS k H
        map_add' := fun x₁ x₂ => by ext y; simp [mul_add]
        map_smul' := fun r x => by ext y; simp } := by
    ext a b c d
    simp [L, SS, Algebra.TensorProduct.tmul_mul_tmul, antipode_mul_antidistrib]
  exact congrArg (fun f => f X Y) hL

private lemma SS_Rinv_eq_Rinv {R : H ⊗[k] H} (hQT : IsQuasitriangular k H R) :
    SS k H (hQT.isUnit_R.unit⁻¹ : (H ⊗[k] H)ˣ).val =
      (hQT.isUnit_R.unit⁻¹ : (H ⊗[k] H)ˣ).val := by
  let Rinv := (hQT.isUnit_R.unit⁻¹ : (H ⊗[k] H)ˣ).val
  have hRRinv : R * Rinv = 1 := hQT.isUnit_R.mul_val_inv
  have hRinvR : Rinv * R = 1 := hQT.isUnit_R.val_inv_mul
  have h1 : SS k H (R * Rinv) = 1 := by
    rw [hRRinv]
    simp [SS, Algebra.TensorProduct.one_def]
  rw [SS_mul, SS_R_eq_R hQT] at h1
  exact hQT.isUnit_R.mul_right_cancel (by rw [h1, hRinvR])

private def phi (k H : Type*) [CommRing k] [Ring H] [HopfAlgebra k H] :
    H ⊗[k] H →ₗ[k] H :=
  LinearMap.mul' k H ∘ₗ (antipode k).rTensor H

@[simp]
private lemma phi_tmul (a b : H) : phi k H (a ⊗ₜ[k] b) = antipode k a * b := rfl

private def phiRev (k H : Type*) [CommRing k] [Ring H] [HopfAlgebra k H] :
    H ⊗[k] H →ₗ[k] H :=
  phi k H ∘ₗ (Algebra.TensorProduct.comm k H H).toLinearMap

@[simp]
private lemma phiRev_tmul (a b : H) : phiRev k H (a ⊗ₜ[k] b) = antipode k b * a := rfl

private lemma phiRev_R_eq_drinfeldU (R : H ⊗[k] H) :
    phiRev k H R = drinfeldU R := rfl

private def psiRev (k H : Type*) [CommRing k] [Ring H] [HopfAlgebra k H] :
    H ⊗[k] H →ₗ[k] H :=
  TensorProduct.lift
    { toFun := fun a =>
        { toFun := fun b => antipode k b * antipode k (antipode k a)
          map_add' := fun b₁ b₂ => by simp [add_mul]
          map_smul' := fun r b => by simp }
      map_add' := fun a₁ a₂ => by ext b; simp [mul_add]
      map_smul' := fun r a => by ext b; simp }

@[simp]
private lemma psiRev_tmul (a b : H) :
    psiRev k H (a ⊗ₜ[k] b) = antipode k b * antipode k (antipode k a) := rfl

private def drinfeldW (k H : Type*) [CommRing k] [Ring H] [HopfAlgebra k H]
    (R : H ⊗[k] H) : H :=
  LinearMap.mul' k H (S₂ k H (R₂₁ k H (S₁ k H R)))

private lemma drinfeldW_eq_psiRev_Rinv {R : H ⊗[k] H} (hQT : IsQuasitriangular k H R) :
    drinfeldW k H R = psiRev k H (hQT.isUnit_R.unit⁻¹ : (H ⊗[k] H)ˣ).val := by
  have h1 : ∀ X : H ⊗[k] H,
      LinearMap.mul' k H (S₂ k H (R₂₁ k H (SS k H X))) = psiRev k H X := fun X => by
    induction X using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add x y hx hy => simp [map_add, hx, hy]
  conv_lhs => rw [drinfeldW, S₁_R_eq_inv hQT, ← SS_Rinv_eq_Rinv hQT, h1]

private def psi1 (k H : Type*) [CommRing k] [Ring H] [HopfAlgebra k H] :
    (H ⊗[k] H) ⊗[k] H →ₗ[k] H :=
  TensorProduct.lift
    (TensorProduct.lift
      { toFun := fun a =>
          { toFun := fun b =>
              { toFun := fun c => antipode k (antipode k c) * antipode k b * a
                map_add' := fun c₁ c₂ => by simp [add_mul]
                map_smul' := fun r c => by simp }
            map_add' := fun b₁ b₂ => by ext c; simp [mul_add, add_mul]
            map_smul' := fun r b => by ext c; simp }
        map_add' := fun a₁ a₂ => by ext b c; simp [mul_add]
        map_smul' := fun r a => by ext b c; simp })

@[simp]
private lemma psi1_tmul (a b c : H) :
    psi1 k H ((a ⊗ₜ[k] b) ⊗ₜ[k] c) = antipode k (antipode k c) * antipode k b * a := rfl

private lemma psi1_left_action (T : H ⊗[k] H) (x : H) :
    psi1 k H (R₁₂ k H T * LinearMap.rTensor H (comul (R := k) (A := H)) (comul (R := k) x)) =
      phiRev k H T * x := by
  induction T using TensorProduct.induction_on with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ => simp [add_mul, map_add, hx₁, hx₂]
  | tmul r₁ r₂ =>
    rw [← Coalgebra.coassoc_symm_apply x]
    let L : H ⊗[k] (H ⊗[k] H) →ₗ[k] H :=
      psi1 k H ∘ₗ LinearMap.mulLeft k (R₁₂ k H (r₁ ⊗ₜ[k] r₂)) ∘ₗ
        (Algebra.TensorProduct.assoc k k k H H H).symm.toLinearMap
    change L (LinearMap.lTensor H (comul (R := k) (A := H)) (comul (R := k) x)) =
      (antipode k r₂ * r₁) * x
    have hL : ∀ a b c : H, L (a ⊗ₜ[k] (b ⊗ₜ[k] c)) =
        antipode k (b * antipode k c) * (antipode k r₂ * r₁) * a := fun a b c => by
      simp [L, Algebra.TensorProduct.tmul_mul_tmul, antipode_mul_antidistrib, mul_assoc]
    have hcom : ∀ a d : H, L (a ⊗ₜ[k] comul (R := k) d) =
        (antipode k r₂ * r₁) * (counit (R := k) d • a) := fun a d => by
      let rd := ℛ k d
      rw [← rd.eq, TensorProduct.tmul_sum, map_sum]
      have hterm : ∀ i ∈ rd.index,
          L (a ⊗ₜ[k] (rd.left i ⊗ₜ[k] rd.right i)) =
            antipode k (rd.left i * antipode k (rd.right i)) *
              (antipode k r₂ * r₁) * a := fun i _ => hL _ _ _
      rw [Finset.sum_congr rfl hterm]
      simp only [← Finset.sum_mul, ← map_sum]
      rw [sum_mul_antipode_eq_smul rd, map_smul, antipode_one,
        smul_mul_assoc, smul_mul_assoc, one_mul, Algebra.mul_smul_comm]
    have hsum : ∀ Y : H ⊗[k] H, L (LinearMap.lTensor H (comul (R := k) (A := H)) Y) =
        (antipode k r₂ * r₁) * (Algebra.TensorProduct.rid k k H (counit.lTensor H Y)) := by
      intro Y
      induction Y using TensorProduct.induction_on with
      | zero => simp
      | tmul a d =>
        change L (a ⊗ₜ[k] comul (R := k) d) = _
        rw [hcom]
        simp [LinearMap.lTensor_tmul]
      | add y₁ y₂ hy₁ hy₂ => simp [map_add, mul_add, hy₁, hy₂]
    rw [hsum (comul (R := k) x), lTensor_counit_comul]
    simp

private lemma psi1_right_action (T : H ⊗[k] H) (x : H) :
    psi1 k H
        ((Algebra.TensorProduct.comm k H H).toLinearMap.rTensor H
          (LinearMap.rTensor H (comul (R := k) (A := H)) (comul (R := k) x)) * R₁₂ k H T) =
      antipode k (antipode k x) * phiRev k H T := by
  induction T using TensorProduct.induction_on with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ => simp [mul_add, map_add, hx₁, hx₂]
  | tmul r₁ r₂ =>
    let Rmap : (H ⊗[k] H) ⊗[k] H →ₗ[k] H :=
      psi1 k H ∘ₗ LinearMap.mulRight k (R₁₂ k H (r₁ ⊗ₜ[k] r₂))
    change Rmap ((Algebra.TensorProduct.comm k H H).toLinearMap.rTensor H
        (LinearMap.rTensor H (comul (R := k) (A := H)) (comul (R := k) x))) =
      antipode k (antipode k x) * (antipode k r₂ * r₁)
    have hR : ∀ a b c : H, Rmap ((b ⊗ₜ[k] a) ⊗ₜ[k] c) =
        antipode k (antipode k c) * antipode k r₂ * (antipode k a * b) * r₁ := fun a b c => by
      simp [Rmap, Algebra.TensorProduct.tmul_mul_tmul, antipode_mul_antidistrib, mul_assoc]
    have hcom : ∀ d c : H,
        Rmap ((Algebra.TensorProduct.comm k H H (comul (R := k) d)) ⊗ₜ[k] c) =
          antipode k (antipode k (counit (R := k) d • c)) * (antipode k r₂ * r₁) := fun d c => by
      let rd := ℛ k d
      rw [← rd.eq]
      simp only [map_sum, Algebra.TensorProduct.comm_tmul, TensorProduct.sum_tmul]
      have hterm : ∀ i ∈ rd.index,
          Rmap ((rd.right i ⊗ₜ[k] rd.left i) ⊗ₜ[k] c) =
            antipode k (antipode k c) * antipode k r₂ *
              (antipode k (rd.left i) * rd.right i) * r₁ := fun i _ => hR _ _ _
      rw [Finset.sum_congr rfl hterm]
      simp only [← Finset.sum_mul, ← Finset.mul_sum]
      rw [sum_antipode_mul_eq_smul rd]
      simp only [Algebra.mul_smul_comm, smul_mul_assoc, mul_one, mul_assoc, map_smul]
    have hsum : ∀ Y : H ⊗[k] H,
        Rmap ((Algebra.TensorProduct.comm k H H).toLinearMap.rTensor H
          (LinearMap.rTensor H (comul (R := k) (A := H)) Y)) =
          antipode k (antipode k (Algebra.TensorProduct.lid k H (counit.rTensor H Y))) *
            (antipode k r₂ * r₁) := by
      intro Y
      induction Y using TensorProduct.induction_on with
      | zero => simp
      | tmul d c =>
        change Rmap ((Algebra.TensorProduct.comm k H H (comul (R := k) d)) ⊗ₜ[k] c) = _
        rw [hcom]
        simp [LinearMap.rTensor_tmul]
      | add y₁ y₂ hy₁ hy₂ => simp [map_add, add_mul, hy₁, hy₂]
    rw [hsum (comul (R := k) x), rTensor_counit_comul]
    simp

private lemma drinfeldU_mul_eq {R : H ⊗[k] H} (hQT : IsQuasitriangular k H R) (x : H) :
    drinfeldU R * x = antipode k (antipode k x) * drinfeldU R := by
  have heq : R₁₂ k H R * LinearMap.rTensor H (comul (R := k) (A := H)) (comul (R := k) x) =
      (Algebra.TensorProduct.comm k H H).toLinearMap.rTensor H
        (LinearMap.rTensor H (comul (R := k) (A := H)) (comul (R := k) x)) * R₁₂ k H R := by
    let Y := comul (R := k) x
    change R₁₂ k H R * LinearMap.rTensor H (comul (R := k) (A := H)) Y =
      (Algebra.TensorProduct.comm k H H).toLinearMap.rTensor H
        (LinearMap.rTensor H (comul (R := k) (A := H)) Y) * R₁₂ k H R
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | tmul d c =>
      change (R ⊗ₜ[k] (1 : H)) * ((comul (R := k) d) ⊗ₜ[k] c) =
        ((Algebra.TensorProduct.comm k H H (comul (R := k) d)) ⊗ₜ[k] c) * (R ⊗ₜ[k] (1 : H))
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        one_mul, mul_one, hQT.mul_comul_eq d]
    | add y₁ y₂ hy₁ hy₂ => simp [map_add, mul_add, add_mul, hy₁, hy₂]
  have hpsi := congrArg (psi1 k H) heq
  rw [psi1_left_action, psi1_right_action, phiRev_R_eq_drinfeldU] at hpsi
  exact hpsi

private def psi2R (k H : Type*) [CommRing k] [Ring H] [HopfAlgebra k H] :
    H ⊗[k] (H ⊗[k] H) →ₗ[k] H :=
  TensorProduct.lift
    { toFun := fun a =>
        TensorProduct.lift
          { toFun := fun b =>
              { toFun := fun c => c * antipode k b * antipode k (antipode k a)
                map_add' := fun c₁ c₂ => by simp [add_mul]
                map_smul' := fun r c => by simp }
            map_add' := fun b₁ b₂ => by ext c; simp [mul_add, add_mul]
            map_smul' := fun r b => by ext c; simp }
      map_add' := fun a₁ a₂ => by ext b c; simp [mul_add]
      map_smul' := fun r a => by ext b c; simp }

@[simp]
private lemma psi2R_tmul (a b c : H) :
    psi2R k H (a ⊗ₜ[k] (b ⊗ₜ[k] c)) = c * antipode k b * antipode k (antipode k a) := rfl

private lemma psi2R_left_action (T : H ⊗[k] H) (x : H) :
    psi2R k H
        (LinearMap.lTensor H (comul (R := k) (A := H)) (comul (R := k) x) *
          ((1 : H) ⊗ₜ[k] T)) =
      x * LinearMap.mul' k H (S₂ k H (R₂₁ k H T)) := by
  induction T using TensorProduct.induction_on with
  | zero => simp [TensorProduct.tmul_zero]
  | add x₁ x₂ hx₁ hx₂ => simp [TensorProduct.tmul_add, mul_add, map_add, hx₁, hx₂]
  | tmul s₁ s₂ =>
    rw [← Coalgebra.coassoc_apply x]
    let L : (H ⊗[k] H) ⊗[k] H →ₗ[k] H :=
      psi2R k H ∘ₗ LinearMap.mulRight k ((1 : H) ⊗ₜ[k] (s₁ ⊗ₜ[k] s₂)) ∘ₗ
        (Algebra.TensorProduct.assoc k k k H H H).toLinearMap
    change L (LinearMap.rTensor H (comul (R := k) (A := H)) (comul (R := k) x)) =
      x * (s₂ * antipode k s₁)
    have hL : ∀ a b c : H, L ((a ⊗ₜ[k] b) ⊗ₜ[k] c) =
        c * (s₂ * antipode k s₁) * antipode k (antipode k a * b) := fun a b c => by
      simp [L, Algebra.TensorProduct.tmul_mul_tmul, antipode_mul_antidistrib, mul_assoc]
    have hcom : ∀ d c : H, L (comul (R := k) d ⊗ₜ[k] c) =
        (counit (R := k) d • c) * (s₂ * antipode k s₁) := fun d c => by
      let rd := ℛ k d
      rw [← rd.eq, TensorProduct.sum_tmul, map_sum]
      have hterm : ∀ i ∈ rd.index,
          L ((rd.left i ⊗ₜ[k] rd.right i) ⊗ₜ[k] c) =
            c * (s₂ * antipode k s₁) *
              antipode k (antipode k (rd.left i) * rd.right i) := fun i _ => hL _ _ _
      rw [Finset.sum_congr rfl hterm]
      simp only [← Finset.mul_sum, ← map_sum]
      rw [sum_antipode_mul_eq_smul rd, map_smul, antipode_one,
        Algebra.mul_smul_comm, mul_one, ← smul_mul_assoc]
    have hsum : ∀ Y : H ⊗[k] H, L (LinearMap.rTensor H (comul (R := k) (A := H)) Y) =
        Algebra.TensorProduct.lid k H (counit.rTensor H Y) * (s₂ * antipode k s₁) := by
      intro Y
      induction Y using TensorProduct.induction_on with
      | zero => simp
      | tmul d c =>
        change L (comul (R := k) d ⊗ₜ[k] c) = _
        rw [hcom]
        simp [LinearMap.rTensor_tmul]
      | add y₁ y₂ hy₁ hy₂ => simp [map_add, add_mul, hy₁, hy₂]
    rw [hsum (comul (R := k) x), rTensor_counit_comul]
    simp

private lemma psi2R_right_action (T : H ⊗[k] H) (x : H) :
    psi2R k H
        (((1 : H) ⊗ₜ[k] T) *
          (Algebra.TensorProduct.comm k H H).toLinearMap.lTensor H
            (LinearMap.lTensor H (comul (R := k) (A := H)) (comul (R := k) x))) =
      LinearMap.mul' k H (S₂ k H (R₂₁ k H T)) * antipode k (antipode k x) := by
  induction T using TensorProduct.induction_on with
  | zero => simp [TensorProduct.tmul_zero]
  | add x₁ x₂ hx₁ hx₂ => simp [TensorProduct.tmul_add, add_mul, map_add, hx₁, hx₂]
  | tmul s₁ s₂ =>
    let Rmap : H ⊗[k] (H ⊗[k] H) →ₗ[k] H :=
      psi2R k H ∘ₗ LinearMap.mulLeft k ((1 : H) ⊗ₜ[k] (s₁ ⊗ₜ[k] s₂))
    change Rmap ((Algebra.TensorProduct.comm k H H).toLinearMap.lTensor H
        (LinearMap.lTensor H (comul (R := k) (A := H)) (comul (R := k) x))) =
      (s₂ * antipode k s₁) * antipode k (antipode k x)
    have hR : ∀ a b c : H, Rmap (a ⊗ₜ[k] (c ⊗ₜ[k] b)) =
        s₂ * (b * antipode k c) * antipode k s₁ * antipode k (antipode k a) := fun a b c => by
      simp [Rmap, Algebra.TensorProduct.tmul_mul_tmul, antipode_mul_antidistrib, mul_assoc]
    have hcom : ∀ a d : H,
        Rmap (a ⊗ₜ[k] Algebra.TensorProduct.comm k H H (comul (R := k) d)) =
          (s₂ * antipode k s₁) * antipode k (antipode k (counit (R := k) d • a)) := fun a d => by
      let rd := ℛ k d
      rw [← rd.eq]
      simp only [map_sum, Algebra.TensorProduct.comm_tmul, TensorProduct.tmul_sum]
      have hterm : ∀ i ∈ rd.index,
          Rmap (a ⊗ₜ[k] (rd.right i ⊗ₜ[k] rd.left i)) =
            s₂ * (rd.left i * antipode k (rd.right i)) * antipode k s₁ *
              antipode k (antipode k a) := fun i _ => hR _ _ _
      rw [Finset.sum_congr rfl hterm]
      simp only [← Finset.sum_mul, ← Finset.mul_sum]
      rw [sum_mul_antipode_eq_smul rd]
      simp only [Algebra.mul_smul_comm, smul_mul_assoc, mul_one, mul_assoc, map_smul]
    have hsum : ∀ Y : H ⊗[k] H,
        Rmap ((Algebra.TensorProduct.comm k H H).toLinearMap.lTensor H
          (LinearMap.lTensor H (comul (R := k) (A := H)) Y)) =
          (s₂ * antipode k s₁) *
            antipode k (antipode k (Algebra.TensorProduct.rid k k H (counit.lTensor H Y))) := by
      intro Y
      induction Y using TensorProduct.induction_on with
      | zero => simp
      | tmul a d =>
        change Rmap (a ⊗ₜ[k] Algebra.TensorProduct.comm k H H (comul (R := k) d)) = _
        rw [hcom]
        simp [LinearMap.lTensor_tmul]
      | add y₁ y₂ hy₁ hy₂ => simp [map_add, mul_add, hy₁, hy₂]
    rw [hsum (comul (R := k) x), lTensor_counit_comul]
    simp

private lemma mul_drinfeldW_eq {R : H ⊗[k] H} (hQT : IsQuasitriangular k H R) (x : H) :
    x * drinfeldW k H R = drinfeldW k H R * antipode k (antipode k x) := by
  let Rinv := (hQT.isUnit_R.unit⁻¹ : (H ⊗[k] H)ˣ).val
  have hRRinv : R * Rinv = 1 := hQT.isUnit_R.mul_val_inv
  have hRinvR : Rinv * R = 1 := hQT.isUnit_R.val_inv_mul
  have hcommInv : ∀ d : H, comul (R := k) d * Rinv =
      Rinv * Algebra.TensorProduct.comm k H H (comul (R := k) d) := fun d => by
    calc
      comul (R := k) d * Rinv = (Rinv * R) * (comul (R := k) d * Rinv) := by
        rw [hRinvR, one_mul]
      _ = Rinv * (R * comul (R := k) d) * Rinv := by simp only [mul_assoc]
      _ = Rinv * (Algebra.TensorProduct.comm k H H (comul (R := k) d) * R) * Rinv := by
        rw [hQT.mul_comul_eq d]
      _ = Rinv * Algebra.TensorProduct.comm k H H (comul (R := k) d) := by
        simp only [mul_assoc, hRRinv, mul_one]
  have heq : LinearMap.lTensor H (comul (R := k) (A := H)) (comul (R := k) x) *
        ((1 : H) ⊗ₜ[k] Rinv) =
      ((1 : H) ⊗ₜ[k] Rinv) *
        (Algebra.TensorProduct.comm k H H).toLinearMap.lTensor H
          (LinearMap.lTensor H (comul (R := k) (A := H)) (comul (R := k) x)) := by
    let Y := comul (R := k) x
    change LinearMap.lTensor H (comul (R := k) (A := H)) Y * ((1 : H) ⊗ₜ[k] Rinv) =
      ((1 : H) ⊗ₜ[k] Rinv) *
        (Algebra.TensorProduct.comm k H H).toLinearMap.lTensor H
          (LinearMap.lTensor H (comul (R := k) (A := H)) Y)
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | tmul a d =>
      change (a ⊗ₜ[k] comul (R := k) d) * ((1 : H) ⊗ₜ[k] Rinv) =
        ((1 : H) ⊗ₜ[k] Rinv) * (a ⊗ₜ[k] Algebra.TensorProduct.comm k H H (comul (R := k) d))
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, one_mul, hcommInv d]
    | add y₁ y₂ hy₁ hy₂ => simp [map_add, add_mul, mul_add, hy₁, hy₂]
  have hpsi := congrArg (psi2R k H) heq
  rw [psi2R_left_action, psi2R_right_action] at hpsi
  simpa [drinfeldW, Rinv, S₁_R_eq_inv hQT] using hpsi

private lemma drinfeldW_mul_drinfeldU {R : H ⊗[k] H} (hQT : IsQuasitriangular k H R) :
    drinfeldW k H R * drinfeldU R = 1 := by
  let L : H ⊗[k] H →ₗ[k] H ⊗[k] H →ₗ[k] H :=
    { toFun := fun x => phiRev k H ∘ₗ LinearMap.mulLeft k x
      map_add' := fun x₁ x₂ => by ext y; simp [add_mul]
      map_smul' := fun r x => by ext y; simp }
  let mid : H →ₗ[k] H ⊗[k] H →ₗ[k] H :=
    { toFun := fun z =>
        TensorProduct.lift
          { toFun := fun a =>
              { toFun := fun b => antipode k b * z * a
                map_add' := fun b₁ b₂ => by simp [add_mul]
                map_smul' := fun r b => by simp }
            map_add' := fun a₁ a₂ => by ext b; simp [mul_add]
            map_smul' := fun r a => by ext b; simp }
      map_add' := fun z₁ z₂ => by ext a b; simp [mul_add, add_mul]
      map_smul' := fun r z => by ext a b; simp }
  have hL : ∀ X Y : H ⊗[k] H, phiRev k H (X * Y) = mid (phiRev k H X) Y := fun X Y => by
    have heq : L =
        { toFun := fun x => mid (phiRev k H x)
          map_add' := fun x₁ x₂ => by ext y; simp [map_add]
          map_smul' := fun r x => by ext y; simp } := by
      ext a₁ b₁ a₂ b₂
      simp [L, mid, Algebra.TensorProduct.tmul_mul_tmul, antipode_mul_antidistrib, mul_assoc]
    exact congrArg (fun f => f X Y) heq
  have hmid : ∀ Y : H ⊗[k] H, mid (drinfeldU R) Y = psiRev k H Y * drinfeldU R := fun Y => by
    induction Y using TensorProduct.induction_on with
    | zero => simp [mid]
    | tmul a b =>
      change antipode k b * drinfeldU R * a =
        (antipode k b * antipode k (antipode k a)) * drinfeldU R
      rw [mul_assoc, drinfeldU_mul_eq hQT a, mul_assoc]
    | add y₁ y₂ hy₁ hy₂ => simp [map_add, add_mul, hy₁, hy₂]
  let Rinv := (hQT.isUnit_R.unit⁻¹ : (H ⊗[k] H)ˣ).val
  have hRRinv : R * Rinv = 1 := hQT.isUnit_R.mul_val_inv
  have h1 : phiRev k H (R * Rinv) = 1 := by
    rw [hRRinv]
    simp [Algebra.TensorProduct.one_def]
  rw [hL R Rinv, phiRev_R_eq_drinfeldU, hmid Rinv, ← drinfeldW_eq_psiRev_Rinv hQT] at h1
  exact h1

private lemma drinfeldU_mul_drinfeldW {R : H ⊗[k] H} (hQT : IsQuasitriangular k H R) :
    drinfeldU R * drinfeldW k H R = 1 := by
  let L : H ⊗[k] H →ₗ[k] H ⊗[k] H →ₗ[k] H :=
    { toFun := fun x => psiRev k H ∘ₗ LinearMap.mulLeft k x
      map_add' := fun x₁ x₂ => by ext y; simp [add_mul]
      map_smul' := fun r x => by ext y; simp }
  let mid : H →ₗ[k] H ⊗[k] H →ₗ[k] H :=
    { toFun := fun z =>
        TensorProduct.lift
          { toFun := fun a =>
              { toFun := fun b => antipode k b * z * antipode k (antipode k a)
                map_add' := fun b₁ b₂ => by simp [add_mul]
                map_smul' := fun r b => by simp }
            map_add' := fun a₁ a₂ => by ext b; simp [mul_add]
            map_smul' := fun r a => by ext b; simp }
      map_add' := fun z₁ z₂ => by ext a b; simp [mul_add, add_mul]
      map_smul' := fun r z => by ext a b; simp }
  have hL : ∀ X Y : H ⊗[k] H, psiRev k H (X * Y) = mid (psiRev k H X) Y := fun X Y => by
    have heq : L =
        { toFun := fun x => mid (psiRev k H x)
          map_add' := fun x₁ x₂ => by ext y; simp [map_add]
          map_smul' := fun r x => by ext y; simp } := by
      ext a₁ b₁ a₂ b₂
      simp [L, mid, Algebra.TensorProduct.tmul_mul_tmul, antipode_mul_antidistrib, mul_assoc]
    exact congrArg (fun f => f X Y) heq
  have hmid : ∀ Y : H ⊗[k] H, mid (drinfeldW k H R) Y = phiRev k H Y * drinfeldW k H R := fun Y => by
    induction Y using TensorProduct.induction_on with
    | zero => simp [mid]
    | tmul a b =>
      change antipode k b * drinfeldW k H R * antipode k (antipode k a) =
        (antipode k b * a) * drinfeldW k H R
      rw [mul_assoc, ← mul_drinfeldW_eq hQT a, mul_assoc]
    | add y₁ y₂ hy₁ hy₂ => simp [map_add, add_mul, hy₁, hy₂]
  let Rinv := (hQT.isUnit_R.unit⁻¹ : (H ⊗[k] H)ˣ).val
  have hRinvR : Rinv * R = 1 := hQT.isUnit_R.val_inv_mul
  have h1 : psiRev k H (Rinv * R) = 1 := by
    rw [hRinvR]
    simp [Algebra.TensorProduct.one_def]
  rw [hL Rinv R, ← drinfeldW_eq_psiRev_Rinv hQT, hmid R, phiRev_R_eq_drinfeldU] at h1
  exact h1

private lemma antipode_sq_drinfeldU {R : H ⊗[k] H} (hQT : IsQuasitriangular k H R) :
    antipode k (antipode k (drinfeldU R)) = drinfeldU R := by
  have h : ∀ X : H ⊗[k] H,
      antipode k (antipode k (phiRev k H X)) = phiRev k H (SS k H (SS k H X)) := fun X => by
    induction X using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [SS, antipode_mul_antidistrib]
    | add x y hx hy => simp [map_add, hx, hy]
  rw [← phiRev_R_eq_drinfeldU, h, SS_R_eq_R hQT, SS_R_eq_R hQT]

private lemma drinfeldU_comm_antipode {R : H ⊗[k] H} (hQT : IsQuasitriangular k H R) :
    drinfeldU R * antipode k (drinfeldU R) = antipode k (drinfeldU R) * drinfeldU R := by
  have h1 := mul_drinfeldW_eq hQT (antipode k (drinfeldU R))
  have h3 : antipode k (antipode k (antipode k (drinfeldU R))) = antipode k (drinfeldU R) :=
    congrArg (antipode k) (antipode_sq_drinfeldU hQT)
  rw [h3] at h1
  have h2 : drinfeldU R * (antipode k (drinfeldU R) * drinfeldW k H R) * drinfeldU R =
      drinfeldU R * (drinfeldW k H R * antipode k (drinfeldU R)) * drinfeldU R :=
    congrArg (fun z => drinfeldU R * z * drinfeldU R) h1
  calc
    drinfeldU R * antipode k (drinfeldU R)
        = drinfeldU R * antipode k (drinfeldU R) * (drinfeldW k H R * drinfeldU R) := by
          rw [drinfeldW_mul_drinfeldU hQT, mul_one]
    _ = drinfeldU R * (drinfeldW k H R * antipode k (drinfeldU R)) * drinfeldU R := by
          simpa [mul_assoc] using h2
    _ = (drinfeldU R * drinfeldW k H R) * antipode k (drinfeldU R) * drinfeldU R := by
          simp [mul_assoc]
    _ = antipode k (drinfeldU R) * drinfeldU R := by
          rw [drinfeldU_mul_drinfeldW hQT, one_mul]

private def psiR (k H : Type*) [CommRing k] [Ring H] [HopfAlgebra k H] :
    H ⊗[k] H →ₗ[k] H :=
  TensorProduct.lift
    { toFun := fun a =>
        { toFun := fun b => antipode k (antipode k a) * b
          map_add' := fun b₁ b₂ => by simp [mul_add]
          map_smul' := fun r b => by simp }
      map_add' := fun a₁ a₂ => by ext b; simp [add_mul]
      map_smul' := fun r a => by ext b; simp }

@[simp]
private lemma psiR_tmul (a b : H) : psiR k H (a ⊗ₜ[k] b) = antipode k (antipode k a) * b := rfl

private lemma psiR_R_eq_antipode_drinfeldW {R : H ⊗[k] H} (hQT : IsQuasitriangular k H R) :
    psiR k H R = antipode k (drinfeldW k H R) := by
  have h : ∀ X : H ⊗[k] H,
      antipode k (LinearMap.mul' k H (S₂ k H (R₂₁ k H (S₁ k H X)))) =
        psiR k H (SS k H X) := fun X => by
    induction X using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [antipode_mul_antidistrib]
    | add x y hx hy => simp [map_add, hx, hy]
  rw [drinfeldW, h R, SS_R_eq_R hQT]

private def mulSand (k H : Type*) [CommRing k] [Ring H] [HopfAlgebra k H] (z : H) :
    H ⊗[k] H →ₗ[k] H :=
  TensorProduct.lift
    { toFun := fun a =>
        { toFun := fun b => antipode k b * z * antipode k a
          map_add' := fun b₁ b₂ => by simp [add_mul]
          map_smul' := fun r b => by simp }
      map_add' := fun a₁ a₂ => by ext b; simp [mul_add]
      map_smul' := fun r a => by ext b; simp }

@[simp]
private lemma mulSand_tmul (z a b : H) :
    mulSand k H z (a ⊗ₜ[k] b) = antipode k b * z * antipode k a := rfl

private lemma antipode_sq_drinfeldW {R : H ⊗[k] H} (hQT : IsQuasitriangular k H R) :
    antipode k (antipode k (drinfeldW k H R)) = drinfeldW k H R := by
  have h1 : antipode k (antipode k (drinfeldU R)) *
      antipode k (antipode k (drinfeldW k H R)) = 1 := by
    rw [← antipode_mul_antidistrib, ← antipode_mul_antidistrib, drinfeldU_mul_drinfeldW hQT,
      antipode_one, antipode_one]
  rw [antipode_sq_drinfeldU hQT] at h1
  calc
    antipode k (antipode k (drinfeldW k H R))
        = (drinfeldW k H R * drinfeldU R) * antipode k (antipode k (drinfeldW k H R)) := by
          rw [drinfeldW_mul_drinfeldU hQT, one_mul]
    _ = drinfeldW k H R * (drinfeldU R * antipode k (antipode k (drinfeldW k H R))) := by
          simp [mul_assoc]
    _ = drinfeldW k H R := by rw [h1, mul_one]

private lemma isUnit_R₂₁_mul_R {R : H ⊗[k] H} (hQT : IsQuasitriangular k H R) :
    IsUnit (R₂₁ k H R * R) :=
  (hQT.isUnit_R.map (Algebra.TensorProduct.comm k H H).toRingHom).mul hQT.isUnit_R

private lemma phi_Qinv_eq {R : H ⊗[k] H} (hQT : IsQuasitriangular k H R) :
    phi k H ((isUnit_R₂₁_mul_R hQT).unit⁻¹ : (H ⊗[k] H)ˣ).val *
        (drinfeldU R * antipode k (drinfeldU R)) =
      1 := by
  let Rinv := (hQT.isUnit_R.unit⁻¹ : (H ⊗[k] H)ˣ).val
  have hRRinv : R * Rinv = 1 := hQT.isUnit_R.mul_val_inv
  have hRinv_eq : S₁ k H R = Rinv := S₁_R_eq_inv hQT
  let Qinv := ((isUnit_R₂₁_mul_R hQT).unit⁻¹ : (H ⊗[k] H)ˣ).val
  have hQinv : Qinv = Rinv * R₂₁ k H Rinv := by
    have hmul : (R₂₁ k H R * R) * (Rinv * R₂₁ k H Rinv) = 1 := by
      calc
        (R₂₁ k H R * R) * (Rinv * R₂₁ k H Rinv)
            = R₂₁ k H R * ((R * Rinv) * R₂₁ k H Rinv) := by simp [mul_assoc]
        _ = R₂₁ k H R * R₂₁ k H Rinv := by rw [hRRinv, one_mul]
        _ = R₂₁ k H (R * Rinv) := (R₂₁_mul R Rinv).symm
        _ = 1 := by rw [hRRinv, R₂₁_one]
    have hspec : (R₂₁ k H R * R) * Qinv = 1 := (isUnit_R₂₁_mul_R hQT).mul_val_inv
    exact (isUnit_R₂₁_mul_R hQT).mul_left_cancel (hspec.trans hmul.symm)
  have hphi : ∀ X Y : H ⊗[k] H,
      phi k H (S₁ k H X * R₂₁ k H (S₁ k H Y)) = mulSand k H (psiR k H X) Y := by
    intro X Y
    let B : H ⊗[k] H →ₗ[k] H ⊗[k] H →ₗ[k] H :=
      { toFun := fun x =>
          phi k H ∘ₗ LinearMap.mulLeft k (S₁ k H x) ∘ₗ
            (Algebra.TensorProduct.comm k H H).toLinearMap ∘ₗ S₁ k H
        map_add' := fun x₁ x₂ => by ext y; simp [add_mul]
        map_smul' := fun r x => by ext y; simp }
    have hB : B =
        { toFun := fun x => mulSand k H (psiR k H x)
          map_add' := fun x₁ x₂ => by ext y; simp [mul_add, add_mul]
          map_smul' := fun r x => by ext y; simp } := by
      ext a₁ b₁ a₂ b₂
      simp [B, Algebra.TensorProduct.tmul_mul_tmul, antipode_mul_antidistrib, mul_assoc]
    exact congrArg (fun f => f X Y) hB
  have hmulSand : ∀ Y : H ⊗[k] H,
      mulSand k H (antipode k (drinfeldW k H R)) Y =
        antipode k (psiR k H Y) * antipode k (drinfeldW k H R) := fun Y => by
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      have ha : antipode k (drinfeldW k H R) * antipode k a =
          antipode k (antipode k (antipode k a)) * antipode k (drinfeldW k H R) := by
        have hmw := congrArg (antipode k) (mul_drinfeldW_eq hQT a)
        simpa [antipode_mul_antidistrib] using hmw
      calc
        mulSand k H (antipode k (drinfeldW k H R)) (a ⊗ₜ[k] b)
            = antipode k b * (antipode k (drinfeldW k H R) * antipode k a) := by
              simp [mul_assoc]
        _ = (antipode k b * antipode k (antipode k (antipode k a))) *
              antipode k (drinfeldW k H R) := by
            rw [ha, mul_assoc]
        _ = antipode k (psiR k H (a ⊗ₜ[k] b)) * antipode k (drinfeldW k H R) := by
            simp [antipode_mul_antidistrib]
    | add y₁ y₂ hy₁ hy₂ => simp [map_add, add_mul, hy₁, hy₂]
  have hphiQinv : phi k H Qinv = drinfeldW k H R * antipode k (drinfeldW k H R) := by
    rw [hQinv, ← hRinv_eq, hphi R R, psiR_R_eq_antipode_drinfeldW hQT,
      hmulSand R, psiR_R_eq_antipode_drinfeldW hQT, antipode_sq_drinfeldW hQT]
  rw [show ((isUnit_R₂₁_mul_R hQT).unit⁻¹ : (H ⊗[k] H)ˣ).val = Qinv from rfl, hphiQinv,
    drinfeldU_comm_antipode hQT]
  calc
    (drinfeldW k H R * antipode k (drinfeldW k H R)) *
        (antipode k (drinfeldU R) * drinfeldU R)
        = drinfeldW k H R *
            (antipode k (drinfeldW k H R) * antipode k (drinfeldU R)) *
            drinfeldU R := by
          simp [mul_assoc]
    _ = drinfeldW k H R * antipode k (drinfeldU R * drinfeldW k H R) * drinfeldU R := by
          rw [antipode_mul_antidistrib]
    _ = drinfeldW k H R * drinfeldU R := by
          rw [drinfeldU_mul_drinfeldW hQT, antipode_one, mul_one]
    _ = 1 := drinfeldW_mul_drinfeldU hQT

private lemma phi_mul_v_tmul_v (X : H ⊗[k] H) (v : H) :
    phi k H (X * (v ⊗ₜ[k] v)) = antipode k v * phi k H X * v := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp [Algebra.TensorProduct.tmul_mul_tmul, antipode_mul_antidistrib, mul_assoc]
  | add x y hx hy => simp [add_mul, mul_add, map_add, hx, hy]

end Helpers

theorem main_impl :
    ∀ (k : Type u) (H : Type v) [CommRing k] [Ring H] [HopfAlgebra k H]
      (R : H ⊗[k] H) (hQT : IsQuasitriangular k H R)
      (v : H), (∀ h : H, v * h = h * v) →
      ((Ax1 R v ∧ Ax2 hQT v) → Ax4 (k := k) v) ∧
      ((Ax2 hQT v ∧ Ax3 (k := k) v ∧ Ax4 (k := k) v) → Ax1 R v) := by
  intro k H _ _ _ R hQT v hv_central
  let Qinv := (((hQT.isUnit_R.map (Algebra.TensorProduct.comm k H H).toRingHom).mul
    hQT.isUnit_R).unit⁻¹ : (H ⊗[k] H)ˣ).val
  have hQQinv : (R₂₁ k H R * R) * Qinv = 1 :=
    ((hQT.isUnit_R.map (Algebra.TensorProduct.comm k H H).toRingHom).mul hQT.isUnit_R).mul_val_inv
  have hphiQinv_u : phi k H Qinv * (drinfeldU R * antipode k (drinfeldU R)) = 1 :=
    phi_Qinv_eq hQT
  have hkey_of_ax2 : Ax2 hQT v →
      counit (R := k) v • (1 : H) = antipode k v * phi k H Qinv * v := by
    intro h2
    change comul (R := k) v = Qinv * (v ⊗ₜ[k] v) at h2
    have hp := congrArg (phi k H) h2
    have hlhs : phi k H (comul (R := k) v) = counit (R := k) v • (1 : H) := by
      change LinearMap.mul' k H ((antipode k).rTensor H (comul (R := k) v)) = _
      rw [mul_antipode_rTensor_comul_apply (R := k) v, Algebra.algebraMap_eq_smul_one]
    rw [hlhs, phi_mul_v_tmul_v Qinv v] at hp
    exact hp
  have hepsL_Qinv : epsL k H Qinv = 1 := by
    have he : epsL k H (R₂₁ k H R * R) * epsL k H Qinv = 1 := by
      rw [← map_mul, hQQinv, map_one]
    rw [map_mul, epsL_R₂₁_eq_one hQT, epsL_R_eq_one hQT, mul_one, one_mul] at he
    exact he
  constructor
  · rintro ⟨h1, h2⟩
    have hv_smul : v = counit (R := k) v • v := by
      change comul (R := k) v = Qinv * (v ⊗ₜ[k] v) at h2
      have he := congrArg (epsL k H) h2
      rw [epsL_comul, map_mul, hepsL_Qinv, one_mul, epsL_tmul] at he
      exact he
    have hv_rinv : v * (phi k H Qinv * v) = 1 := by
      calc
        v * (phi k H Qinv * v) = (v * phi k H Qinv) * v := by rw [mul_assoc]
        _ = (phi k H Qinv * v) * v := by rw [hv_central (phi k H Qinv)]
        _ = phi k H Qinv * (v ^ 2) := by rw [mul_assoc, sq]
        _ = phi k H Qinv * (drinfeldU R * antipode k (drinfeldU R)) := by rw [h1]
        _ = 1 := hphiQinv_u
    have hcounit : counit (R := k) v • (1 : H) = 1 := by
      calc
        counit (R := k) v • (1 : H) = counit (R := k) v • (v * (phi k H Qinv * v)) := by
          rw [hv_rinv]
        _ = (counit (R := k) v • v) * (phi k H Qinv * v) := by rw [smul_mul_assoc]
        _ = v * (phi k H Qinv * v) := by rw [← hv_smul]
        _ = 1 := hv_rinv
    have hkey : (1 : H) = antipode k v * phi k H Qinv * v := by
      rw [← hcounit]
      exact hkey_of_ax2 h2
    calc
      antipode k v = antipode k v * 1 := (mul_one _).symm
      _ = antipode k v * (phi k H Qinv * (drinfeldU R * antipode k (drinfeldU R))) := by
          rw [hphiQinv_u]
      _ = antipode k v * (phi k H Qinv * (v ^ 2)) := by rw [h1]
      _ = (antipode k v * phi k H Qinv * v) * v := by simp [sq, mul_assoc]
      _ = 1 * v := by rw [← hkey]
      _ = v := one_mul v
  · rintro ⟨h2, h3, h4⟩
    have hkey : (1 : H) = v ^ 2 * phi k H Qinv := by
      have hk := hkey_of_ax2 h2
      rw [h3, one_smul, h4] at hk
      calc
        (1 : H) = v * phi k H Qinv * v := hk
        _ = v * (phi k H Qinv * v) := mul_assoc _ _ _
        _ = v * (v * phi k H Qinv) := by rw [hv_central (phi k H Qinv)]
        _ = v ^ 2 * phi k H Qinv := by rw [← mul_assoc, ← sq]
    calc
      v ^ 2 = v ^ 2 * 1 := (mul_one _).symm
      _ = v ^ 2 * (phi k H Qinv * (drinfeldU R * antipode k (drinfeldU R))) := by
          rw [hphiQinv_u]
      _ = (v ^ 2 * phi k H Qinv) * (drinfeldU R * antipode k (drinfeldU R)) := by
          rw [mul_assoc]
      _ = drinfeldU R * antipode k (drinfeldU R) := by rw [← hkey, one_mul]

end OMA.P_mo_391455

theorem OMA.solution : type_of% @OMA.S_mo_391455.main :=
  OMA.P_mo_391455.main_impl
