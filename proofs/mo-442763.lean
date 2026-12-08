import OMAStatements.S_mo_442763
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.GroupTheory.Solvable
import Mathlib.RingTheory.FinitePresentation
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Polynomial.Basic

namespace MO442763Proof

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite OMA.S_mo_442763
open scoped TensorProduct

/-! ### Section 1: General infrastructure for `AffineAlgGroup`, `Over specC`, Nullstellensatz -/

section General

lemma mulPoint_apply (G : AffineAlgGroup) {R : Type} [CommRing R] [Algebra ℂ R]
    (g₁ g₂ : G.Point R) (a : G.Coord) :
    G.mulPoint g₁ g₂ a =
      Algebra.TensorProduct.lift g₁ g₂ (fun _ _ => Commute.all _ _)
        (Coalgebra.comul (R := ℂ) a) :=
  rfl

lemma onePoint_apply (G : AffineAlgGroup) (R : Type) [CommRing R] [Algebra ℂ R] (a : G.Coord) :
    G.onePoint R a = algebraMap ℂ R (Coalgebra.counit (R := ℂ) a) :=
  rfl

lemma mulPoint_assoc (G : AffineAlgGroup) {R : Type} [CommRing R] [Algebra ℂ R]
    (g₁ g₂ g₃ : G.Point R) :
    G.mulPoint (G.mulPoint g₁ g₂) g₃ = G.mulPoint g₁ (G.mulPoint g₂ g₃) := by
  ext a
  let F₁ : (G.Coord ⊗[ℂ] G.Coord) ⊗[ℂ] G.Coord →ₗ[ℂ] R :=
    (Algebra.TensorProduct.lift
      (Algebra.TensorProduct.lift g₁ g₂ (fun _ _ => Commute.all _ _))
      g₃ (fun _ _ => Commute.all _ _)).toLinearMap
  let F₂ : G.Coord ⊗[ℂ] (G.Coord ⊗[ℂ] G.Coord) →ₗ[ℂ] R :=
    (Algebra.TensorProduct.lift g₁
      (Algebra.TensorProduct.lift g₂ g₃ (fun _ _ => Commute.all _ _))
      (fun _ _ => Commute.all _ _)).toLinearMap
  have hFeq : F₂.comp (TensorProduct.assoc ℂ G.Coord G.Coord G.Coord).toLinearMap = F₁ :=
    TensorProduct.ext_threefold fun x y w => by
      change g₁ x * (g₂ y * g₃ w) = g₁ x * g₂ y * g₃ w; rw [mul_assoc]
  have hF : ∀ z, F₂ (TensorProduct.assoc ℂ G.Coord G.Coord G.Coord z) = F₁ z :=
    fun z => LinearMap.congr_fun hFeq z
  have h1 : G.mulPoint (G.mulPoint g₁ g₂) g₃ a =
      F₁ ((Coalgebra.comul (R := ℂ)).rTensor G.Coord (Coalgebra.comul (R := ℂ) a)) := by
    rw [mulPoint_apply]
    induction Coalgebra.comul (R := ℂ) a using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [F₁, mulPoint_apply]
    | add u v hu hv => simp [map_add, hu, hv]
  have h2 : G.mulPoint g₁ (G.mulPoint g₂ g₃) a =
      F₂ ((Coalgebra.comul (R := ℂ)).lTensor G.Coord (Coalgebra.comul (R := ℂ) a)) := by
    rw [mulPoint_apply]
    induction Coalgebra.comul (R := ℂ) a using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [F₂, mulPoint_apply]
    | add u v hu hv => simp [map_add, hu, hv]
  rw [h1, h2, ← Coalgebra.coassoc_apply, hF]

lemma onePoint_mulPoint (G : AffineAlgGroup) {R : Type} [CommRing R] [Algebra ℂ R]
    (g : G.Point R) :
    G.mulPoint (G.onePoint R) g = g := by
  ext a
  let F : ℂ ⊗[ℂ] G.Coord →ₗ[ℂ] R :=
    (Algebra.TensorProduct.lift (Algebra.ofId ℂ R) g (fun _ _ => Commute.all _ _)).toLinearMap
  have hFeq : F = g.toLinearMap.comp (TensorProduct.lid ℂ G.Coord).toLinearMap :=
    TensorProduct.ext' fun c x => by
      change algebraMap ℂ R c * g x = g (c • x); rw [map_smul, Algebra.smul_def]
  have hF : ∀ z, F z = g (TensorProduct.lid ℂ G.Coord z) :=
    fun z => LinearMap.congr_fun hFeq z
  have h1 : G.mulPoint (G.onePoint R) g a =
      F ((Coalgebra.counit (R := ℂ)).rTensor G.Coord (Coalgebra.comul (R := ℂ) a)) := by
    rw [mulPoint_apply]
    induction Coalgebra.comul (R := ℂ) a using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [F, onePoint_apply]
    | add u v hu hv => simp [map_add, hu, hv]
  rw [h1, hF, Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul]

lemma mulPoint_onePoint (G : AffineAlgGroup) {R : Type} [CommRing R] [Algebra ℂ R]
    (g : G.Point R) :
    G.mulPoint g (G.onePoint R) = g := by
  ext a
  let F : G.Coord ⊗[ℂ] ℂ →ₗ[ℂ] R :=
    (Algebra.TensorProduct.lift g (Algebra.ofId ℂ R) (fun _ _ => Commute.all _ _)).toLinearMap
  have hFeq : F = g.toLinearMap.comp (TensorProduct.rid ℂ G.Coord).toLinearMap :=
    TensorProduct.ext' fun x c => by
      change g x * algebraMap ℂ R c = g (c • x); rw [map_smul, Algebra.smul_def, mul_comm]
  have hF : ∀ z, F z = g (TensorProduct.rid ℂ G.Coord z) :=
    fun z => LinearMap.congr_fun hFeq z
  have h1 : G.mulPoint g (G.onePoint R) a =
      F ((Coalgebra.counit (R := ℂ)).lTensor G.Coord (Coalgebra.comul (R := ℂ) a)) := by
    rw [mulPoint_apply]
    induction Coalgebra.comul (R := ℂ) a using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [F, onePoint_apply]
    | add u v hu hv => simp [map_add, hu, hv]
  rw [h1, hF, Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul]

lemma exists_invPoint (G : AffineAlgGroup) {R : Type} [CommRing R] [Algebra ℂ R]
    (g : G.Point R) :
    ∃ g' : G.Point R, G.mulPoint g' g = G.onePoint R ∧ G.mulPoint g g' = G.onePoint R := by
  let S : G.Coord →ₗ[ℂ] G.Coord := HopfAlgebra.antipode (R := ℂ) (A := G.Coord)
  let m : G.Coord ⊗[ℂ] G.Coord →ₗ[ℂ] G.Coord := LinearMap.mul' ℂ G.Coord
  have hSl : ∀ a : G.Coord,
      m (S.rTensor G.Coord (Coalgebra.comul (R := ℂ) a)) =
        algebraMap ℂ G.Coord (Coalgebra.counit (R := ℂ) a) := fun a =>
    LinearMap.congr_fun (HopfAlgebra.mul_antipode_rTensor_comul (R := ℂ) (A := G.Coord)) a
  have hSr : ∀ a : G.Coord,
      m (S.lTensor G.Coord (Coalgebra.comul (R := ℂ) a)) =
        algebraMap ℂ G.Coord (Coalgebra.counit (R := ℂ) a) := fun a =>
    LinearMap.congr_fun (HopfAlgebra.mul_antipode_lTensor_comul (R := ℂ) (A := G.Coord)) a
  let SAlg : G.Coord →ₐ[ℂ] G.Coord :=
    AlgHom.ofLinearMap S (HopfAlgebra.antipode_one (R := ℂ) (A := G.Coord))
      (fun a b => by rw [HopfAlgebra.antipode_mul_antidistrib, mul_comm])
  refine ⟨g.comp SAlg, ?_, ?_⟩
  · ext a
    have h1 : G.mulPoint (g.comp SAlg) g a =
        g (m (S.rTensor G.Coord (Coalgebra.comul (R := ℂ) a))) := by
      rw [mulPoint_apply]
      induction Coalgebra.comul (R := ℂ) a using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => simp [m, SAlg]
      | add u v hu hv => simp [map_add, hu, hv]
    rw [h1, hSl, AlgHom.commutes, onePoint_apply]
  · ext a
    have h1 : G.mulPoint g (g.comp SAlg) a =
        g (m (S.lTensor G.Coord (Coalgebra.comul (R := ℂ) a))) := by
      rw [mulPoint_apply]
      induction Coalgebra.comul (R := ℂ) a using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => simp [m, SAlg]
      | add u v hu hv => simp [map_add, hu, hv]
    rw [h1, hSr, AlgHom.commutes, onePoint_apply]

noncomputable def invPoint (G : AffineAlgGroup) {R : Type} [CommRing R] [Algebra ℂ R]
    (g : G.Point R) : G.Point R :=
  Classical.choose (exists_invPoint G g)

lemma invPoint_mulPoint (G : AffineAlgGroup) {R : Type} [CommRing R] [Algebra ℂ R]
    (g : G.Point R) : G.mulPoint (invPoint G g) g = G.onePoint R :=
  (Classical.choose_spec (exists_invPoint G g)).1

lemma mulPoint_invPoint (G : AffineAlgGroup) {R : Type} [CommRing R] [Algebra ℂ R]
    (g : G.Point R) : G.mulPoint g (invPoint G g) = G.onePoint R :=
  (Classical.choose_spec (exists_invPoint G g)).2

lemma mapPoint_one {G₁ G₂ : AffineAlgGroup} (φ : BialgHom ℂ G₂.Coord G₁.Coord)
    (R : Type) [CommRing R] [Algebra ℂ R] :
    mapPoint φ R (G₁.onePoint R) = G₂.onePoint R := by
  ext a
  simp [mapPoint, onePoint_apply]

lemma mapPoint_mul {G₁ G₂ : AffineAlgGroup} (φ : BialgHom ℂ G₂.Coord G₁.Coord)
    (R : Type) [CommRing R] [Algebra ℂ R] (g₁ g₂ : G₁.Point R) :
    mapPoint φ R (G₁.mulPoint g₁ g₂) = G₂.mulPoint (mapPoint φ R g₁) (mapPoint φ R g₂) := by
  ext a
  have hco : Coalgebra.comul (R := ℂ) (φ a) =
      TensorProduct.map φ.toLinearMap φ.toLinearMap (Coalgebra.comul (R := ℂ) a) :=
    (LinearMap.congr_fun φ.map_comp_comul a).symm
  change Algebra.TensorProduct.lift g₁ g₂ (fun _ _ => Commute.all _ _)
      (Coalgebra.comul (R := ℂ) (φ a)) =
    Algebra.TensorProduct.lift (g₁.comp φ.toAlgHom) (g₂.comp φ.toAlgHom)
      (fun _ _ => Commute.all _ _) (Coalgebra.comul (R := ℂ) a)
  rw [hco]
  induction Coalgebra.comul (R := ℂ) a using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => rfl
  | add u v hu hv => simp only [map_add, hu, hv]

lemma mapPoint_comp_mul {G : AffineAlgGroup} {R S : Type}
    [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    (ψ : R →ₐ[ℂ] S) (g₁ g₂ : G.Point R) :
    ψ.comp (G.mulPoint g₁ g₂) = G.mulPoint (ψ.comp g₁) (ψ.comp g₂) := by
  ext a
  change ψ (Algebra.TensorProduct.lift g₁ g₂ (fun _ _ => Commute.all _ _)
      (Coalgebra.comul (R := ℂ) a)) =
    Algebra.TensorProduct.lift (ψ.comp g₁) (ψ.comp g₂) (fun _ _ => Commute.all _ _)
      (Coalgebra.comul (R := ℂ) a)
  induction Coalgebra.comul (R := ℂ) a using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add u v hu hv => simp [map_add, hu, hv]

structure PtGrp (G : AffineAlgGroup) (R : Type) [CommRing R] [Algebra ℂ R] where
  val : G.Point R

noncomputable instance instGroupPtGrp (G : AffineAlgGroup) (R : Type) [CommRing R] [Algebra ℂ R] :
    Group (PtGrp G R) where
  mul x y := ⟨G.mulPoint x.val y.val⟩
  one := ⟨G.onePoint R⟩
  inv x := ⟨invPoint G x.val⟩
  mul_assoc x y z := congrArg PtGrp.mk (mulPoint_assoc G x.val y.val z.val)
  one_mul x := congrArg PtGrp.mk (onePoint_mulPoint G x.val)
  mul_one x := congrArg PtGrp.mk (mulPoint_onePoint G x.val)
  inv_mul_cancel x := congrArg PtGrp.mk (invPoint_mulPoint G x.val)

def ptGrpHom {G₁ G₂ : AffineAlgGroup} (φ : BialgHom ℂ G₂.Coord G₁.Coord)
    (R : Type) [CommRing R] [Algebra ℂ R] : PtGrp G₁ R →* PtGrp G₂ R where
  toFun x := ⟨mapPoint φ R x.val⟩
  map_one' := congrArg PtGrp.mk (mapPoint_one φ R)
  map_mul' x y := congrArg PtGrp.mk (mapPoint_mul φ R x.val y.val)

lemma mulPoint_comm_of_isCommutative {G : AffineAlgGroup} (hG : G.IsCommutative)
    {R : Type} [CommRing R] [Algebra ℂ R] (g₁ g₂ : G.Point R) :
    G.mulPoint g₁ g₂ = G.mulPoint g₂ g₁ := by
  ext a
  change Algebra.TensorProduct.lift g₁ g₂ (fun _ _ => Commute.all _ _)
      (Coalgebra.comul (R := ℂ) a) =
    Algebra.TensorProduct.lift g₂ g₁ (fun _ _ => Commute.all _ _)
      (Coalgebra.comul (R := ℂ) a)
  conv_lhs => rw [← hG a]
  induction Coalgebra.comul (R := ℂ) a using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [mul_comm]
  | add u v hu hv => simp [map_add, hu, hv]

lemma isSolvable_ptGrp {G : AffineAlgGroup} (hG : OMA.S_mo_442763.IsSolvable G) :
    Group.IsSolvable (PtGrp G ℂ) := by
  induction hG with
  | trivial G htriv =>
    have : Subsingleton (PtGrp G ℂ) := ⟨fun x y => congrArg PtGrp.mk <| AlgHom.ext fun a => by
      obtain ⟨c, rfl⟩ := htriv a; rw [x.val.commutes, y.val.commutes]⟩
    exact inferInstance
  | @ext G N Q p _ hQcomm _ hker _ ih =>
    have : Group.IsSolvable (PtGrp N.grp ℂ) := ih
    have : Group.IsSolvable (PtGrp Q ℂ) := Group.isSolvable_of_comm fun x y =>
      congrArg PtGrp.mk (mulPoint_comm_of_isCommutative hQcomm x.val y.val)
    exact Group.isSolvable_of_ker_le_range (ptGrpHom N.res ℂ) (ptGrpHom p ℂ) fun g hg => by
      obtain ⟨n, hn⟩ := (hker ℂ g.val).mp (congrArg PtGrp.val hg)
      exact ⟨⟨n⟩, congrArg PtGrp.mk hn⟩

lemma eq_zero_of_forall_algHom_complex {A : Type} [CommRing A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] [IsReduced A] (a : A)
    (ha : ∀ φ : A →ₐ[ℂ] ℂ, φ a = 0) : a = 0 := by
  have hJ : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := ℂ)
  have hmem : a ∈ (⊥ : Ideal A).jacobson := by
    rw [Ideal.mem_jacobson_bot]
    intro x
    by_contra hnu
    have hne : Ideal.span ({a * x + 1} : Set A) ≠ ⊤ := fun htop =>
      hnu (by have h := Ideal.span_singleton_eq_top.mp htop; exact add_comm (1 : A) (a * x) ▸ h)
    obtain ⟨m, hm, hxm⟩ := Ideal.exists_le_maximal (Ideal.span ({a * x + 1} : Set A)) hne
    let _ : Field (A ⧸ m) := Ideal.Quotient.field m
    have : Algebra.FiniteType ℂ (A ⧸ m) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ m) Ideal.Quotient.mk_surjective
    have : Module.Finite ℂ (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing ℂ (A ⧸ m)
    have : Algebra.IsIntegral ℂ (A ⧸ m) := Algebra.IsIntegral.of_finite ℂ (A ⧸ m)
    have hsurj : Function.Surjective (algebraMap ℂ (A ⧸ m)) := fun y => by
      have hy : IsIntegral ℂ y := Algebra.IsIntegral.isIntegral y
      obtain ⟨c, hc⟩ := IsAlgClosed.exists_root (minpoly ℂ y)
        (ne_of_gt (minpoly.degree_pos hy))
      have hdiv : Polynomial.X - Polynomial.C c ∣ minpoly ℂ y :=
        Polynomial.dvd_iff_isRoot.mpr hc
      have hxc : Irreducible (Polynomial.X - Polynomial.C c) := Polynomial.irreducible_X_sub_C c
      have hassoc : Associated (Polynomial.X - Polynomial.C c) (minpoly ℂ y) :=
        hxc.associated_of_dvd (minpoly.irreducible hy) hdiv
      obtain ⟨u, hu⟩ := hassoc
      have h0 := minpoly.aeval ℂ y
      rw [← hu, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at h0
      have hu0 : Polynomial.aeval y (u : Polynomial ℂ) ≠ 0 := fun hz => by
        have h1 := congrArg (Polynomial.aeval y) u.mul_inv
        rw [map_mul, hz, zero_mul, map_one] at h1
        exact one_ne_zero h1.symm
      exact ⟨c, (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hu0)).symm⟩
    let e : ℂ ≃ₐ[ℂ] (A ⧸ m) :=
      AlgEquiv.ofBijective (Algebra.ofId ℂ (A ⧸ m)) ⟨RingHom.injective _, hsurj⟩
    let φ : A →ₐ[ℂ] ℂ := e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ m)
    have h1 : Ideal.Quotient.mk m (a * x + 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (hxm (Ideal.subset_span rfl))
    have h2 : φ (a * x + 1) = 0 := by simp [φ, Ideal.Quotient.mkₐ_eq_mk, h1]
    rw [map_add, map_mul, map_one, ha φ, zero_mul, zero_add] at h2
    exact one_ne_zero h2
  have hrad : (⊥ : Ideal A).IsRadical := fun _ ⟨_, hk⟩ =>
    Ideal.mem_bot.mpr (eq_zero_of_pow_eq_zero (Ideal.mem_bot.mp hk))
  rw [hJ.out hrad, Ideal.mem_bot] at hmem
  exact hmem

lemma isTrivial_of_points_trivial (G : AffineAlgGroup)
    (h : ∀ g : G.Point ℂ, g = G.onePoint ℂ) : G.IsTrivial := fun a => by
  refine ⟨Coalgebra.counit (R := ℂ) a, ?_⟩
  symm
  rw [← sub_eq_zero]
  apply eq_zero_of_forall_algHom_complex
  intro g
  rw [map_sub, h g, onePoint_apply, AlgHom.commutes, sub_self]

noncomputable def restrictComodule {G₁ G₂ : AffineAlgGroup}
    (φ : BialgHom ℂ G₂.Coord G₁.Coord) {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : RightComodule G₂ V) : RightComodule G₁ V where
  coact := (φ.toLinearMap.lTensor V).comp ρ.coact
  counit_coact v := by
    have h1 : (Coalgebra.counit (R := ℂ) (A := G₁.Coord)).lTensor V
        (φ.toLinearMap.lTensor V (ρ.coact v)) =
        (Coalgebra.counit (R := ℂ) (A := G₂.Coord)).lTensor V (ρ.coact v) := by
      induction ρ.coact v using TensorProduct.induction_on with
      | zero => simp
      | tmul w a =>
        simp only [LinearMap.lTensor_tmul]
        exact congrArg (w ⊗ₜ[ℂ] ·) (LinearMap.congr_fun φ.counit_comp a)
      | add p q hp hq => simp only [map_add, hp, hq]
    rw [LinearMap.comp_apply, h1, ρ.counit_coact v]
  coassoc v := by
    have lhs_eq :
        TensorProduct.assoc ℂ V G₁.Coord G₁.Coord
          (((φ.toLinearMap.lTensor V).comp ρ.coact).rTensor G₁.Coord
            (φ.toLinearMap.lTensor V (ρ.coact v))) =
        (TensorProduct.map φ.toLinearMap φ.toLinearMap).lTensor V
          (TensorProduct.assoc ℂ V G₂.Coord G₂.Coord
            (ρ.coact.rTensor G₂.Coord (ρ.coact v))) := by
      induction ρ.coact v using TensorProduct.induction_on with
      | zero => simp
      | tmul w a =>
        simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, LinearMap.comp_apply]
        induction ρ.coact w using TensorProduct.induction_on with
        | zero => simp
        | tmul u b => rfl
        | add p q hp hq =>
          rw [map_add, TensorProduct.add_tmul, map_add, TensorProduct.add_tmul,
            map_add, map_add, hp, hq]
      | add p q hp hq => simp only [map_add, hp, hq]
    rw [LinearMap.comp_apply, lhs_eq, ρ.coassoc v]
    induction ρ.coact v using TensorProduct.induction_on with
    | zero => simp
    | tmul w a =>
      simp only [LinearMap.lTensor_tmul]
      exact congrArg (w ⊗ₜ[ℂ] ·) (LinearMap.congr_fun φ.map_comp_comul a)
    | add p q hp hq => simp only [map_add, hp, hq]

noncomputable def comoduleAct {G : AffineAlgGroup} {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : RightComodule G V) (g : G.Point ℂ) (v : V) : V :=
  TensorProduct.rid ℂ V (g.toLinearMap.lTensor V (ρ.coact v))

lemma comoduleAct_eq_of_fixed {G : AffineAlgGroup} {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : RightComodule G V) {v : V} (hv : ρ.coact v = v ⊗ₜ[ℂ] 1) (g : G.Point ℂ) :
    comoduleAct ρ g v = v := by
  simp [comoduleAct, hv]

lemma comoduleAct_restrict {G₁ G₂ : AffineAlgGroup} (φ : BialgHom ℂ G₂.Coord G₁.Coord)
    {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : RightComodule G₂ V)
    (g : G₁.Point ℂ) (v : V) :
    comoduleAct (restrictComodule φ ρ) g v = comoduleAct ρ (mapPoint φ ℂ g) v := by
  unfold comoduleAct restrictComodule
  simp only [LinearMap.comp_apply]
  congr 1
  induction ρ.coact v using TensorProduct.induction_on with
  | zero => simp
  | tmul w a => rfl
  | add p q hp hq => simp only [map_add, hp, hq]

noncomputable def algHomToOverSpec {A : Type} [CommRing A] [Algebra ℂ A] {S : Over specC}
    (φ : A →ₐ[ℂ] overAlg S) : S ⟶ overSpec A :=
  Over.homMk
    (ΓSpec.adjunction.homEquiv S.left (op (CommRingCat.of A))
      (CommRingCat.ofHom φ.toRingHom).op)
    (by
      have hcomm : CommRingCat.ofHom (algebraMap ℂ A) ≫ CommRingCat.ofHom φ.toRingHom =
          (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ S.hom.appTop := by
        ext c; exact φ.commutes c
      apply (ΓSpec.adjunction.homEquiv S.left (op (CommRingCat.of ℂ))).symm.injective
      apply Opposite.unop_injective
      change (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫
        (_ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ A))).appTop =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ S.hom.appTop
      have h2 := ΓSpecIso_inv_ΓSpec_adjunction_homEquiv
        (X := S.left) (B := CommRingCat.of A) (CommRingCat.ofHom φ.toRingHom)
      rw [Scheme.Hom.comp_appTop, ← Category.assoc,
        ← Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap ℂ A)),
        Category.assoc]
      exact (congrArg (CommRingCat.ofHom (algebraMap ℂ A) ≫ ·) h2).trans hcomm)

lemma overSpecToAlgHom_algHomToOverSpec {A : Type} [CommRing A] [Algebra ℂ A] {S : Over specC}
    (φ : A →ₐ[ℂ] overAlg S) :
    overSpecToAlgHom (algHomToOverSpec φ) = φ := by
  ext a
  exact ConcreteCategory.congr_hom
    (ΓSpecIso_inv_ΓSpec_adjunction_homEquiv (CommRingCat.ofHom φ.toRingHom)) a

lemma algHomToOverSpec_overSpecToAlgHom {A : Type} [CommRing A] [Algebra ℂ A] {S : Over specC}
    (x : S ⟶ overSpec A) :
    algHomToOverSpec (overSpecToAlgHom x) = x := by
  apply Over.OverMorphism.ext
  apply (ΓSpec.adjunction.homEquiv S.left (op (CommRingCat.of A))).symm.injective
  apply Opposite.unop_injective
  exact ΓSpecIso_inv_ΓSpec_adjunction_homEquiv _

lemma overSpecToAlgHom_injective {A : Type} [CommRing A] [Algebra ℂ A] {S : Over specC} :
    Function.Injective (overSpecToAlgHom (A := A) (S := S)) := fun x y h => by
  rw [← algHomToOverSpec_overSpecToAlgHom x, ← algHomToOverSpec_overSpecToAlgHom y, h]

lemma overSpecToAlgHom_comp_left {A : Type} [CommRing A] [Algebra ℂ A] {S' S : Over specC}
    (u : S' ⟶ S) (x : S ⟶ overSpec A) :
    overSpecToAlgHom (u ≫ x) = (overAlgMap u).comp (overSpecToAlgHom x) := by
  ext a; rfl

noncomputable def overSpecMap {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (ψ : A →ₐ[ℂ] B) : overSpec B ⟶ overSpec A :=
  Over.homMk (Spec.map (CommRingCat.ofHom ψ.toRingHom)) (by
    change Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ B))
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2; ext c; exact ψ.commutes c)

lemma overSpecToAlgHom_comp_map {A B : Type} [CommRing A] [Algebra ℂ A]
    [CommRing B] [Algebra ℂ B] (ψ : A →ₐ[ℂ] B) {S : Over specC} (x : S ⟶ overSpec B) :
    overSpecToAlgHom (x ≫ overSpecMap ψ) = (overSpecToAlgHom x).comp ψ := by
  ext a
  have hnat := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom ψ.toRingHom)
  have h1 : (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
      (x ≫ overSpecMap ψ).left.appTop =
      CommRingCat.ofHom ψ.toRingHom ≫
        (Scheme.ΓSpecIso (CommRingCat.of B)).inv ≫ x.left.appTop := by
    change (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
      (x.left ≫ (overSpecMap ψ).left).appTop = _
    rw [Scheme.Hom.comp_appTop]
    exact (Category.assoc (Scheme.ΓSpecIso (CommRingCat.of A)).inv
      (Spec.map (CommRingCat.ofHom ψ.toRingHom)).appTop x.left.appTop).symm.trans
      ((congrArg (· ≫ x.left.appTop) hnat.symm).trans (Category.assoc _ _ _))
  exact ConcreteCategory.congr_hom h1 a

noncomputable def mkLeftMulAction {G : AffineAlgGroup} (H : ClosedSubgroup G) :
    SchemeLeftAction H.grp G.over where
  act _ k x := algHomToOverSpec (G.mulPoint (H.incl _ k) (overSpecToAlgHom x))
  one_act S x := by
    apply overSpecToAlgHom_injective
    rw [overSpecToAlgHom_algHomToOverSpec]
    change G.mulPoint (mapPoint H.res (overAlg S) (H.grp.onePoint (overAlg S)))
      (overSpecToAlgHom x) = overSpecToAlgHom x
    rw [mapPoint_one, onePoint_mulPoint]
  mul_act S k₁ k₂ x := by
    apply overSpecToAlgHom_injective
    rw [overSpecToAlgHom_algHomToOverSpec, overSpecToAlgHom_algHomToOverSpec,
      overSpecToAlgHom_algHomToOverSpec]
    change G.mulPoint (mapPoint H.res (overAlg S) (H.grp.mulPoint k₁ k₂)) _ = _
    rw [mapPoint_mul, mulPoint_assoc]; rfl
  natural {S' S} u k x := by
    apply overSpecToAlgHom_injective
    change overSpecToAlgHom (u ≫ algHomToOverSpec _) = overSpecToAlgHom (algHomToOverSpec _)
    have hux : overSpecToAlgHom (A := G.Coord) (u ≫ x) =
        (overAlgMap u).comp (overSpecToAlgHom (A := G.Coord) x) :=
      overSpecToAlgHom_comp_left (A := G.Coord) u x
    rw [overSpecToAlgHom_comp_left, overSpecToAlgHom_algHomToOverSpec,
      overSpecToAlgHom_algHomToOverSpec, mapPoint_comp_mul]
    exact congrArg (G.mulPoint ((overAlgMap u).comp (H.incl (overAlg S) k))) hux.symm

lemma isLeftMulAction_mk {G : AffineAlgGroup} (H : ClosedSubgroup G) :
    IsLeftMulAction H (mkLeftMulAction H) := fun _ _ _ =>
  overSpecToAlgHom_algHomToOverSpec _

end General

/-! ### Section 2: Hopf algebra builder on polynomial quotients and integral domain lemmas -/

noncomputable abbrev mkHopfOfAlgHom {Q : Type} [CommRing Q] [Algebra ℂ Q]
    (Δ : Q →ₐ[ℂ] Q ⊗[ℂ] Q) (ε : Q →ₐ[ℂ] ℂ) (S : Q →ₐ[ℂ] Q)
    (hcoassoc : ∀ q : Q,
      TensorProduct.assoc ℂ Q Q Q (Algebra.TensorProduct.map Δ (AlgHom.id ℂ Q) (Δ q)) =
        Algebra.TensorProduct.map (AlgHom.id ℂ Q) Δ (Δ q))
    (hcounit_l : ∀ q : Q,
      Algebra.TensorProduct.lift ((Algebra.ofId ℂ Q).comp ε) (AlgHom.id ℂ Q)
        (fun _ _ => Commute.all _ _) (Δ q) = q)
    (hcounit_r : ∀ q : Q,
      Algebra.TensorProduct.lift (AlgHom.id ℂ Q) ((Algebra.ofId ℂ Q).comp ε)
        (fun _ _ => Commute.all _ _) (Δ q) = q)
    (hant_l : ∀ q : Q,
      Algebra.TensorProduct.lift S (AlgHom.id ℂ Q) (fun _ _ => Commute.all _ _) (Δ q) =
        algebraMap ℂ Q (ε q))
    (hant_r : ∀ q : Q,
      Algebra.TensorProduct.lift (AlgHom.id ℂ Q) S (fun _ _ => Commute.all _ _) (Δ q) =
        algebraMap ℂ Q (ε q)) :
    HopfAlgebra ℂ Q := by
  letI : Coalgebra ℂ Q :=
    { comul := Δ.toLinearMap
      counit := ε.toLinearMap
      coassoc := LinearMap.ext hcoassoc
      rTensor_counit_comp_comul := LinearMap.ext fun q => by
        change ε.toLinearMap.rTensor Q (Δ q) = (1 : ℂ) ⊗ₜ[ℂ] q
        apply (TensorProduct.lid ℂ Q).injective
        rw [TensorProduct.lid_tmul, one_smul]
        have hl : ∀ z : Q ⊗[ℂ] Q, TensorProduct.lid ℂ Q (ε.toLinearMap.rTensor Q z) =
            Algebra.TensorProduct.lift ((Algebra.ofId ℂ Q).comp ε) (AlgHom.id ℂ Q)
              (fun _ _ => Commute.all _ _) z := fun z => by
          induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul x y =>
          change ε x • y = algebraMap ℂ Q (ε x) * y; rw [Algebra.smul_def]
        | add u v hu hv => simp [map_add, hu, hv]
        exact (hl (Δ q)).trans (hcounit_l q)
      lTensor_counit_comp_comul := LinearMap.ext fun q => by
        change ε.toLinearMap.lTensor Q (Δ q) = q ⊗ₜ[ℂ] (1 : ℂ)
        apply (TensorProduct.rid ℂ Q).injective
        rw [TensorProduct.rid_tmul, one_smul]
        have hr : ∀ z : Q ⊗[ℂ] Q, TensorProduct.rid ℂ Q (ε.toLinearMap.lTensor Q z) =
            Algebra.TensorProduct.lift (AlgHom.id ℂ Q) ((Algebra.ofId ℂ Q).comp ε)
              (fun _ _ => Commute.all _ _) z := fun z => by
          induction z using TensorProduct.induction_on with
          | zero => simp
          | tmul x y =>
            change ε y • x = x * algebraMap ℂ Q (ε y); rw [Algebra.smul_def, mul_comm]
          | add u v hu hv => simp [map_add, hu, hv]
        exact (hr (Δ q)).trans (hcounit_r q) }
  letI : Bialgebra ℂ Q :=
    Bialgebra.mk' ℂ Q (map_one ε) (fun {a b} => map_mul ε a b)
      (map_one Δ) (fun {a b} => map_mul Δ a b)
  exact HopfAlgebra.ofAlgHom S (AlgHom.ext hant_l) (AlgHom.ext hant_r)

lemma quot_algHom_ext {ι Q T : Type} [CommRing Q] [Algebra ℂ Q] [CommRing T] [Algebra ℂ T]
    (mk : MvPolynomial ι ℂ →ₐ[ℂ] Q) (hsurj : Function.Surjective mk)
    (F₁ F₂ : Q →ₐ[ℂ] T)
    (h : ∀ i : ι, F₁ (mk (MvPolynomial.X i)) = F₂ (mk (MvPolynomial.X i))) :
    ∀ q : Q, F₁ q = F₂ q := by
  have heq : F₁.comp mk = F₂.comp mk := MvPolynomial.algHom_ext h
  intro q; obtain ⟨p, rfl⟩ := hsurj q; exact AlgHom.congr_fun heq p

lemma algAssoc_tmul {Q : Type} [CommRing Q] [Algebra ℂ Q] (x y z : Q) :
    (Algebra.TensorProduct.assoc ℂ ℂ ℂ Q Q Q).toAlgHom ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z) =
      x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] z) := rfl

lemma aeval_det_rel {ι A : Type} [CommRing A] [Algebra ℂ A] (f : ι → A) (i0 i1 i2 i3 : ι)
    (h : f i0 * f i3 - f i1 * f i2 = 1) :
    MvPolynomial.aeval f
      (MvPolynomial.X i0 * MvPolynomial.X i3 - MvPolynomial.X i1 * MvPolynomial.X i2 - 1 :
        MvPolynomial ι ℂ) = 0 := by
  rw [map_sub, map_sub, map_mul, map_mul, map_one, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
    MvPolynomial.aeval_X, MvPolynomial.aeval_X, h, sub_self]

lemma aeval_unit_rel {ι A : Type} [CommRing A] [Algebra ℂ A] (f : ι → A) (i0 i1 : ι)
    (h : f i0 * f i1 = 1) :
    MvPolynomial.aeval f (MvPolynomial.X i0 * MvPolynomial.X i1 - 1 : MvPolynomial ι ℂ) = 0 := by
  rw [map_sub, map_mul, map_one, MvPolynomial.aeval_X, MvPolynomial.aeval_X, h, sub_self]

lemma eval₂_det_rel {ι R A : Type} [CommRing R] [CommRing A] (φ : R →+* A) (f : ι → A)
    (i0 i1 i2 i3 : ι) (h : f i0 * f i3 - f i1 * f i2 = 1) :
    MvPolynomial.eval₂Hom φ f
      (MvPolynomial.X i0 * MvPolynomial.X i3 - MvPolynomial.X i1 * MvPolynomial.X i2 - 1 :
        MvPolynomial ι R) = 0 := by
  rw [map_sub, map_sub, map_mul, map_mul, map_one, MvPolynomial.eval₂Hom_X',
    MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X', h, sub_self]

lemma eval₂_unit_rel {ι R A : Type} [CommRing R] [CommRing A] (φ : R →+* A) (f : ι → A)
    (i0 i1 : ι) (h : f i0 * f i1 = 1) :
    MvPolynomial.eval₂Hom φ f
      (MvPolynomial.X i0 * MvPolynomial.X i1 - 1 : MvPolynomial ι R) = 0 := by
  rw [map_sub, map_mul, map_one, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X', h, sub_self]

lemma lift_rel_le {ι A : Type} [CommRing A] [Algebra ℂ A]
    (rels : Set (MvPolynomial ι ℂ)) (f : ι → A)
    (h : ∀ r ∈ rels, MvPolynomial.aeval f r = 0) :
    Ideal.span rels ≤ RingHom.ker (MvPolynomial.aeval f).toRingHom :=
  Ideal.span_le.mpr h

noncomputable abbrev mkHopfOnGen {ι Q : Type} [CommRing Q] [Algebra ℂ Q]
    (mk : MvPolynomial ι ℂ →ₐ[ℂ] Q) (hsurj : Function.Surjective mk)
    (Δ : Q →ₐ[ℂ] Q ⊗[ℂ] Q) (ε : Q →ₐ[ℂ] ℂ) (S : Q →ₐ[ℂ] Q)
    (hco : ∀ i : ι,
      (Algebra.TensorProduct.assoc ℂ ℂ ℂ Q Q Q).toAlgHom
        (Algebra.TensorProduct.map Δ (AlgHom.id ℂ Q) (Δ (mk (MvPolynomial.X i)))) =
        Algebra.TensorProduct.map (AlgHom.id ℂ Q) Δ (Δ (mk (MvPolynomial.X i))))
    (hcl : ∀ i : ι,
      Algebra.TensorProduct.lift ((Algebra.ofId ℂ Q).comp ε) (AlgHom.id ℂ Q)
        (fun _ _ => Commute.all _ _) (Δ (mk (MvPolynomial.X i))) = mk (MvPolynomial.X i))
    (hcr : ∀ i : ι,
      Algebra.TensorProduct.lift (AlgHom.id ℂ Q) ((Algebra.ofId ℂ Q).comp ε)
        (fun _ _ => Commute.all _ _) (Δ (mk (MvPolynomial.X i))) = mk (MvPolynomial.X i))
    (hal : ∀ i : ι,
      Algebra.TensorProduct.lift S (AlgHom.id ℂ Q) (fun _ _ => Commute.all _ _)
        (Δ (mk (MvPolynomial.X i))) = algebraMap ℂ Q (ε (mk (MvPolynomial.X i))))
    (har : ∀ i : ι,
      Algebra.TensorProduct.lift (AlgHom.id ℂ Q) S (fun _ _ => Commute.all _ _)
        (Δ (mk (MvPolynomial.X i))) = algebraMap ℂ Q (ε (mk (MvPolynomial.X i)))) :
    HopfAlgebra ℂ Q :=
  mkHopfOfAlgHom Δ ε S
    (quot_algHom_ext mk hsurj
      ((Algebra.TensorProduct.assoc ℂ ℂ ℂ Q Q Q).toAlgHom.comp
        ((Algebra.TensorProduct.map Δ (AlgHom.id ℂ Q)).comp Δ))
      ((Algebra.TensorProduct.map (AlgHom.id ℂ Q) Δ).comp Δ) hco)
    (quot_algHom_ext mk hsurj
      ((Algebra.TensorProduct.lift ((Algebra.ofId ℂ Q).comp ε) (AlgHom.id ℂ Q)
        (fun _ _ => Commute.all _ _)).comp Δ) (AlgHom.id ℂ Q) hcl)
    (quot_algHom_ext mk hsurj
      ((Algebra.TensorProduct.lift (AlgHom.id ℂ Q) ((Algebra.ofId ℂ Q).comp ε)
        (fun _ _ => Commute.all _ _)).comp Δ) (AlgHom.id ℂ Q) hcr)
    (quot_algHom_ext mk hsurj
      ((Algebra.TensorProduct.lift S (AlgHom.id ℂ Q)
        (fun _ _ => Commute.all _ _)).comp Δ) ((Algebra.ofId ℂ Q).comp ε) hal)
    (quot_algHom_ext mk hsurj
      ((Algebra.TensorProduct.lift (AlgHom.id ℂ Q) S
        (fun _ _ => Commute.all _ _)).comp Δ) ((Algebra.ofId ℂ Q).comp ε) har)

noncomputable def mkBialgHomOnGen {ι Q B : Type}
    [CommRing Q] [Bialgebra ℂ Q] [CommRing B] [Bialgebra ℂ B]
    (mk : MvPolynomial ι ℂ →ₐ[ℂ] Q) (hsurj : Function.Surjective mk)
    (φ : Q →ₐ[ℂ] B)
    (hd : ∀ i : ι,
      Coalgebra.comul (R := ℂ) (φ (mk (MvPolynomial.X i))) =
        Algebra.TensorProduct.map φ φ (Coalgebra.comul (R := ℂ) (mk (MvPolynomial.X i))))
    (he : ∀ i : ι,
      Coalgebra.counit (R := ℂ) (φ (mk (MvPolynomial.X i))) =
        Coalgebra.counit (R := ℂ) (mk (MvPolynomial.X i))) :
    BialgHom ℂ Q B where
  toFun := φ
  map_one' := map_one φ
  map_mul' := map_mul φ
  map_add' := map_add φ
  map_smul' := map_smul φ
  counit_comp := LinearMap.ext <|
    quot_algHom_ext mk hsurj ((Bialgebra.counitAlgHom ℂ B).comp φ)
      (Bialgebra.counitAlgHom ℂ Q) he
  map_comp_comul := LinearMap.ext fun q =>
    (quot_algHom_ext mk hsurj ((Bialgebra.comulAlgHom ℂ B).comp φ)
      ((Algebra.TensorProduct.map φ φ).comp (Bialgebra.comulAlgHom ℂ Q)) hd q).symm

noncomputable def quotLift {ι A : Type} [CommRing A] [Algebra ℂ A]
    (I : Ideal (MvPolynomial ι ℂ)) (f : ι → A)
    (hf : I ≤ RingHom.ker (MvPolynomial.aeval f).toRingHom) :
    (MvPolynomial ι ℂ ⧸ I) →ₐ[ℂ] A :=
  Ideal.Quotient.liftₐ I (MvPolynomial.aeval f) (fun _ ha => hf ha)

lemma mkBialgHomOnGen_surj {ι κ Q B : Type}
    [CommRing Q] [Bialgebra ℂ Q] [CommRing B] [Bialgebra ℂ B]
    (mkQ : MvPolynomial ι ℂ →ₐ[ℂ] Q) (hsurjQ : Function.Surjective mkQ)
    (mkB : MvPolynomial κ ℂ →ₐ[ℂ] B) (hsurjB : Function.Surjective mkB)
    (φ : Q →ₐ[ℂ] B) (hd) (he)
    (idx : κ → ι) (hidx : ∀ k : κ, φ (mkQ (MvPolynomial.X (idx k))) = mkB (MvPolynomial.X k)) :
    Function.Surjective (mkBialgHomOnGen mkQ hsurjQ φ hd he) := fun b => by
  obtain ⟨p, rfl⟩ := hsurjB b
  let lp : MvPolynomial κ ℂ →ₐ[ℂ] MvPolynomial ι ℂ :=
    MvPolynomial.aeval (fun k => MvPolynomial.X (idx k))
  have heq : (φ.comp mkQ).comp lp = mkB := MvPolynomial.algHom_ext fun k => by
    simp only [AlgHom.comp_apply, lp, MvPolynomial.aeval_X]; exact hidx k
  exact ⟨mkQ (lp p), AlgHom.congr_fun heq p⟩

lemma quotLift_mk {ι A : Type} [CommRing A] [Algebra ℂ A]
    (I : Ideal (MvPolynomial ι ℂ)) (f : ι → A)
    (hf : I ≤ RingHom.ker (MvPolynomial.aeval f).toRingHom) (i : ι) :
    quotLift I f hf (Ideal.Quotient.mkₐ ℂ I (MvPolynomial.X i)) = f i :=
  MvPolynomial.aeval_X f i

lemma quotLift_mk' {ι A : Type} [CommRing A] [Algebra ℂ A]
    (I : Ideal (MvPolynomial ι ℂ)) (f : ι → A)
    (hf : I ≤ RingHom.ker (MvPolynomial.aeval f).toRingHom) (i : ι) :
    quotLift I f hf (Ideal.Quotient.mk I (MvPolynomial.X i)) = f i :=
  MvPolynomial.aeval_X f i

lemma isDomain_laurent_quot (D : Type) [CommRing D] [IsDomain D] :
    IsDomain (MvPolynomial (Fin 2) D ⧸
      Ideal.span ({MvPolynomial.X 0 * MvPolynomial.X 1 - 1} :
        Set (MvPolynomial (Fin 2) D))) := by
  let I : Ideal (MvPolynomial (Fin 2) D) :=
    Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1 - 1}
  have hsub : Submonoid.powers (Polynomial.X : Polynomial D) ≤ nonZeroDivisors (Polynomial D) :=
    Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero Polynomial.X_ne_zero)
  have : IsDomain (Localization.Away (Polynomial.X : Polynomial D)) :=
    IsLocalization.isDomain_localization (M := Submonoid.powers (Polynomial.X : Polynomial D)) hsub
  let xL : Localization.Away (Polynomial.X : Polynomial D) :=
    algebraMap (Polynomial D) _ Polynomial.X
  let xLinv : Localization.Away (Polynomial.X : Polynomial D) :=
    IsLocalization.Away.invSelf (Polynomial.X : Polynomial D)
  have hxx : xL * xLinv = 1 := IsLocalization.Away.mul_invSelf (Polynomial.X : Polynomial D)
  let ev : MvPolynomial (Fin 2) D →ₐ[D] Localization.Away (Polynomial.X : Polynomial D) :=
    MvPolynomial.aeval ![xL, xLinv]
  have hker : I ≤ RingHom.ker ev.toRingHom := by
    rw [Ideal.span_le]; rintro _ rfl; change ev _ = 0; simp [ev, hxx]
  let ψ := Ideal.Quotient.liftₐ I ev (fun _ ha => hker ha)
  let tQ := Ideal.Quotient.mk I (MvPolynomial.X 0)
  let tiQ := Ideal.Quotient.mk I (MvPolynomial.X 1)
  have htt : tQ * tiQ = 1 :=
    sub_eq_zero.mp (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl))
  have hred : ∀ q, ∃ (n : ℕ) (p : Polynomial D), tQ ^ n * q = Polynomial.aeval tQ p := by
    intro q; obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
    induction f using MvPolynomial.induction_on with
    | C c => exact ⟨0, Polynomial.C c, by
        rw [pow_zero, one_mul, Polynomial.aeval_C]; rfl⟩
    | add f₁ f₂ hf₁ hf₂ =>
      obtain ⟨n₁, p₁, h₁⟩ := hf₁; obtain ⟨n₂, p₂, h₂⟩ := hf₂
      refine ⟨n₁ + n₂, Polynomial.X ^ n₂ * p₁ + Polynomial.X ^ n₁ * p₂, ?_⟩
      simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, ← h₁, ← h₂]; ring
    | mul_X f i hf =>
      obtain ⟨n, p, h⟩ := hf; fin_cases i
      · refine ⟨n, p * Polynomial.X, ?_⟩
        simp only [Fin.zero_eta, map_mul, Polynomial.aeval_X, ← h]
        change tQ ^ n * (Ideal.Quotient.mk I f * tQ) = _; ring
      · refine ⟨n + 1, p, ?_⟩
        change tQ ^ (n + 1) * (Ideal.Quotient.mk I f * tiQ) = _
        calc tQ ^ (n + 1) * (Ideal.Quotient.mk I f * tiQ)
            = (tQ ^ n * Ideal.Quotient.mk I f) * (tQ * tiQ) := by ring
          _ = Polynomial.aeval tQ p := by rw [htt, mul_one, h]
  have hpeq : ∀ p : Polynomial D, ψ (Polynomial.aeval tQ p) =
      algebraMap (Polynomial D) (Localization.Away (Polynomial.X : Polynomial D)) p := fun p => by
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add]
    | monomial k c =>
      rw [Polynomial.aeval_monomial, map_mul, map_pow, ← Polynomial.C_mul_X_pow_eq_monomial,
        map_mul, map_pow]
      rw [show ψ tQ = xL from MvPolynomial.aeval_X _ 0, ψ.commutes c]; rfl
  have hinj : Function.Injective ψ := by
    rw [RingHom.injective_iff_ker_eq_bot, Submodule.eq_bot_iff]
    intro q hq
    obtain ⟨n, p, hp⟩ := hred q
    have hψ : ψ (Polynomial.aeval tQ p) = 0 := by
      rw [← hp, map_mul]; have hq0 : ψ q = 0 := hq; rw [hq0, mul_zero]
    rw [hpeq p] at hψ
    have hp0 : p = 0 :=
        IsLocalization.injective (Localization.Away (Polynomial.X : Polynomial D)) hsub (hψ.trans
        (map_zero _).symm)
    rw [hp0, map_zero] at hp
    calc q = (tQ * tiQ) ^ n * q := by rw [htt, one_pow, one_mul]
      _ = tiQ ^ n * (tQ ^ n * q) := by ring
      _ = 0 := by rw [hp, mul_zero]
  have : Nontrivial (MvPolynomial (Fin 2) D ⧸ I) :=
    ⟨⟨1, 0, fun h => one_ne_zero (α := Localization.Away (Polynomial.X : Polynomial D))
      (by rw [← map_one ψ, ← map_zero ψ, h])⟩⟩
  exact Function.Injective.isDomain ψ.toRingHom hinj

noncomputable def sl2OverLocHom (D : Type) [CommRing D] :
    (MvPolynomial (Fin 4) D ⧸
      Ideal.span ({MvPolynomial.X 0 * MvPolynomial.X 3 -
        MvPolynomial.X 1 * MvPolynomial.X 2 - 1} : Set (MvPolynomial (Fin 4) D))) →ₐ[D]
    Localization.Away (MvPolynomial.X 2 : MvPolynomial (Fin 3) D) := by
  let bL : Localization.Away (MvPolynomial.X 2 : MvPolynomial (Fin 3) D) :=
    algebraMap (MvPolynomial (Fin 3) D) _ (MvPolynomial.X 0)
  let cL : Localization.Away (MvPolynomial.X 2 : MvPolynomial (Fin 3) D) :=
    algebraMap (MvPolynomial (Fin 3) D) _ (MvPolynomial.X 1)
  let dL : Localization.Away (MvPolynomial.X 2 : MvPolynomial (Fin 3) D) :=
    algebraMap (MvPolynomial (Fin 3) D) _ (MvPolynomial.X 2)
  let diL : Localization.Away (MvPolynomial.X 2 : MvPolynomial (Fin 3) D) :=
    IsLocalization.Away.invSelf (MvPolynomial.X 2 : MvPolynomial (Fin 3) D)
  have hdd : dL * diL = 1 :=
    IsLocalization.Away.mul_invSelf (MvPolynomial.X 2 : MvPolynomial (Fin 3) D)
  let ev : MvPolynomial (Fin 4) D →ₐ[D]
      Localization.Away (MvPolynomial.X 2 : MvPolynomial (Fin 3) D) :=
    MvPolynomial.aeval ![(1 + bL * cL) * diL, bL, cL, dL]
  have hle : Ideal.span ({MvPolynomial.X 0 * MvPolynomial.X 3 -
      MvPolynomial.X 1 * MvPolynomial.X 2 - 1} : Set (MvPolynomial (Fin 4) D)) ≤
      RingHom.ker ev.toRingHom := by
    rw [Ideal.span_le]
    rintro _ rfl
    change ev (MvPolynomial.X 0 * MvPolynomial.X 3 - MvPolynomial.X 1 * MvPolynomial.X 2 - 1) = 0
    simp only [ev, map_sub, map_mul, map_one, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (1 + bL * cL) * hdd
  exact Ideal.Quotient.liftₐ _ ev (fun _ hx => hle hx)

lemma sl2OverLocHom_injective (D : Type) [CommRing D] [IsDomain D] :
    Function.Injective (sl2OverLocHom D) := by
  let rel : MvPolynomial (Fin 4) D :=
    MvPolynomial.X 0 * MvPolynomial.X 3 - MvPolynomial.X 1 * MvPolynomial.X 2 - 1
  let I : Ideal (MvPolynomial (Fin 4) D) := Ideal.span {rel}
  have hd3_sub : Submonoid.powers (MvPolynomial.X 2 : MvPolynomial (Fin 3) D) ≤
      nonZeroDivisors (MvPolynomial (Fin 3) D) :=
    Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero (MvPolynomial.X_ne_zero 2))
  let aQ := Ideal.Quotient.mk I (MvPolynomial.X 0)
  let bQ := Ideal.Quotient.mk I (MvPolynomial.X 1)
  let cQ := Ideal.Quotient.mk I (MvPolynomial.X 2)
  let dQ := Ideal.Quotient.mk I (MvPolynomial.X 3)
  have had : dQ * aQ = 1 + bQ * cQ := by
    have h0 : aQ * dQ - bQ * cQ - 1 = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    linear_combination h0
  have hd_nzd : ∀ q, dQ * q = 0 → q = 0 := by
    intro q hq
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hq)
    let toP : MvPolynomial (Fin 4) D →ₐ[D] Polynomial (MvPolynomial (Fin 3) D) :=
      MvPolynomial.aeval ![Polynomial.C (MvPolynomial.X 0), Polynomial.C (MvPolynomial.X 1),
        Polynomial.C (MvPolynomial.X 2), Polynomial.X]
    let baseHom : MvPolynomial (Fin 3) D →ₐ[D] MvPolynomial (Fin 4) D :=
      MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2]
    let fromP : Polynomial (MvPolynomial (Fin 3) D) →ₐ[D] MvPolynomial (Fin 4) D :=
      { toRingHom := Polynomial.eval₂RingHom baseHom.toRingHom (MvPolynomial.X 3)
        commutes' := fun c => by simp [baseHom] }
    have hft : fromP.comp toP = AlgHom.id D _ :=
      MvPolynomial.algHom_ext fun i => by fin_cases i <;> simp [fromP, toP, baseHom]
    have hgP : Polynomial.X * toP f =
        (Polynomial.C (MvPolynomial.X 0) * Polynomial.X -
          Polynomial.C (MvPolynomial.X 1 * MvPolynomial.X 2 + 1)) * toP g := by
      have h := congrArg toP hg
      simp only [toP, rel, map_mul, map_sub, map_one, MvPolynomial.aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
      rw [map_add, map_mul, map_one]
      linear_combination h
    have hev0 : (MvPolynomial.X 1 * MvPolynomial.X 2 + 1 : MvPolynomial (Fin 3) D) *
        (toP g).eval 0 = 0 := by
      have := congrArg (Polynomial.eval 0) hgP
      simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub,
        Polynomial.eval_C, zero_mul, mul_zero, zero_sub] at this
      rw [neg_mul] at this
      exact neg_eq_zero.mp this.symm
    have hbc_ne : (MvPolynomial.X 1 * MvPolynomial.X 2 + 1 : MvPolynomial (Fin 3) D) ≠ 0 :=
      fun h => one_ne_zero (α := D) (by
        have := congrArg (MvPolynomial.eval (0 : Fin 3 → D)) h
        simp at this)
    have hcoeff0 : (toP g).coeff 0 = 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      exact (mul_eq_zero.mp hev0).resolve_left hbc_ne
    obtain ⟨g₁, hg₁⟩ := Polynomial.X_dvd_iff.mpr hcoeff0
    rw [hg₁] at hgP
    have hcancel : toP f =
        (Polynomial.C (MvPolynomial.X 0) * Polynomial.X -
          Polynomial.C (MvPolynomial.X 1 * MvPolynomial.X 2 + 1)) * g₁ :=
      mul_left_cancel₀ Polynomial.X_ne_zero (by linear_combination hgP)
    have hf_eq : f = rel * fromP g₁ := by
      have h1 := congrArg fromP hcancel
      have h2 : fromP (toP f) = f := AlgHom.congr_fun hft f
      rw [h2, map_mul] at h1
      refine h1.trans (congrArg (· * fromP g₁) ?_)
      have hfp : fromP (Polynomial.C (MvPolynomial.X 0) * Polynomial.X -
          Polynomial.C (MvPolynomial.X 1 * MvPolynomial.X 2 + 1)) =
          baseHom (MvPolynomial.X 0) * MvPolynomial.X 3 -
            baseHom (MvPolynomial.X 1 * MvPolynomial.X 2 + 1) := by
        change Polynomial.eval₂ baseHom.toRingHom (MvPolynomial.X 3) _ = _
        rw [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C,
          Polynomial.eval₂_X, Polynomial.eval₂_C]; rfl
      rw [hfp]
      simp only [baseHom, rel, map_add, map_mul, map_one, MvPolynomial.aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨fromP g₁, hf_eq⟩)
  let inc : MvPolynomial (Fin 3) D →ₐ[D] MvPolynomial (Fin 4) D ⧸ I :=
    MvPolynomial.aeval ![bQ, cQ, dQ]
  have hred : ∀ q, ∃ (n : ℕ) (p : MvPolynomial (Fin 3) D), dQ ^ n * q = inc p := by
    intro q; obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
    induction f using MvPolynomial.induction_on with
    | C c => exact ⟨0, MvPolynomial.C c, by rw [pow_zero, one_mul, MvPolynomial.aeval_C]; rfl⟩
    | add f₁ f₂ hf₁ hf₂ =>
      obtain ⟨n₁, p₁, h₁⟩ := hf₁; obtain ⟨n₂, p₂, h₂⟩ := hf₂
      refine ⟨n₁ + n₂, MvPolynomial.X 2 ^ n₂ * p₁ + MvPolynomial.X 2 ^ n₁ * p₂, ?_⟩
      have hx2 : inc (MvPolynomial.X 2) = dQ := MvPolynomial.aeval_X _ 2
      simp only [map_add, map_mul, map_pow, hx2, ← h₁, ← h₂]; ring
    | mul_X f i hf =>
      obtain ⟨n, p, h⟩ := hf; fin_cases i
      · refine ⟨n + 1, p * (1 + MvPolynomial.X 0 * MvPolynomial.X 1), ?_⟩
        change dQ ^ (n + 1) * (Ideal.Quotient.mk I f * aQ) = _
        calc dQ ^ (n + 1) * (Ideal.Quotient.mk I f * aQ)
            = (dQ ^ n * Ideal.Quotient.mk I f) * (dQ * aQ) := by ring
          _ = inc p * (1 + bQ * cQ) := by rw [h, had]
          _ = _ := by simp only [inc, map_mul, map_add, map_one, MvPolynomial.aeval_X]; rfl
      · refine ⟨n, p * MvPolynomial.X 0, ?_⟩
        change dQ ^ n * (Ideal.Quotient.mk I f * bQ) = _
        rw [show dQ ^ n * (Ideal.Quotient.mk I f * bQ) =
          (dQ ^ n * Ideal.Quotient.mk I f) * bQ by ring, h]; simp [inc]
      · refine ⟨n, p * MvPolynomial.X 1, ?_⟩
        change dQ ^ n * (Ideal.Quotient.mk I f * cQ) = _
        rw [show dQ ^ n * (Ideal.Quotient.mk I f * cQ) =
          (dQ ^ n * Ideal.Quotient.mk I f) * cQ by ring, h]; simp [inc]
      · refine ⟨n, p * MvPolynomial.X 2, ?_⟩
        change dQ ^ n * (Ideal.Quotient.mk I f * dQ) = _
        rw [show dQ ^ n * (Ideal.Quotient.mk I f * dQ) =
          (dQ ^ n * Ideal.Quotient.mk I f) * dQ by ring, h]; simp [inc]
  have hcomp : ∀ p : MvPolynomial (Fin 3) D,
      sl2OverLocHom D (inc p) = algebraMap (MvPolynomial (Fin 3) D) _ p := by
    let algLoc : MvPolynomial (Fin 3) D →ₐ[D]
        Localization.Away (MvPolynomial.X 2 : MvPolynomial (Fin 3) D) :=
      { toRingHom := algebraMap _ _, commutes' := fun _ => rfl }
    have heq : (sl2OverLocHom D).comp inc = algLoc :=
      MvPolynomial.algHom_ext fun i => by
        fin_cases i <;>
          (simp only [Fin.mk_zero, Fin.reduceFinMk, AlgHom.comp_apply, inc, MvPolynomial.aeval_X,
            Matrix.cons_val]; exact MvPolynomial.aeval_X _ _)
    exact fun p => AlgHom.congr_fun heq p
  rw [RingHom.injective_iff_ker_eq_bot, Submodule.eq_bot_iff]
  intro q hq
  obtain ⟨n, p, hp⟩ := hred q
  have h0 : algebraMap (MvPolynomial (Fin 3) D)
      (Localization.Away (MvPolynomial.X 2 : MvPolynomial (Fin 3) D)) p = 0 := by
    rw [← hcomp p, ← hp, map_mul]
    have hq' : sl2OverLocHom D q = 0 := hq; rw [hq', mul_zero]
  have hp0 : p = 0 :=
      IsLocalization.injective (Localization.Away (MvPolynomial.X 2 : MvPolynomial (Fin
      3) D)) hd3_sub (h0.trans (map_zero _).symm)
  rw [hp0, map_zero] at hp
  induction n with
  | zero => simpa using hp
  | succ k ih =>
    exact ih (hd_nzd _ (by rwa [show dQ * (dQ ^ k * q) = dQ ^ (k + 1) * q by ring]))

lemma isDomain_sl2_over (D : Type) [CommRing D] [IsDomain D] :
    IsDomain (MvPolynomial (Fin 4) D ⧸
      Ideal.span ({MvPolynomial.X 0 * MvPolynomial.X 3 -
        MvPolynomial.X 1 * MvPolynomial.X 2 - 1} : Set (MvPolynomial (Fin 4) D))) := by
  have hd3_sub : Submonoid.powers (MvPolynomial.X 2 : MvPolynomial (Fin 3) D) ≤
      nonZeroDivisors (MvPolynomial (Fin 3) D) :=
    Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero (MvPolynomial.X_ne_zero 2))
  have : IsDomain (Localization.Away (MvPolynomial.X 2 : MvPolynomial (Fin 3) D)) :=
    IsLocalization.isDomain_localization
      (M := Submonoid.powers (MvPolynomial.X 2 : MvPolynomial (Fin 3) D)) hd3_sub
  have : Nontrivial (MvPolynomial (Fin 4) D ⧸
      Ideal.span ({MvPolynomial.X 0 * MvPolynomial.X 3 -
        MvPolynomial.X 1 * MvPolynomial.X 2 - 1} : Set (MvPolynomial (Fin 4) D))) :=
    ⟨⟨1, 0, fun h => one_ne_zero
      (α := Localization.Away (MvPolynomial.X 2 : MvPolynomial (Fin 3) D))
      (by rw [← map_one (sl2OverLocHom D), ← map_zero (sl2OverLocHom D), h])⟩⟩
  exact Function.Injective.isDomain (sl2OverLocHom D).toRingHom (sl2OverLocHom_injective D)

lemma isDomain_of_injective_ringHom {A B : Type} [CommRing A] [CommRing B] [IsDomain B]
    (f : A →+* B) (hf : Function.Injective f) : IsDomain A := by
  have : Nontrivial A := ⟨⟨1, 0, fun h => one_ne_zero (α := B)
      (by rw [← map_one f, ← map_zero f, h])⟩⟩
  exact Function.Injective.isDomain f hf

/-! ### Section 3: Counterexample groups `G = SL₂ × SL₂`, `H_r = 𝔾_m`, `H_u = 𝔾_a²`, `H`, `B` -/

noncomputable def sl2Ideal : Ideal (MvPolynomial (Fin 4) ℂ) :=
  Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 3 - MvPolynomial.X 1 * MvPolynomial.X 2 - 1}

def SL2Coord : Type := MvPolynomial (Fin 4) ℂ ⧸ sl2Ideal
noncomputable local instance instCommRingSL2Coord : CommRing SL2Coord :=
  Ideal.Quotient.commRing sl2Ideal
noncomputable local instance instAlgebraSL2Coord : Algebra ℂ SL2Coord :=
  Ideal.Quotient.algebra ℂ

lemma isDomain_SL2Coord : IsDomain SL2Coord := isDomain_sl2_over ℂ

noncomputable def gRels : Set (MvPolynomial (Fin 8) ℂ) :=
  {MvPolynomial.X 0 * MvPolynomial.X 3 - MvPolynomial.X 1 * MvPolynomial.X 2 - 1,
   MvPolynomial.X 4 * MvPolynomial.X 7 - MvPolynomial.X 5 * MvPolynomial.X 6 - 1}

noncomputable def gIdeal : Ideal (MvPolynomial (Fin 8) ℂ) := Ideal.span gRels

abbrev GCoord : Type := MvPolynomial (Fin 8) ℂ ⧸ gIdeal

noncomputable def gMk : MvPolynomial (Fin 8) ℂ →ₐ[ℂ] GCoord := Ideal.Quotient.mkₐ ℂ gIdeal

noncomputable def gX (i : Fin 8) : GCoord := gMk (MvPolynomial.X i)

lemma g_det1 : gX 0 * gX 3 - gX 1 * gX 2 = 1 :=
  sub_eq_zero.mp (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inl rfl)))

lemma g_det2 : gX 4 * gX 7 - gX 5 * gX 6 = 1 :=
  sub_eq_zero.mp (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inr rfl)))

noncomputable def gRelOver : Ideal (MvPolynomial (Fin 4) SL2Coord) :=
  Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 3 - MvPolynomial.X 1 * MvPolynomial.X 2 - 1}

noncomputable def gIterVec : Fin 8 → (MvPolynomial (Fin 4) SL2Coord ⧸ gRelOver) :=
  let q2 : MvPolynomial (Fin 4) SL2Coord →+* _ := Ideal.Quotient.mk gRelOver
  let q1 : MvPolynomial (Fin 4) ℂ →+* SL2Coord := Ideal.Quotient.mk sl2Ideal
  let c2 : SL2Coord →+* _ := q2.comp MvPolynomial.C
  ![c2 (q1 (MvPolynomial.X 0)), c2 (q1 (MvPolynomial.X 1)),
    c2 (q1 (MvPolynomial.X 2)), c2 (q1 (MvPolynomial.X 3)),
    q2 (MvPolynomial.X 0), q2 (MvPolynomial.X 1),
    q2 (MvPolynomial.X 2), q2 (MvPolynomial.X 3)]

noncomputable def gToIter : GCoord →+* (MvPolynomial (Fin 4) SL2Coord ⧸ gRelOver) := by
  let q2 : MvPolynomial (Fin 4) SL2Coord →+* _ := Ideal.Quotient.mk gRelOver
  let q1 : MvPolynomial (Fin 4) ℂ →+* SL2Coord := Ideal.Quotient.mk sl2Ideal
  let c2 : SL2Coord →+* _ := q2.comp MvPolynomial.C
  let ev : MvPolynomial (Fin 8) ℂ →+* (MvPolynomial (Fin 4) SL2Coord ⧸ gRelOver) :=
    MvPolynomial.eval₂Hom (c2.comp (algebraMap ℂ SL2Coord)) gIterVec
  refine Ideal.Quotient.lift gIdeal ev (fun _ ha =>
    (Ideal.span_le (I := RingHom.ker ev)).mpr ?_ ha)
  rintro _ (rfl | rfl)
  · refine eval₂_det_rel _ gIterVec 0 1 2 3 ?_
    have h1 : q1 (MvPolynomial.X 0) * q1 (MvPolynomial.X 3) -
        q1 (MvPolynomial.X 1) * q1 (MvPolynomial.X 2) = 1 :=
      sub_eq_zero.mp (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl))
    dsimp only [gIterVec, Matrix.cons_val]
    rw [← map_mul, ← map_mul, ← map_sub, h1, map_one]
  · refine eval₂_det_rel _ gIterVec 4 5 6 7 ?_
    dsimp only [gIterVec, Matrix.cons_val]
    exact sub_eq_zero.mp (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl))

noncomputable def gSl2ToG : SL2Coord →ₐ[ℂ] GCoord :=
  quotLift sl2Ideal ![gX 0, gX 1, gX 2, gX 3] (lift_rel_le _ _ (by
    rintro _ rfl; exact aeval_det_rel _ 0 1 2 3 g_det1))

noncomputable def gFromIter : (MvPolynomial (Fin 4) SL2Coord ⧸ gRelOver) →+* GCoord :=
  Ideal.Quotient.lift gRelOver (MvPolynomial.eval₂Hom gSl2ToG.toRingHom ![gX 4, gX 5, gX 6, gX 7])
    (fun _ ha => (Ideal.span_le (I := RingHom.ker _)).mpr
      (by rintro _ rfl; exact eval₂_det_rel _ _ 0 1 2 3 g_det2) ha)

lemma gFromIter_gToIter : Function.LeftInverse gFromIter gToIter := by
  have hcomp : gFromIter.comp (gToIter.comp gMk.toRingHom) = gMk.toRingHom := by
    apply MvPolynomial.ringHom_ext'
    · ext c
      have hmk : gMk.toRingHom (MvPolynomial.C c) = algebraMap ℂ GCoord c := gMk.commutes c
      have h1 : gToIter (algebraMap ℂ GCoord c) =
          Ideal.Quotient.mk gRelOver (MvPolynomial.C (algebraMap ℂ SL2Coord c)) :=
        MvPolynomial.eval₂Hom_C _ gIterVec c
      have h2 : gFromIter (Ideal.Quotient.mk gRelOver (MvPolynomial.C (algebraMap ℂ SL2Coord c))) =
          gSl2ToG (algebraMap ℂ SL2Coord c) :=
        MvPolynomial.eval₂Hom_C gSl2ToG.toRingHom ![gX 4, gX 5, gX 6, gX 7] _
      change gFromIter (gToIter (gMk.toRingHom (MvPolynomial.C c))) =
        gMk.toRingHom (MvPolynomial.C c)
      rw [hmk, h1, h2, gSl2ToG.commutes]
    · intro i
      have hg : gToIter (gMk (MvPolynomial.X i)) = gIterVec i :=
        MvPolynomial.eval₂Hom_X' _ gIterVec i
      have h1 : ∀ k : Fin 4, gFromIter (Ideal.Quotient.mk gRelOver
          (MvPolynomial.C (Ideal.Quotient.mk sl2Ideal (MvPolynomial.X k)))) =
          (![gX 0, gX 1, gX 2, gX 3] : Fin 4 → GCoord) k := fun k =>
        (MvPolynomial.eval₂Hom_C gSl2ToG.toRingHom ![gX 4, gX 5, gX 6, gX 7] _).trans
          (MvPolynomial.aeval_X (![gX 0, gX 1, gX 2, gX 3]) k)
      have h2 : ∀ k : Fin 4, gFromIter (Ideal.Quotient.mk gRelOver (MvPolynomial.X k)) =
          (![gX 4, gX 5, gX 6, gX 7] : Fin 4 → GCoord) k :=
        MvPolynomial.eval₂Hom_X' gSl2ToG.toRingHom ![gX 4, gX 5, gX 6, gX 7]
      change gFromIter (gToIter (gMk (MvPolynomial.X i))) = gX i
      rw [hg]
      fin_cases i
      · exact h1 0
      · exact h1 1
      · exact h1 2
      · exact h1 3
      · exact h2 0
      · exact h2 1
      · exact h2 2
      · exact h2 3
  intro q; obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact RingHom.congr_fun hcomp p

local instance instIsDomainGCoord : IsDomain GCoord := by
  have : IsDomain SL2Coord := isDomain_SL2Coord
  have : IsDomain (MvPolynomial (Fin 4) SL2Coord ⧸ gRelOver) := isDomain_sl2_over SL2Coord
  exact isDomain_of_injective_ringHom gToIter gFromIter_gToIter.injective

noncomputable def gComulVec : Fin 8 → GCoord ⊗[ℂ] GCoord :=
  ![gX 0 ⊗ₜ gX 0 + gX 1 ⊗ₜ gX 2, gX 0 ⊗ₜ gX 1 + gX 1 ⊗ₜ gX 3,
    gX 2 ⊗ₜ gX 0 + gX 3 ⊗ₜ gX 2, gX 2 ⊗ₜ gX 1 + gX 3 ⊗ₜ gX 3,
    gX 4 ⊗ₜ gX 4 + gX 5 ⊗ₜ gX 6, gX 4 ⊗ₜ gX 5 + gX 5 ⊗ₜ gX 7,
    gX 6 ⊗ₜ gX 4 + gX 7 ⊗ₜ gX 6, gX 6 ⊗ₜ gX 5 + gX 7 ⊗ₜ gX 7]

def gCounitVec : Fin 8 → ℂ := ![1, 0, 0, 1, 1, 0, 0, 1]

noncomputable def gAntVec : Fin 8 → GCoord :=
  ![gX 3, -gX 1, -gX 2, gX 0, gX 7, -gX 5, -gX 6, gX 4]

lemma sl2_comul_det {A : Type} [CommRing A] [Algebra ℂ A]
    (a b c d : A) (h : a * d - b * c = 1) :
    (a ⊗ₜ[ℂ] a + b ⊗ₜ[ℂ] c) * (c ⊗ₜ[ℂ] b + d ⊗ₜ[ℂ] d) -
      (a ⊗ₜ[ℂ] b + b ⊗ₜ[ℂ] d) * (c ⊗ₜ[ℂ] a + d ⊗ₜ[ℂ] c) - 1 = 0 := by
  have h1 : (a ⊗ₜ[ℂ] a + b ⊗ₜ[ℂ] c) * (c ⊗ₜ[ℂ] b + d ⊗ₜ[ℂ] d) -
      (a ⊗ₜ[ℂ] b + b ⊗ₜ[ℂ] d) * (c ⊗ₜ[ℂ] a + d ⊗ₜ[ℂ] c) =
      (a * d - b * c) ⊗ₜ[ℂ] (a * d - b * c) := by
    simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
      TensorProduct.tmul_sub, TensorProduct.sub_tmul]
    have hcomm1 : (a * c) ⊗ₜ[ℂ] (a * b) = (a * c) ⊗ₜ[ℂ] (b * a) := by rw [mul_comm a b]
    have hcomm2 : (b * d) ⊗ₜ[ℂ] (c * d) = (b * d) ⊗ₜ[ℂ] (d * c) := by rw [mul_comm c d]
    have hcomm3 : (a * d) ⊗ₜ[ℂ] (b * c) = (a * d) ⊗ₜ[ℂ] (c * b) := by rw [mul_comm b c]
    have hcomm4 : (b * c) ⊗ₜ[ℂ] (a * d) = (b * c) ⊗ₜ[ℂ] (d * a) := by rw [mul_comm a d]
    have hcomm5 : (c * b) = b * c := mul_comm c b
    have hcomm6 : (d * a) = a * d := mul_comm d a
    simp only [hcomm1, hcomm2, hcomm3, hcomm4, hcomm5, hcomm6]
    abel
  rw [h1, h, Algebra.TensorProduct.one_def, sub_self]

noncomputable abbrev gHopf : HopfAlgebra ℂ GCoord := by
  let Δ : GCoord →ₐ[ℂ] GCoord ⊗[ℂ] GCoord := quotLift gIdeal gComulVec (lift_rel_le _ _ (by
    rintro _ (rfl | rfl)
    · exact aeval_det_rel gComulVec 0 1 2 3
        (sub_eq_zero.mp (sl2_comul_det (gX 0) (gX 1) (gX 2) (gX 3) g_det1))
    · exact aeval_det_rel gComulVec 4 5 6 7
        (sub_eq_zero.mp (sl2_comul_det (gX 4) (gX 5) (gX 6) (gX 7) g_det2))))
  let ε : GCoord →ₐ[ℂ] ℂ := quotLift gIdeal gCounitVec (lift_rel_le _ _ (by
    rintro _ (rfl | rfl) <;>
      (change MvPolynomial.aeval gCounitVec _ = 0; simp [gCounitVec])))
  let S : GCoord →ₐ[ℂ] GCoord := quotLift gIdeal gAntVec (lift_rel_le _ _ (by
    rintro _ (rfl | rfl)
    · change MvPolynomial.aeval gAntVec _ = 0
      simp only [gAntVec, map_sub, map_mul, map_one, MvPolynomial.aeval_X, Matrix.cons_val]
      linear_combination g_det1
    · change MvPolynomial.aeval gAntVec _ = 0
      simp only [gAntVec, map_sub, map_mul, map_one, MvPolynomial.aeval_X, Matrix.cons_val]
      linear_combination g_det2))
  have hΔ : ∀ i, Δ (gX i) = gComulVec i := quotLift_mk gIdeal gComulVec _
  have hε : ∀ i, ε (gX i) = gCounitVec i := quotLift_mk gIdeal gCounitVec _
  have hS : ∀ i, S (gX i) = gAntVec i := quotLift_mk gIdeal gAntVec _
  refine mkHopfOnGen gMk Ideal.Quotient.mk_surjective Δ ε S
    (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_)
  · change (Algebra.TensorProduct.assoc ℂ ℂ ℂ GCoord GCoord GCoord).toAlgHom
      (Algebra.TensorProduct.map Δ (AlgHom.id ℂ GCoord) (Δ (gX i))) =
      Algebra.TensorProduct.map (AlgHom.id ℂ GCoord) Δ (Δ (gX i))
    fin_cases i <;>
      simp only [Fin.mk_zero, Fin.reduceFinMk, hΔ, gComulVec, Matrix.cons_val,
        map_add, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        TensorProduct.tmul_add, TensorProduct.add_tmul] <;>
      simp only [algAssoc_tmul] <;>
      abel
  · rw [show gMk (MvPolynomial.X i) = gX i from rfl]; fin_cases i <;> simp [hΔ, hε, gComulVec,
      gCounitVec]
  · rw [show gMk (MvPolynomial.X i) = gX i from rfl]; fin_cases i <;> simp [hΔ, hε, gComulVec,
      gCounitVec]
  · rw [show gMk (MvPolynomial.X i) = gX i from rfl]
    fin_cases i <;>
      simp only [Fin.mk_zero, Fin.reduceFinMk, hΔ, hε, hS, gComulVec, gCounitVec, gAntVec,
        Matrix.cons_val, map_add, map_one, map_zero, Algebra.TensorProduct.lift_tmul,
        AlgHom.id_apply] <;>
      [linear_combination g_det1; ring; ring; linear_combination g_det1;
       linear_combination g_det2; ring; ring; linear_combination g_det2]
  · rw [show gMk (MvPolynomial.X i) = gX i from rfl]
    fin_cases i <;>
      simp only [Fin.mk_zero, Fin.reduceFinMk, hΔ, hε, hS, gComulVec, gCounitVec, gAntVec,
        Matrix.cons_val, map_add, map_one, map_zero, Algebra.TensorProduct.lift_tmul,
        AlgHom.id_apply] <;>
      [linear_combination g_det1; ring; ring; linear_combination g_det1;
       linear_combination g_det2; ring; ring; linear_combination g_det2]

noncomputable local instance instHopfGCoord : HopfAlgebra ℂ GCoord := gHopf
local instance instFTGCoord : Algebra.FiniteType ℂ GCoord :=
  Algebra.FiniteType.of_surjective gMk Ideal.Quotient.mk_surjective
noncomputable abbrev Ggrp : AffineAlgGroup := { Coord := GCoord }

lemma g_comul (i : Fin 8) :
    Coalgebra.comul (R := ℂ) (A := Ggrp.Coord) (gX i) = gComulVec i :=
  MvPolynomial.aeval_X gComulVec i
lemma g_counit (i : Fin 8) :
    Coalgebra.counit (R := ℂ) (A := Ggrp.Coord) (gX i) = gCounitVec i :=
  MvPolynomial.aeval_X gCounitVec i

noncomputable def hrIdeal : Ideal (MvPolynomial (Fin 2) ℂ) :=
  Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1 - 1}

abbrev HrCoord : Type := MvPolynomial (Fin 2) ℂ ⧸ hrIdeal

noncomputable def hrMk : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] HrCoord := Ideal.Quotient.mkₐ ℂ hrIdeal

noncomputable def hrX (i : Fin 2) : HrCoord := hrMk (MvPolynomial.X i)

lemma hr_mul : hrX 0 * hrX 1 = 1 :=
  sub_eq_zero.mp (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl))

local instance instIsDomainHrCoord : IsDomain HrCoord := isDomain_laurent_quot ℂ

noncomputable abbrev hrHopf : HopfAlgebra ℂ HrCoord := by
  let d : Fin 2 → HrCoord ⊗[ℂ] HrCoord := ![hrX 0 ⊗ₜ hrX 0, hrX 1 ⊗ₜ hrX 1]
  let e : Fin 2 → ℂ := ![1, 1]
  let s : Fin 2 → HrCoord := ![hrX 1, hrX 0]
  let Δ := quotLift hrIdeal d (lift_rel_le _ _ (by
    rintro _ rfl; refine aeval_unit_rel d 0 1 ?_
    exact (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans
      (by rw [hr_mul, Algebra.TensorProduct.one_def])))
  let ε := quotLift hrIdeal e (lift_rel_le _ _ (by
    rintro _ rfl; change MvPolynomial.aeval e _ = 0; simp [e]))
  let S := quotLift hrIdeal s (lift_rel_le _ _ (by
    rintro _ rfl; change MvPolynomial.aeval s _ = 0
    simp only [s, map_sub, map_mul, map_one, MvPolynomial.aeval_X, Matrix.cons_val]
    linear_combination hr_mul))
  have hΔ : ∀ i, Δ (hrX i) = d i := quotLift_mk hrIdeal d _
  have hε : ∀ i, ε (hrX i) = e i := quotLift_mk hrIdeal e _
  have hS : ∀ i, S (hrX i) = s i := quotLift_mk hrIdeal s _
  refine mkHopfOnGen hrMk Ideal.Quotient.mk_surjective Δ ε S
    (fun i => by rw [show hrMk (MvPolynomial.X i) = hrX i from rfl]; fin_cases i <;> simp [hΔ, d])
    (fun i => by rw [show hrMk (MvPolynomial.X i) = hrX i from rfl]; fin_cases i <;> simp [hΔ, hε,
      d, e])
    (fun i => by rw [show hrMk (MvPolynomial.X i) = hrX i from rfl]; fin_cases i <;> simp [hΔ, hε,
      d, e])
    (fun i => by
      rw [show hrMk (MvPolynomial.X i) = hrX i from rfl]
      fin_cases i <;>
        (simp only [Fin.mk_zero, Fin.reduceFinMk, hΔ, hε, hS, d, e, s, Matrix.cons_val,
          map_one, Algebra.TensorProduct.lift_tmul, AlgHom.id_apply]; linear_combination hr_mul))
    (fun i => by
      rw [show hrMk (MvPolynomial.X i) = hrX i from rfl]
      fin_cases i <;>
        (simp only [Fin.mk_zero, Fin.reduceFinMk, hΔ, hε, hS, d, e, s, Matrix.cons_val,
          map_one, Algebra.TensorProduct.lift_tmul, AlgHom.id_apply]; linear_combination hr_mul))

noncomputable local instance instHopfHrCoord : HopfAlgebra ℂ HrCoord := hrHopf
local instance instFTHrCoord : Algebra.FiniteType ℂ HrCoord :=
  Algebra.FiniteType.of_surjective hrMk Ideal.Quotient.mk_surjective
noncomputable abbrev HrGrp : AffineAlgGroup := { Coord := HrCoord }

lemma hr_comul (i : Fin 2) :
    Coalgebra.comul (R := ℂ) (A := HrGrp.Coord) (hrX i) =
      (![hrX 0 ⊗ₜ hrX 0, hrX 1 ⊗ₜ hrX 1] : Fin 2 → HrCoord ⊗[ℂ] HrCoord) i :=
  MvPolynomial.aeval_X _ i
lemma hr_counit (i : Fin 2) :
    Coalgebra.counit (R := ℂ) (A := HrGrp.Coord) (hrX i) = 1 := by
  fin_cases i <;> exact MvPolynomial.aeval_X (![1, 1] : Fin 2 → ℂ) _

noncomputable def hrResVec : Fin 8 → HrGrp.Coord :=
  ![hrX 0, 0, 0, hrX 1, hrX 1, 0, 0, hrX 0]

noncomputable def hrResAlg : Ggrp.Coord →ₐ[ℂ] HrGrp.Coord :=
  quotLift gIdeal hrResVec (lift_rel_le _ _ (by
    rintro _ (rfl | rfl)
    · exact aeval_det_rel hrResVec 0 1 2 3 (by
        change hrX 0 * hrX 1 - 0 * 0 = 1; rw [mul_zero, sub_zero]; exact hr_mul)
    · exact aeval_det_rel hrResVec 4 5 6 7 (by
        change hrX 1 * hrX 0 - 0 * 0 = 1; rw [mul_zero, sub_zero, mul_comm]; exact hr_mul)))

noncomputable abbrev HrSub : ClosedSubgroup Ggrp :=
  have hd : ∀ i : Fin 8,
      Coalgebra.comul (R := ℂ) (A := HrGrp.Coord) (hrResAlg (gMk (MvPolynomial.X i))) =
        Algebra.TensorProduct.map hrResAlg hrResAlg
          (Coalgebra.comul (R := ℂ) (A := Ggrp.Coord) (gMk (MvPolynomial.X i))) := fun i => by
    have hφ : ∀ k, hrResAlg (gX k) = hrResVec k := MvPolynomial.aeval_X hrResVec
    change Coalgebra.comul (R := ℂ) (A := HrGrp.Coord) (hrResAlg (gX i)) =
      Algebra.TensorProduct.map hrResAlg hrResAlg (Coalgebra.comul (R := ℂ) (A :=
        Ggrp.Coord) (gX i))
    rw [hφ i, g_comul i]
    have h0 : Coalgebra.comul (R := ℂ) (A := HrGrp.Coord) (hrX 0) = hrX 0 ⊗ₜ[ℂ] hrX 0 := hr_comul 0
    have h1 : Coalgebra.comul (R := ℂ) (A := HrGrp.Coord) (hrX 1) = hrX 1 ⊗ₜ[ℂ] hrX 1 := hr_comul 1
    fin_cases i <;> simp [hrResVec, gComulVec, hφ, h0, h1]
  have he : ∀ i : Fin 8,
      Coalgebra.counit (R := ℂ) (A := HrGrp.Coord) (hrResAlg (gMk (MvPolynomial.X i))) =
        Coalgebra.counit (R := ℂ) (A := Ggrp.Coord) (gMk (MvPolynomial.X i)) := fun i => by
    have h1 : hrResAlg (gX i) = hrResVec i := MvPolynomial.aeval_X hrResVec i
    change Coalgebra.counit (R := ℂ) (A := HrGrp.Coord) (hrResAlg (gX i)) =
      Coalgebra.counit (R := ℂ) (A := Ggrp.Coord) (gX i)
    rw [h1, g_counit i]
    have hc0 : Coalgebra.counit (R := ℂ) (A := HrGrp.Coord) (hrX 0) = 1 := hr_counit 0
    have hc1 : Coalgebra.counit (R := ℂ) (A := HrGrp.Coord) (hrX 1) = 1 := hr_counit 1
    fin_cases i <;> simp [hrResVec, gCounitVec, hc0, hc1]
  { grp := HrGrp
    res := mkBialgHomOnGen (Q := Ggrp.Coord) (B :=
      HrGrp.Coord) gMk Ideal.Quotient.mk_surjective hrResAlg hd he
    res_surjective := mkBialgHomOnGen_surj (Q := Ggrp.Coord) (B :=
      HrGrp.Coord) gMk Ideal.Quotient.mk_surjective hrMk Ideal.Quotient.mk_surjective hrResAlg hd he
      ![0, 3]
      (fun k => by fin_cases k <;> [exact MvPolynomial.aeval_X hrResVec 0;
                   exact MvPolynomial.aeval_X hrResVec 3]) }

lemma hrSub_res (i : Fin 8) : HrSub.res (gX i) = hrResVec i := MvPolynomial.aeval_X hrResVec i

abbrev HuCoord : Type := MvPolynomial (Fin 2) ℂ

noncomputable abbrev huHopf : HopfAlgebra ℂ HuCoord := by
  let d : Fin 2 → HuCoord ⊗[ℂ] HuCoord :=
    fun i => MvPolynomial.X i ⊗ₜ 1 + 1 ⊗ₜ MvPolynomial.X i
  let e : Fin 2 → ℂ := 0
  let s : Fin 2 → HuCoord := fun i => -MvPolynomial.X i
  let Δ : HuCoord →ₐ[ℂ] HuCoord ⊗[ℂ] HuCoord := MvPolynomial.aeval d
  let ε : HuCoord →ₐ[ℂ] ℂ := MvPolynomial.aeval e
  let S : HuCoord →ₐ[ℂ] HuCoord := MvPolynomial.aeval s
  refine mkHopfOnGen (AlgHom.id ℂ HuCoord) Function.surjective_id Δ ε S
    (fun i => by
      simp only [AlgHom.id_apply, Δ, d, MvPolynomial.aeval_X, map_add, map_one,
        Algebra.TensorProduct.one_def, Algebra.TensorProduct.map_tmul,
        TensorProduct.tmul_add, TensorProduct.add_tmul]
      simp only [algAssoc_tmul]
      abel)
    (fun i => by simp [Δ, ε, d, e])
    (fun i => by simp [Δ, ε, d, e])
    (fun i => by simp [Δ, ε, S, d, e, s])
    (fun i => by simp [Δ, ε, S, d, e, s])

noncomputable local instance instHopfHuCoord : HopfAlgebra ℂ HuCoord := huHopf
noncomputable abbrev HuGrp : AffineAlgGroup := { Coord := HuCoord }

lemma hu_comul (i : Fin 2) :
    Coalgebra.comul (R := ℂ) (A := HuCoord) (MvPolynomial.X i : HuCoord) =
      (MvPolynomial.X i : HuCoord) ⊗ₜ[ℂ] (1 : HuCoord) +
        (1 : HuCoord) ⊗ₜ[ℂ] (MvPolynomial.X i : HuCoord) :=
  MvPolynomial.aeval_X
    (fun k : Fin 2 => (MvPolynomial.X k : HuCoord) ⊗ₜ[ℂ] (1 : HuCoord) +
      (1 : HuCoord) ⊗ₜ[ℂ] (MvPolynomial.X k : HuCoord)) i
lemma hu_counit (i : Fin 2) :
    Coalgebra.counit (R := ℂ) (A := HuCoord) (MvPolynomial.X i : HuCoord) = 0 :=
  MvPolynomial.aeval_X (0 : Fin 2 → ℂ) i

noncomputable def huResVec : Fin 8 → HuGrp.Coord :=
  ![1, MvPolynomial.X 0, 0, 1, 1, MvPolynomial.X 1, 0, 1]

noncomputable def huResAlg : Ggrp.Coord →ₐ[ℂ] HuGrp.Coord :=
  quotLift gIdeal huResVec (lift_rel_le _ _ (by
    rintro _ (rfl | rfl)
    · exact aeval_det_rel huResVec 0 1 2 3 (by
        change (1 : HuCoord) * 1 - MvPolynomial.X 0 * 0 = 1; ring)
    · exact aeval_det_rel huResVec 4 5 6 7 (by
        change (1 : HuCoord) * 1 - MvPolynomial.X 1 * 0 = 1; ring)))

noncomputable abbrev HuSub : ClosedSubgroup Ggrp :=
  have hd : ∀ i : Fin 8,
      Coalgebra.comul (R := ℂ) (A := HuGrp.Coord) (huResAlg (gMk (MvPolynomial.X i))) =
        Algebra.TensorProduct.map huResAlg huResAlg
          (Coalgebra.comul (R := ℂ) (A := Ggrp.Coord) (gMk (MvPolynomial.X i))) := fun i => by
    have hφ : ∀ k, huResAlg (gX k) = huResVec k := MvPolynomial.aeval_X huResVec
    change Coalgebra.comul (R := ℂ) (A := HuGrp.Coord) (huResAlg (gX i)) =
      Algebra.TensorProduct.map huResAlg huResAlg (Coalgebra.comul (R := ℂ) (A :=
        Ggrp.Coord) (gX i))
    rw [hφ i, g_comul i]
    have hc1 : Coalgebra.comul (R := ℂ) (A := HuGrp.Coord) (1 : HuGrp.Coord) = 1 ⊗ₜ[ℂ] 1 :=
      Bialgebra.comul_one
    fin_cases i <;> simp [huResVec, gComulVec, hφ, hu_comul, hc1, add_comm]
  have he : ∀ i : Fin 8,
      Coalgebra.counit (R := ℂ) (A := HuGrp.Coord) (huResAlg (gMk (MvPolynomial.X i))) =
        Coalgebra.counit (R := ℂ) (A := Ggrp.Coord) (gMk (MvPolynomial.X i)) := fun i => by
    have h1 : huResAlg (gX i) = huResVec i := MvPolynomial.aeval_X huResVec i
    change Coalgebra.counit (R := ℂ) (A := HuGrp.Coord) (huResAlg (gX i)) =
      Coalgebra.counit (R := ℂ) (A := Ggrp.Coord) (gX i)
    rw [h1, g_counit i]
    have he1 : Coalgebra.counit (R := ℂ) (A := HuGrp.Coord) (1 : HuGrp.Coord) = 1 :=
      Bialgebra.counit_one
    fin_cases i <;> simp [huResVec, gCounitVec, hu_counit, he1]
  { grp := HuGrp
    res := mkBialgHomOnGen (Q := Ggrp.Coord) (B :=
      HuGrp.Coord) gMk Ideal.Quotient.mk_surjective huResAlg hd he
    res_surjective := mkBialgHomOnGen_surj (Q := Ggrp.Coord) (B :=
      HuGrp.Coord) gMk Ideal.Quotient.mk_surjective (AlgHom.id ℂ HuGrp.Coord) Function.surjective_id
      huResAlg hd he ![1, 5]
      (fun k => by fin_cases k <;> [exact MvPolynomial.aeval_X huResVec 1;
                   exact MvPolynomial.aeval_X huResVec 5]) }

lemma huSub_res (i : Fin 8) : HuSub.res (gX i) = huResVec i := MvPolynomial.aeval_X huResVec i

noncomputable def hIdeal : Ideal (MvPolynomial (Fin 4) ℂ) :=
  Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1 - 1}

abbrev HCoord : Type := MvPolynomial (Fin 4) ℂ ⧸ hIdeal

noncomputable def hMk : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] HCoord := Ideal.Quotient.mkₐ ℂ hIdeal

noncomputable def hX (i : Fin 4) : HCoord := hMk (MvPolynomial.X i)

lemma h_mul : hX 0 * hX 1 = 1 :=
  sub_eq_zero.mp (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl))

local instance instIsDomainHCoord : IsDomain HCoord := by
  let J : Ideal (MvPolynomial (Fin 2) (MvPolynomial (Fin 2) ℂ)) :=
    Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1 - 1}
  have : IsDomain (MvPolynomial (Fin 2) (MvPolynomial (Fin 2) ℂ) ⧸ J) :=
    isDomain_laurent_quot (MvPolynomial (Fin 2) ℂ)
  let qJ := Ideal.Quotient.mk J
  let toJ : HCoord →ₐ[ℂ] (MvPolynomial (Fin 2) (MvPolynomial (Fin 2) ℂ) ⧸ J) :=
    quotLift hIdeal
      ![qJ (MvPolynomial.X 0), qJ (MvPolynomial.X 1),
        qJ (MvPolynomial.C (MvPolynomial.X 0)), qJ (MvPolynomial.C (MvPolynomial.X 1))]
      (Ideal.span_le.mpr (by
        rintro _ rfl; change MvPolynomial.aeval _ _ = 0
        simp only [map_sub, map_mul, map_one, MvPolynomial.aeval_X, Matrix.cons_val]
        rw [← map_mul, ← map_one qJ, ← map_sub]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)))
  let baseH : MvPolynomial (Fin 2) ℂ →+* HCoord :=
    (MvPolynomial.aeval ![hX 2, hX 3]).toRingHom
  let fromJ : (MvPolynomial (Fin 2) (MvPolynomial (Fin 2) ℂ) ⧸ J) →+* HCoord :=
    Ideal.Quotient.lift J (MvPolynomial.eval₂Hom baseH ![hX 0, hX 1]) (fun _ ha =>
      (Ideal.span_le (I := RingHom.ker (MvPolynomial.eval₂Hom baseH ![hX 0, hX 1]))).mpr
        (by rintro _ rfl; exact eval₂_unit_rel baseH ![hX 0, hX 1] 0 1 (by exact h_mul)) ha)
  have hli : Function.LeftInverse fromJ toJ.toRingHom := by
    have hc : fromJ.comp (toJ.toRingHom.comp hMk.toRingHom) = hMk.toRingHom := by
      apply MvPolynomial.ringHom_ext'
      · ext c
        have h0 : toJ (hMk (MvPolynomial.C c)) = qJ (MvPolynomial.C (MvPolynomial.C c)) := by
          rw [MvPolynomial.C_eq_algebraMap, hMk.commutes, toJ.commutes]; rfl
        have h1 : fromJ (qJ (MvPolynomial.C (MvPolynomial.C c))) = hMk (MvPolynomial.C c) :=
          (MvPolynomial.eval₂Hom_C baseH ![hX 0, hX 1] _).trans
            (MvPolynomial.aeval_C (![hX 2, hX 3]) c)
        exact (congrArg fromJ h0).trans h1
      · intro i
        let tv : Fin 4 → (MvPolynomial (Fin 2) (MvPolynomial (Fin 2) ℂ) ⧸ J) :=
          ![qJ (MvPolynomial.X 0), qJ (MvPolynomial.X 1),
            qJ (MvPolynomial.C (MvPolynomial.X 0)), qJ (MvPolynomial.C (MvPolynomial.X 1))]
        have ht : toJ (hMk (MvPolynomial.X i)) = tv i := MvPolynomial.aeval_X tv i
        refine (congrArg fromJ ht).trans ?_
        fin_cases i
        · exact MvPolynomial.eval₂Hom_X' baseH ![hX 0, hX 1] 0
        · exact MvPolynomial.eval₂Hom_X' baseH ![hX 0, hX 1] 1
        · exact (MvPolynomial.eval₂Hom_C baseH ![hX 0, hX 1] _).trans (MvPolynomial.aeval_X _ 0)
        · exact (MvPolynomial.eval₂Hom_C baseH ![hX 0, hX 1] _).trans (MvPolynomial.aeval_X _ 1)
    intro q; obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact RingHom.congr_fun hc p
  exact Function.Injective.isDomain toJ.toRingHom hli.injective

noncomputable abbrev hHopf : HopfAlgebra ℂ HCoord := by
  let d : Fin 4 → HCoord ⊗[ℂ] HCoord :=
    ![hX 0 ⊗ₜ hX 0, hX 1 ⊗ₜ hX 1,
      hX 0 ⊗ₜ hX 2 + hX 2 ⊗ₜ hX 1,
      hX 1 ⊗ₜ hX 3 + hX 3 ⊗ₜ hX 0]
  let e : Fin 4 → ℂ := ![1, 1, 0, 0]
  let s : Fin 4 → HCoord := ![hX 1, hX 0, -hX 2, -hX 3]
  let Δ := quotLift hIdeal d (lift_rel_le _ _ (by
    rintro _ rfl; refine aeval_unit_rel d 0 1 ?_
    exact (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans
      (by rw [h_mul, Algebra.TensorProduct.one_def])))
  let ε := quotLift hIdeal e (lift_rel_le _ _ (by
    rintro _ rfl; change MvPolynomial.aeval e _ = 0; simp [e]))
  let S := quotLift hIdeal s (lift_rel_le _ _ (by
    rintro _ rfl; change MvPolynomial.aeval s _ = 0
    simp only [s, map_sub, map_mul, map_one, MvPolynomial.aeval_X, Matrix.cons_val]
    linear_combination h_mul))
  have hΔ : ∀ i, Δ (hX i) = d i := quotLift_mk hIdeal d _
  have hε : ∀ i, ε (hX i) = e i := quotLift_mk hIdeal e _
  have hS : ∀ i, S (hX i) = s i := quotLift_mk hIdeal s _
  refine mkHopfOnGen hMk Ideal.Quotient.mk_surjective Δ ε S
    (fun i => by
      rw [show hMk (MvPolynomial.X i) = hX i from rfl]
      fin_cases i <;>
        simp only [Fin.mk_zero, Fin.reduceFinMk, hΔ, d, Matrix.cons_val, map_add,
          Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
          TensorProduct.tmul_add, TensorProduct.add_tmul] <;>
        simp only [algAssoc_tmul] <;> abel)
    (fun i => by rw [show hMk (MvPolynomial.X i) = hX i from rfl]; fin_cases i <;> simp [hΔ, hε, d,
      e])
    (fun i => by rw [show hMk (MvPolynomial.X i) = hX i from rfl]; fin_cases i <;> simp [hΔ, hε, d,
      e])
    (fun i => by
      rw [show hMk (MvPolynomial.X i) = hX i from rfl]
      fin_cases i <;>
        simp only [Fin.mk_zero, Fin.reduceFinMk, hΔ, hε, hS, d, e, s, Matrix.cons_val,
          map_add, map_one, map_zero, Algebra.TensorProduct.lift_tmul, AlgHom.id_apply] <;>
        [linear_combination h_mul; linear_combination h_mul; ring; ring])
    (fun i => by
      rw [show hMk (MvPolynomial.X i) = hX i from rfl]
      fin_cases i <;>
        simp only [Fin.mk_zero, Fin.reduceFinMk, hΔ, hε, hS, d, e, s, Matrix.cons_val,
          map_add, map_one, map_zero, Algebra.TensorProduct.lift_tmul, AlgHom.id_apply] <;>
        [linear_combination h_mul; linear_combination h_mul; ring; ring])

noncomputable local instance instHopfHCoord : HopfAlgebra ℂ HCoord := hHopf
local instance instFTHCoord : Algebra.FiniteType ℂ HCoord :=
  Algebra.FiniteType.of_surjective hMk Ideal.Quotient.mk_surjective
noncomputable abbrev HGrp : AffineAlgGroup := { Coord := HCoord }

lemma h_comul (i : Fin 4) :
    Coalgebra.comul (R := ℂ) (A := HGrp.Coord) (hX i) =
      (![hX 0 ⊗ₜ hX 0, hX 1 ⊗ₜ hX 1,
        hX 0 ⊗ₜ hX 2 + hX 2 ⊗ₜ hX 1, hX 1 ⊗ₜ hX 3 + hX 3 ⊗ₜ hX 0] :
        Fin 4 → HCoord ⊗[ℂ] HCoord) i :=
  MvPolynomial.aeval_X _ i
lemma h_counit (i : Fin 4) :
    Coalgebra.counit (R := ℂ) (A := HGrp.Coord) (hX i) = (![1, 1, 0, 0] : Fin 4 → ℂ) i :=
  MvPolynomial.aeval_X _ i

noncomputable def hResVec : Fin 8 → HGrp.Coord :=
  ![hX 0, hX 2, 0, hX 1, hX 1, hX 3, 0, hX 0]

noncomputable def hResAlg : Ggrp.Coord →ₐ[ℂ] HGrp.Coord :=
  quotLift gIdeal hResVec (lift_rel_le _ _ (by
    rintro _ (rfl | rfl)
    · exact aeval_det_rel hResVec 0 1 2 3 (by
        change hX 0 * hX 1 - hX 2 * 0 = 1; rw [mul_zero, sub_zero]; exact h_mul)
    · exact aeval_det_rel hResVec 4 5 6 7 (by
        change hX 1 * hX 0 - hX 3 * 0 = 1; rw [mul_zero, sub_zero, mul_comm]; exact h_mul)))

noncomputable abbrev HSub : ClosedSubgroup Ggrp :=
  have hd : ∀ i : Fin 8,
      Coalgebra.comul (R := ℂ) (A := HGrp.Coord) (hResAlg (gMk (MvPolynomial.X i))) =
        Algebra.TensorProduct.map hResAlg hResAlg
          (Coalgebra.comul (R := ℂ) (A := Ggrp.Coord) (gMk (MvPolynomial.X i))) := fun i => by
    have hφ : ∀ k, hResAlg (gX k) = hResVec k := MvPolynomial.aeval_X hResVec
    change Coalgebra.comul (R := ℂ) (A := HGrp.Coord) (hResAlg (gX i)) =
      Algebra.TensorProduct.map hResAlg hResAlg (Coalgebra.comul (R := ℂ) (A := Ggrp.Coord) (gX i))
    rw [hφ i, g_comul i]
    have hd0 := h_comul 0; have hd1 := h_comul 1; have hd2 := h_comul 2; have hd3 := h_comul 3
    fin_cases i <;> simp [hResVec, gComulVec, hφ, hd0, hd1, hd2, hd3]
  have he : ∀ i : Fin 8,
      Coalgebra.counit (R := ℂ) (A := HGrp.Coord) (hResAlg (gMk (MvPolynomial.X i))) =
        Coalgebra.counit (R := ℂ) (A := Ggrp.Coord) (gMk (MvPolynomial.X i)) := fun i => by
    have h1 : hResAlg (gX i) = hResVec i := MvPolynomial.aeval_X hResVec i
    change Coalgebra.counit (R := ℂ) (A := HGrp.Coord) (hResAlg (gX i)) =
      Coalgebra.counit (R := ℂ) (A := Ggrp.Coord) (gX i)
    rw [h1, g_counit i]
    have he0 := h_counit 0; have he1 := h_counit 1; have he2 := h_counit 2; have he3 := h_counit 3
    fin_cases i <;> simp [hResVec, gCounitVec, he0, he1, he2, he3]
  { grp := HGrp
    res := mkBialgHomOnGen (Q := Ggrp.Coord) (B :=
      HGrp.Coord) gMk Ideal.Quotient.mk_surjective hResAlg hd he
    res_surjective := mkBialgHomOnGen_surj (Q := Ggrp.Coord) (B :=
      HGrp.Coord) gMk Ideal.Quotient.mk_surjective hMk Ideal.Quotient.mk_surjective hResAlg hd he
      ![0, 3, 1, 5]
      (fun k => by
        fin_cases k
        · exact MvPolynomial.aeval_X hResVec 0
        · exact MvPolynomial.aeval_X hResVec 3
        · exact MvPolynomial.aeval_X hResVec 1
        · exact MvPolynomial.aeval_X hResVec 5) }

lemma hSub_res (i : Fin 8) : HSub.res (gX i) = hResVec i := MvPolynomial.aeval_X hResVec i

lemma h_isSemidirect : IsSemidirectSubgroup HSub HrSub HuSub := by
  let fr : Fin 4 → HrGrp.Coord := ![hrX 0, hrX 1, 0, 0]
  let φr : HGrp.Coord →ₐ[ℂ] HrGrp.Coord := quotLift hIdeal fr (lift_rel_le _ _ (by
    rintro _ rfl; exact aeval_unit_rel fr 0 1 hr_mul))
  let qr : BialgHom ℂ HGrp.Coord HrGrp.Coord :=
    mkBialgHomOnGen hMk Ideal.Quotient.mk_surjective φr
      (fun i => by
        have hφ' : ∀ k, φr (hX k) = fr k := MvPolynomial.aeval_X fr
        change Coalgebra.comul (R := ℂ) (A := HrGrp.Coord) (φr (hX i)) =
          Algebra.TensorProduct.map φr φr (Coalgebra.comul (R := ℂ) (A := HGrp.Coord) (hX i))
        rw [hφ' i, h_comul i]
        have hr0 := hr_comul 0; have hr1 := hr_comul 1
        fin_cases i <;> simp [hφ', fr, hr0, hr1])
      (fun i => by
        have hφ : φr (hX i) = fr i := MvPolynomial.aeval_X fr i
        change Coalgebra.counit (R := ℂ) (A := HrGrp.Coord) (φr (hX i)) =
          Coalgebra.counit (R := ℂ) (A := HGrp.Coord) (hX i)
        rw [hφ, h_counit i]
        have hc0 := hr_counit 0; have hc1 := hr_counit 1
        fin_cases i <;> simp [fr, hc0, hc1])
  let fu : Fin 4 → HuGrp.Coord := ![1, 1, MvPolynomial.X 0, MvPolynomial.X 1]
  let φu : HGrp.Coord →ₐ[ℂ] HuGrp.Coord := quotLift hIdeal fu (lift_rel_le _ _ (by
    rintro _ rfl; change MvPolynomial.aeval fu _ = 0; simp [fu]))
  let qu : BialgHom ℂ HGrp.Coord HuGrp.Coord :=
    mkBialgHomOnGen hMk Ideal.Quotient.mk_surjective φu
      (fun i => by
        have hφ' : ∀ k, φu (hX k) = fu k := MvPolynomial.aeval_X fu
        change Coalgebra.comul (R := ℂ) (A := HuGrp.Coord) (φu (hX i)) =
          Algebra.TensorProduct.map φu φu (Coalgebra.comul (R := ℂ) (A := HGrp.Coord) (hX i))
        rw [hφ' i, h_comul i]
        have hc1 : Coalgebra.comul (R := ℂ) (A := HuGrp.Coord) (1 : HuGrp.Coord) = 1 ⊗ₜ[ℂ] 1 :=
          Bialgebra.comul_one
        fin_cases i <;> simp [hφ', fu, hu_comul, hc1, add_comm])
      (fun i => by
        have hφ : φu (hX i) = fu i := MvPolynomial.aeval_X fu i
        change Coalgebra.counit (R := ℂ) (A := HuGrp.Coord) (φu (hX i)) =
          Coalgebra.counit (R := ℂ) (A := HGrp.Coord) (hX i)
        rw [hφ, h_counit i]
        have he1 : Coalgebra.counit (R := ℂ) (A := HuGrp.Coord) (1 : HuGrp.Coord) = 1 :=
          Bialgebra.counit_one
        fin_cases i <;> simp [fu, hu_counit, he1])
  have hr_surj : Function.Surjective qr := fun q => by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    let lp : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 4) ℂ :=
      MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1]
    have heq : (φr.comp hMk).comp lp = hrMk := MvPolynomial.algHom_ext fun i => by
      fin_cases i <;> (simp only [Fin.mk_zero, Fin.reduceFinMk, AlgHom.comp_apply, lp,
        MvPolynomial.aeval_X, Matrix.cons_val]; exact MvPolynomial.aeval_X fr _)
    exact ⟨hMk (lp p), AlgHom.congr_fun heq p⟩
  have hu_surj : Function.Surjective qu := fun p => by
    let lp : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 4) ℂ :=
      MvPolynomial.aeval ![MvPolynomial.X 2, MvPolynomial.X 3]
    have heq : (φu.comp hMk).comp lp = AlgHom.id ℂ _ := MvPolynomial.algHom_ext fun i => by
      fin_cases i <;> (simp only [Fin.mk_zero, Fin.reduceFinMk, AlgHom.comp_apply, lp,
        MvPolynomial.aeval_X, Matrix.cons_val]; exact MvPolynomial.aeval_X fu _)
    exact ⟨hMk (lp p), AlgHom.congr_fun heq p⟩
  have hpoint_ext : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (g₁ g₂ : HGrp.Point R),
      (∀ i : Fin 4, g₁ (hX i) = g₂ (hX i)) → g₁ = g₂ := fun g₁ g₂ h =>
    AlgHom.ext (quot_algHom_ext hMk Ideal.Quotient.mk_surjective g₁ g₂ h)
  refine ⟨qr, qu, hu_surj, hr_surj, ?_, ?_, ?_, ?_⟩
  · ext q
    exact quot_algHom_ext gMk Ideal.Quotient.mk_surjective
      (qr.toAlgHom.comp HSub.res.toAlgHom) HrSub.res.toAlgHom
      (fun i => by
        have hH : HSub.res (gMk (MvPolynomial.X i)) =
          (![hX 0, hX 2, 0, hX 1, hX 1, hX 3, 0, hX 0] : Fin 8 → HCoord) i :=
          MvPolynomial.aeval_X _ i
        have hHr : HrSub.res (gMk (MvPolynomial.X i)) =
          (![hrX 0, 0, 0, hrX 1, hrX 1, 0, 0, hrX 0] : Fin 8 → HrCoord) i :=
          MvPolynomial.aeval_X _ i
        have hφr : ∀ k, φr (hX k) = fr k := quotLift_mk hIdeal fr _
        change φr (HSub.res (gMk (MvPolynomial.X i))) = HrSub.res (gMk (MvPolynomial.X i))
        rw [hH, hHr]; fin_cases i <;> simp [hφr, fr]) q
  · refine BialgHom.ext fun q => quot_algHom_ext gMk Ideal.Quotient.mk_surjective
      (qu.toAlgHom.comp HSub.res.toAlgHom) HuSub.res.toAlgHom
      (fun i => by
        have hH : HSub.res (gMk (MvPolynomial.X i)) =
          (![hX 0, hX 2, 0, hX 1, hX 1, hX 3, 0, hX 0] : Fin 8 → HCoord) i :=
          MvPolynomial.aeval_X _ i
        have hHu : HuSub.res (gMk (MvPolynomial.X i)) =
          (![1, MvPolynomial.X 0, 0, 1, 1, MvPolynomial.X 1, 0, 1] : Fin 8 → HuCoord) i :=
          MvPolynomial.aeval_X _ i
        have hφu : ∀ k, φu (hX k) = fu k := quotLift_mk hIdeal fu _
        change φu (HSub.res (gMk (MvPolynomial.X i))) = HuSub.res (gMk (MvPolynomial.X i))
        rw [hH, hHu]; fin_cases i <;> simp [hφu, fu]) q
  · intro R _ _ (g : HGrp.Point R) (n : HuGrp.Point R)
    have hgt : g (hX 0) * g (hX 1) = 1 := by
      have hm : (hX 0 : HGrp.Coord) * hX 1 = 1 := h_mul
      rw [← map_mul, hm, map_one]
    have hqu : ∀ k, qu (hX k) = fu k := MvPolynomial.aeval_X fu
    have hm : ∀ (p q : HGrp.Point R) (k : Fin 4), HGrp.mulPoint p q (hX k) =
        Algebra.TensorProduct.lift p q (fun _ _ => Commute.all _ _)
          (Coalgebra.comul (R := ℂ) (A := HGrp.Coord) (hX k)) := fun _ _ _ => rfl
    let n' : HuGrp.Point R := MvPolynomial.aeval
      ![g (hX 0) ^ 2 * n (MvPolynomial.X 0), g (hX 1) ^ 2 * n (MvPolynomial.X 1)]
    refine ⟨n', hpoint_ext _ _ fun i => ?_⟩
    have hinc : ∀ (u : HuGrp.Point R) (k : Fin 4), mapPoint qu R u (hX k) = u (fu k) :=
      fun u k => congrArg u (hqu k)
    change HGrp.mulPoint g (mapPoint qu R n) (hX i) = HGrp.mulPoint (mapPoint qu R n') g (hX i)
    rw [hm, hm, h_comul i]
    fin_cases i <;> simp only [Fin.mk_zero, Fin.reduceFinMk, Matrix.cons_val, map_add,
      Algebra.TensorProduct.lift_tmul, hinc, fu, map_one, n'] <;>
      try (rw [MvPolynomial.aeval_X]; simp only [Matrix.cons_val])
    · ring
    · ring
    · linear_combination -g (hX 0) * n (MvPolynomial.X 0) * hgt
    · linear_combination -g (hX 1) * n (MvPolynomial.X 1) * hgt
  · intro R _ _
    have hqr' : ∀ (r : HrGrp.Point R) (k : Fin 4), mapPoint qr R r (hX k) = r (fr k) :=
      fun r k => congrArg r (MvPolynomial.aeval_X fr k)
    have hqu' : ∀ (u : HuGrp.Point R) (k : Fin 4), mapPoint qu R u (hX k) = u (fu k) :=
      fun u k => congrArg u (MvPolynomial.aeval_X fu k)
    have hm : ∀ (r : HrGrp.Point R) (u : HuGrp.Point R) (k : Fin 4),
        HGrp.mulPoint (mapPoint qr R r) (mapPoint qu R u) (hX k) =
        Algebra.TensorProduct.lift (mapPoint qr R r) (mapPoint qu R u)
          (fun _ _ => Commute.all _ _)
          (Coalgebra.comul (R := ℂ) (A := HGrp.Coord) (hX k)) := fun _ _ _ => rfl
    constructor
    · rintro ⟨r₁, u₁⟩ ⟨r₂, u₂⟩ heq
      have heval : ∀ k : Fin 4,
          HGrp.mulPoint (mapPoint qr R r₁) (mapPoint qu R u₁) (hX k) =
          HGrp.mulPoint (mapPoint qr R r₂) (mapPoint qu R u₂) (hX k) :=
        fun k => congrArg (fun g => g (hX k)) heq
      have h0 : r₁ (hrX 0) = r₂ (hrX 0) := by
        have := heval 0; rw [hm, hm, h_comul 0] at this; simp only [Matrix.cons_val,
          Algebra.TensorProduct.lift_tmul, hqr', hqu', fr, fu, map_one, mul_one] at this
        exact this
      have h1 : r₁ (hrX 1) = r₂ (hrX 1) := by
        have := heval 1; rw [hm, hm, h_comul 1] at this; simp only [Matrix.cons_val,
          Algebra.TensorProduct.lift_tmul, hqr', hqu', fr, fu, map_one, mul_one] at this
        exact this
      have h2 : r₁ (hrX 0) * u₁ (MvPolynomial.X 0) = r₂ (hrX 0) * u₂ (MvPolynomial.X 0) := by
        have := heval 2; rw [hm, hm, h_comul 2] at this; simp only [Matrix.cons_val, map_add,
          Algebra.TensorProduct.lift_tmul, hqr', hqu', fr, fu, map_zero, map_one,
          zero_mul, add_zero] at this
        exact this
      have h3 : r₁ (hrX 1) * u₁ (MvPolynomial.X 1) = r₂ (hrX 1) * u₂ (MvPolynomial.X 1) := by
        have := heval 3; rw [hm, hm, h_comul 3] at this; simp only [Matrix.cons_val, map_add,
          Algebra.TensorProduct.lift_tmul, hqr', hqu', fr, fu, map_zero, map_one,
          zero_mul, add_zero] at this
        exact this
      have hrt : r₁ (hrX 0) * r₁ (hrX 1) = 1 := by
        have hrm : (hrX 0 : HrGrp.Coord) * hrX 1 = 1 := hr_mul
        rw [← map_mul, hrm, map_one]
      have hr_eq : r₁ = r₂ := AlgHom.ext <|
        quot_algHom_ext hrMk Ideal.Quotient.mk_surjective r₁ r₂ fun i => by
          fin_cases i <;> [exact h0; exact h1]
      subst hr_eq
      have hu_eq : u₁ = u₂ := MvPolynomial.algHom_ext fun i => by
        fin_cases i
        · change u₁ (MvPolynomial.X 0) = u₂ (MvPolynomial.X 0)
          linear_combination r₁ (hrX 1) * h2 +
            (u₂ (MvPolynomial.X 0) - u₁ (MvPolynomial.X 0)) * hrt
        · change u₁ (MvPolynomial.X 1) = u₂ (MvPolynomial.X 1)
          linear_combination r₁ (hrX 0) * h3 +
            (u₂ (MvPolynomial.X 1) - u₁ (MvPolynomial.X 1)) * hrt
      rw [hu_eq]
    · intro (g : HGrp.Point R)
      have hgt : g (hX 0) * g (hX 1) = 1 := by
        have hhm : (hX 0 : HGrp.Coord) * hX 1 = 1 := h_mul
        rw [← map_mul, hhm, map_one]
      let r : HrGrp.Point R := quotLift hrIdeal ![g (hX 0), g (hX 1)] (lift_rel_le _ _ (by
        rintro _ rfl; exact aeval_unit_rel ![g (hX 0), g (hX 1)] 0 1 hgt))
      have hr_val : ∀ k : Fin 2, r (hrX k) = (![g (hX 0), g (hX 1)] : Fin 2 → R) k :=
        MvPolynomial.aeval_X _
      let u : HuGrp.Point R :=
        MvPolynomial.aeval ![g (hX 1) * g (hX 2), g (hX 0) * g (hX 3)]
      refine ⟨(r, u), hpoint_ext _ _ fun i => ?_⟩
      change HGrp.mulPoint (mapPoint qr R r) (mapPoint qu R u) (hX i) = g (hX i)
      rw [hm, h_comul i]
      fin_cases i <;> simp only [Fin.mk_zero, Fin.reduceFinMk, Matrix.cons_val, map_add,
        Algebra.TensorProduct.lift_tmul, hqr', hqu', fr, fu, hr_val, u,
        map_one, map_zero, mul_one, add_zero] <;>
        try (rw [MvPolynomial.aeval_X]; simp only [Matrix.cons_val])
      · linear_combination g (hX 2) * hgt
      · linear_combination g (hX 3) * hgt

noncomputable def ga2Coeff {V : Type} [AddCommGroup V] [Module ℂ V] (a b : ℕ) :
    V ⊗[ℂ] HuGrp.Coord →ₗ[ℂ] V :=
  (TensorProduct.rid ℂ V).toLinearMap.comp
    ((MvPolynomial.lcoeff ℂ (Finsupp.equivFunOnFinite.symm ![a, b])).lTensor V)

lemma ga2Coeff_tmul {V : Type} [AddCommGroup V] [Module ℂ V] (a b : ℕ)
    (v : V) (p : HuGrp.Coord) :
    ga2Coeff a b (v ⊗ₜ[ℂ] p) =
      (MvPolynomial.lcoeff ℂ (Finsupp.equivFunOnFinite.symm ![a, b]) p) • v := rfl

lemma ga2_monomial_eq (a b : ℕ) :
    (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b : HuCoord) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![a, b]) 1 := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  simp

lemma ga2_lcoeff_pow (c₁ c₂ a b : ℕ) :
    MvPolynomial.lcoeff ℂ (Finsupp.equivFunOnFinite.symm ![c₁, c₂])
      (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b : HuCoord) =
    if a = c₁ ∧ b = c₂ then 1 else 0 := by
  rw [ga2_monomial_eq a b, MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial]
  by_cases h : a = c₁ ∧ b = c₂
  · rcases h with ⟨rfl, rfl⟩; simp
  · rw [if_neg h, if_neg]
    intro he; apply h
    exact ⟨by have := DFunLike.congr_fun he 0; simpa using this,
           by have := DFunLike.congr_fun he 1; simpa using this⟩

lemma ga2_tmul_expand {V : Type} [AddCommGroup V] [Module ℂ V] (z : V ⊗[ℂ] HuGrp.Coord) :
    ∃ N : ℕ, z = ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N,
      ga2Coeff a b z ⊗ₜ[ℂ] (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b) := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul v p =>
    let N : ℕ := p.support.sup (fun m => max (m 0) (m 1)) + 1
    refine ⟨N, ?_⟩
    conv_lhs => rw [p.as_sum]
    rw [TensorProduct.tmul_sum]
    symm
    have hmon : ∀ a b : ℕ,
        ga2Coeff a b (v ⊗ₜ[ℂ] p) ⊗ₜ[ℂ]
          (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b : HuCoord) =
        v ⊗ₜ[ℂ] (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![a, b]))
          (MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm ![a, b]) p) := fun a b => by
      rw [ga2Coeff_tmul, MvPolynomial.lcoeff_apply, TensorProduct.smul_tmul,
        Algebra.smul_def, ← MvPolynomial.C_eq_algebraMap, MvPolynomial.monomial_eq,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
      simp
    simp_rw [hmon]; rw [← Finset.sum_product']
    let f : ℕ × ℕ ↪ (Fin 2 →₀ ℕ) :=
      ⟨fun ab => Finsupp.equivFunOnFinite.symm ![ab.1, ab.2], fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h =>
        Prod.ext (by have := DFunLike.congr_fun h 0; simpa using this)
          (by have := DFunLike.congr_fun h 1; simpa using this)⟩
    have hf : ∀ x : ℕ × ℕ, Finsupp.equivFunOnFinite.symm ![x.1, x.2] = f x := fun _ => rfl
    simp_rw [hf]
    rw [← Finset.sum_map (Finset.range N ×ˢ Finset.range N) f
      (fun m => v ⊗ₜ[ℂ] (MvPolynomial.monomial m) (MvPolynomial.coeff m p))]
    symm
    refine Finset.sum_subset (fun m hm => ?_) (fun m _ hm => ?_)
    · rw [Finset.mem_map]
      refine ⟨(m 0, m 1), Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans (le_max_left _ _)
          (Finset.le_sup (f := fun k : Fin 2 →₀ ℕ => max (k 0) (k 1)) hm))),
         Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans (le_max_right _ _)
          (Finset.le_sup (f := fun k : Fin 2 →₀ ℕ => max (k 0) (k 1)) hm)))⟩, ?_⟩
      change Finsupp.equivFunOnFinite.symm ![m 0, m 1] = m
      ext i; fin_cases i <;> rfl
    · rw [MvPolynomial.notMem_support_iff.mp hm, MvPolynomial.monomial_zero,
        TensorProduct.tmul_zero]
  | add z₁ z₂ hz₁ hz₂ =>
    obtain ⟨N₁, h₁⟩ := hz₁; obtain ⟨N₂, h₂⟩ := hz₂
    let N := max N₁ N₂
    have hex : ∀ (w : V ⊗[ℂ] HuGrp.Coord) (M : ℕ), M ≤ N →
        w = (∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M,
          ga2Coeff a b w ⊗ₜ[ℂ] (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b)) →
        w = ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N,
          ga2Coeff a b w ⊗ₜ[ℂ] (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b) := by
      intro w M hMN hw
      have hzero : ∀ a b, ¬ (a < M ∧ b < M) → ga2Coeff a b w = 0 := fun a b hab => by
        rw [hw, map_sum]
        refine Finset.sum_eq_zero fun a' ha' => ?_
        rw [map_sum]
        refine Finset.sum_eq_zero fun b' hb' => ?_
        rw [Finset.mem_range] at ha' hb'
        rw [ga2Coeff_tmul, ga2_lcoeff_pow, if_neg (fun h : a' = a ∧ b' = b => hab ⟨h.1 ▸ ha',
          h.2 ▸ hb'⟩), zero_smul]
      conv_lhs => rw [hw]
      simp_rw [← Finset.sum_product']
      refine Finset.sum_subset (Finset.product_subset_product
        (Finset.range_mono hMN) (Finset.range_mono hMN)) fun ab _ hab => ?_
      simp only [Finset.mem_product, Finset.mem_range] at hab
      rw [hzero ab.1 ab.2 hab, TensorProduct.zero_tmul]
    refine ⟨N, ?_⟩
    conv_lhs => rw [hex z₁ N₁ (le_max_left _ _) h₁, hex z₂ N₂ (le_max_right _ _) h₂]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by rw [map_add, TensorProduct.add_tmul]

lemma ga2_comodule_coeff {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : RightComodule HuGrp V) (v : V) (j₁ j₂ m₁ m₂ : ℕ) :
    ga2Coeff j₁ j₂ (ρ.coact (ga2Coeff m₁ m₂ (ρ.coact v))) =
      ((j₁ + m₁).choose j₁ * (j₂ + m₂).choose j₂ : ℂ) •
        ga2Coeff (j₁ + m₁) (j₂ + m₂) (ρ.coact v) := by
  let lj : HuGrp.Coord →ₗ[ℂ] ℂ :=
    MvPolynomial.lcoeff ℂ (Finsupp.equivFunOnFinite.symm ![j₁, j₂])
  let lm : HuGrp.Coord →ₗ[ℂ] ℂ :=
    MvPolynomial.lcoeff ℂ (Finsupp.equivFunOnFinite.symm ![m₁, m₂])
  let stepM : HuGrp.Coord ⊗[ℂ] HuGrp.Coord →ₗ[ℂ] HuGrp.Coord :=
    (TensorProduct.rid ℂ HuGrp.Coord).toLinearMap.comp (lm.lTensor HuGrp.Coord)
  let proj : V ⊗[ℂ] (HuGrp.Coord ⊗[ℂ] HuGrp.Coord) →ₗ[ℂ] V :=
    (ga2Coeff j₁ j₂).comp (stepM.lTensor V)
  have hco := congrArg proj (ρ.coassoc v)
  have hlhs : ∀ w : V ⊗[ℂ] HuGrp.Coord,
      proj (TensorProduct.assoc ℂ V HuGrp.Coord HuGrp.Coord (ρ.coact.rTensor HuGrp.Coord w)) =
      ga2Coeff j₁ j₂ (ρ.coact (ga2Coeff m₁ m₂ w)) := fun w => by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul u p =>
      have hgu : ga2Coeff m₁ m₂ (u ⊗ₜ[ℂ] p) = lm p • u := rfl
      rw [hgu, map_smul, map_smul, LinearMap.rTensor_tmul]
      induction ρ.coact u using TensorProduct.induction_on with
      | zero => simp
      | tmul u' q =>
        have hl : proj (TensorProduct.assoc ℂ V HuGrp.Coord HuGrp.Coord ((u' ⊗ₜ[ℂ] q) ⊗ₜ[ℂ] p)) =
          lj (lm p • q) • u' := rfl
        rw [hl, ga2Coeff_tmul, map_smul, smul_eq_mul, mul_smul]
      | add r s hr hs => simp only [map_add, TensorProduct.add_tmul, smul_add, hr, hs]
    | add r s hr hs => simp only [map_add, hr, hs]
  rw [hlhs] at hco
  rw [hco]
  have hbinom : ∀ a b : ℕ,
      lj (stepM (Coalgebra.comul (R := ℂ) (A := HuGrp.Coord)
        (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b))) =
      if a = j₁ + m₁ ∧ b = j₂ + m₂ then
        ((j₁ + m₁).choose j₁ * (j₂ + m₂).choose j₂ : ℂ) else 0 := fun a b => by
    have hp1 : ∀ (k : Fin 2) (r : ℕ),
        ((MvPolynomial.X k : HuCoord) ⊗ₜ[ℂ] (1 : HuCoord)) ^ r =
          ((MvPolynomial.X k : HuCoord) ^ r) ⊗ₜ[ℂ] (1 : HuCoord) := fun k r => by
      induction r with
      | zero => rfl
      | succ r ih => rw [pow_succ, ih, Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← pow_succ]
    have hp2 : ∀ (k : Fin 2) (r : ℕ),
        ((1 : HuGrp.Coord) ⊗ₜ[ℂ] (MvPolynomial.X k : HuGrp.Coord)) ^ r =
          (1 : HuCoord) ⊗ₜ[ℂ] ((MvPolynomial.X k : HuCoord) ^ r) := fun k r => by
      induction r with
      | zero => rfl
      | succ r ih => rw [pow_succ, ih, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← pow_succ]
    have hcm : Coalgebra.comul (R := ℂ) (A := HuGrp.Coord)
        (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b) =
        (∑ i₁ ∈ Finset.range (a + 1), (a.choose i₁ : ℂ) •
          (((MvPolynomial.X 0 : HuCoord) ^ i₁) ⊗ₜ[ℂ] ((MvPolynomial.X 0 : HuCoord) ^ (a - i₁)))) *
        (∑ i₂ ∈ Finset.range (b + 1), (b.choose i₂ : ℂ) •
          (((MvPolynomial.X 1 : HuCoord) ^ i₂) ⊗ₜ[ℂ] ((MvPolynomial.X 1 : HuCoord) ^ (b - i₂)))) :=
            by
      change (Bialgebra.comulAlgHom ℂ HuGrp.Coord)
        (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b) = _
      have hx := hu_comul
      rw [map_mul, map_pow, map_pow, Bialgebra.comulAlgHom_apply, Bialgebra.comulAlgHom_apply, hx 0,
        hx 1]
      congr 1 <;>
      · rw [Commute.add_pow (by simp [Commute, SemiconjBy, Algebra.TensorProduct.tmul_mul_tmul])]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hp1, hp2, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, mul_comm,
          ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℂ]
    rw [hcm, Finset.sum_mul]
    simp_rw [Finset.mul_sum, map_sum]
    simp only [smul_mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, map_smul, stepM,
      LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
      TensorProduct.rid_tmul, lm, lj, ga2_lcoeff_pow, smul_eq_mul]
    by_cases hab : a = j₁ + m₁ ∧ b = j₂ + m₂
    · rcases hab with ⟨rfl, rfl⟩
      rw [if_pos ⟨rfl, rfl⟩, Finset.sum_eq_single j₁, Finset.sum_eq_single j₂]
      · simp
      · intro i₂ _ hne; split_ifs <;> simp_all
      · intro h; exact False.elim (h (Finset.mem_range.mpr (by omega)))
      · intro i₁ _ hne; refine Finset.sum_eq_zero fun i₂ _ => ?_; split_ifs <;> simp_all
      · intro h; exact False.elim (h (Finset.mem_range.mpr (by omega)))
    · rw [if_neg hab]
      refine Finset.sum_eq_zero fun i₁ hi₁ => Finset.sum_eq_zero fun i₂ hi₂ => ?_
      rw [Finset.mem_range] at hi₁ hi₂
      by_cases h1 : a - i₁ = m₁ ∧ b - i₂ = m₂
      · rw [if_pos h1]
        have h2 : ¬ (i₁ = j₁ ∧ i₂ = j₂) := by intro h2; apply hab; omega
        rw [if_neg h2]; simp
      · rw [if_neg h1]; simp
  obtain ⟨N, hN⟩ := ga2_tmul_expand (ρ.coact v)
  conv_lhs => rw [hN]
  have hp_tmul : ∀ (u : V) (a b : ℕ),
      proj ((Coalgebra.comul (R := ℂ)).lTensor V
        (u ⊗ₜ[ℂ] (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b))) =
      lj (stepM (Coalgebra.comul (R := ℂ) (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b))) • u :=
    fun _ _ _ => rfl
  simp only [map_sum, hp_tmul]
  have hterm : ∀ a b : ℕ,
      lj (stepM (Coalgebra.comul (R := ℂ) (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b))) •
        ga2Coeff a b (ρ.coact v) =
      (if a = j₁ + m₁ ∧ b = j₂ + m₂ then
        ((j₁ + m₁).choose j₁ * (j₂ + m₂).choose j₂ : ℂ) else 0) •
        ga2Coeff a b (ρ.coact v) := fun a b => by rw [hbinom a b]
  simp_rw [hterm]
  by_cases hlt : j₁ + m₁ < N ∧ j₂ + m₂ < N
  · rw [Finset.sum_eq_single (j₁ + m₁), Finset.sum_eq_single (j₂ + m₂)]
    · simp
    · intro b _ hb; rw [if_neg (fun h => hb h.2), zero_smul]
    · intro h; exact False.elim (h (Finset.mem_range.mpr hlt.2))
    · intro a _ ha; exact Finset.sum_eq_zero fun b _ => by rw [if_neg (fun h => ha h.1), zero_smul]
    · intro h; exact False.elim (h (Finset.mem_range.mpr hlt.1))
  · rw [Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => by
      rw [Finset.mem_range] at ha hb
      rw [if_neg (fun h : a = j₁ + m₁ ∧ b = j₂ + m₂ => hlt ⟨h.1 ▸ ha, h.2 ▸ hb⟩), zero_smul]]
    have hcz : ga2Coeff (j₁ + m₁) (j₂ + m₂) (ρ.coact v) = 0 := by
      conv_lhs => rw [hN]
      simp only [map_sum]
      refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
      rw [Finset.mem_range] at ha hb
      rw [ga2Coeff_tmul, ga2_lcoeff_pow, if_neg (fun h : a = j₁ + m₁ ∧ b = j₂ + m₂ => hlt ⟨h.1 ▸ ha,
        h.2 ▸ hb⟩), zero_smul]
    rw [hcz, smul_zero]

lemma ga2Coeff_zero_zero {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : RightComodule HuGrp V) (v : V) :
    ga2Coeff 0 0 (ρ.coact v) = v := by
  have heq : MvPolynomial.lcoeff ℂ (Finsupp.equivFunOnFinite.symm (![0, 0] : Fin 2 → ℕ)) =
      Coalgebra.counit (R := ℂ) (A := HuGrp.Coord) := by
    have h0 : Finsupp.equivFunOnFinite.symm (![0, 0] : Fin 2 → ℕ) = 0 := by
      ext i; fin_cases i <;> simp
    rw [h0]; ext m
    change MvPolynomial.coeff 0 (MvPolynomial.monomial m (1 : ℂ)) =
      (MvPolynomial.aeval (0 : Fin 2 → ℂ)) (MvPolynomial.monomial m (1 : ℂ))
    rw [MvPolynomial.aeval_monomial, MvPolynomial.coeff_monomial, map_one, one_mul]
    by_cases h : m = 0
    · subst h; simp
    · rw [if_neg h]
      obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
        by_contra hall; push Not at hall; exact h (Finsupp.ext hall)
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi)).symm
  change TensorProduct.rid ℂ V ((MvPolynomial.lcoeff ℂ _).lTensor V (ρ.coact v)) = v
  rw [heq]; exact ρ.counit_coact v

lemma hu_isUnipotent : HuGrp.IsUnipotent := by
  intro V _ _ _ _ ρ
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  obtain ⟨N, hN⟩ := ga2_tmul_expand (ρ.coact v₀)
  have hvan : ∀ a b, ¬ (a < N ∧ b < N) → ga2Coeff a b (ρ.coact v₀) = 0 := fun a b hab => by
    conv_lhs => rw [hN]; simp only [map_sum]
    refine Finset.sum_eq_zero fun a' ha' => Finset.sum_eq_zero fun b' hb' => ?_
    rw [Finset.mem_range] at ha' hb'
    rw [ga2Coeff_tmul, ga2_lcoeff_pow,
      if_neg (fun h : a' = a ∧ b' = b => hab ⟨h.1 ▸ ha', h.2 ▸ hb'⟩), zero_smul]
  let _ : DecidableEq V := Classical.decEq V
  let S : Finset (ℕ × ℕ) :=
    (Finset.range N ×ˢ Finset.range N).filter fun ab => ga2Coeff ab.1 ab.2 (ρ.coact v₀) ≠ 0
  have h00 : (0, 0) ∈ S := by
    have h00ne : ga2Coeff 0 0 (ρ.coact v₀) ≠ 0 := by rwa [ga2Coeff_zero_zero]
    have hlt : 0 < N ∧ 0 < N := by by_contra h; exact h00ne (hvan 0 0 h)
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hlt.1, Finset.mem_range.mpr hlt.2⟩, h00ne⟩
  obtain ⟨⟨m₁, m₂⟩, hmS, hmax⟩ := S.exists_max_image (fun ab => ab.1 + ab.2) ⟨(0, 0), h00⟩
  have hne : ga2Coeff m₁ m₂ (ρ.coact v₀) ≠ 0 := (Finset.mem_filter.mp hmS).2
  let w : V := ga2Coeff m₁ m₂ (ρ.coact v₀)
  refine ⟨w, hne, ?_⟩
  obtain ⟨M, hM⟩ := ga2_tmul_expand (ρ.coact w)
  rw [hM]
  have hzero : ∀ j₁ j₂ : ℕ, (j₁ ≠ 0 ∨ j₂ ≠ 0) → ga2Coeff j₁ j₂ (ρ.coact w) = 0 :=
    fun j₁ j₂ hj => by
      rw [ga2_comodule_coeff]
      have hz : ga2Coeff (j₁ + m₁) (j₂ + m₂) (ρ.coact v₀) = 0 := by
        by_contra hnz
        have hlt : j₁ + m₁ < N ∧ j₂ + m₂ < N := by by_contra h; exact hnz (hvan _ _ h)
        have hle := hmax (j₁ + m₁, j₂ + m₂) (Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hlt.1, Finset.mem_range.mpr hlt.2⟩, hnz⟩)
        omega
      rw [hz, smul_zero]
  have hMpos : 0 < M := by
    by_contra h
    have hM0 : M = 0 := by omega
    rw [hM0] at hM
    simp only [Finset.range_zero, Finset.sum_empty] at hM
    have : ga2Coeff 0 0 (ρ.coact w) = 0 := by rw [hM, map_zero]
    rw [ga2Coeff_zero_zero] at this
    exact hne this
  rw [Finset.sum_eq_single 0, Finset.sum_eq_single 0]
  · rw [ga2Coeff_zero_zero, pow_zero, pow_zero, mul_one]
  · intro b _ hb; rw [hzero 0 b (Or.inr hb), TensorProduct.zero_tmul]
  · intro h; exact False.elim (h (Finset.mem_range.mpr hMpos))
  · intro a _ ha; exact Finset.sum_eq_zero fun b _ => by
      rw [hzero a b (Or.inl ha), TensorProduct.zero_tmul]
  · intro h; exact False.elim (h (Finset.mem_range.mpr hMpos))

noncomputable def hrWeight1 : RightComodule HrGrp ℂ where
  coact := (TensorProduct.lid ℂ HrGrp.Coord).symm.toLinearMap.comp
    (LinearMap.toSpanSingleton ℂ HrGrp.Coord (hrX 0))
  counit_coact c := by
    change (Coalgebra.counit (R := ℂ) (A := HrCoord) (c • hrX 0)) • (1 : ℂ) = c
    rw [map_smul, hr_counit 0, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  coassoc c := by
    simp only [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply,
      LinearEquiv.coe_coe, TensorProduct.lid_symm_apply, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, TensorProduct.assoc_tmul, one_smul, map_smul, hr_comul 0,
      Matrix.cons_val_zero]

lemma hr_isReductive : HrGrp.IsReductive := by
  refine ⟨instIsDomainHrCoord, fun N _ _ hNuni => ?_⟩
  apply isTrivial_of_points_trivial
  intro n
  obtain ⟨v, hv, hfix⟩ := hNuni ℂ (restrictComodule N.res hrWeight1)
  have hact := comoduleAct_eq_of_fixed (restrictComodule N.res hrWeight1) hfix n
  rw [comoduleAct_restrict] at hact
  have hcalc : comoduleAct hrWeight1 (mapPoint N.res ℂ n) v = v * n (N.res (hrX 0)) := by
    change (mapPoint N.res ℂ n (v • hrX 0)) • (1 : ℂ) = _
    rw [map_smul, smul_eq_mul, mul_one]; rfl
  rw [hcalc] at hact
  have ht1 : n (N.res (hrX 0)) = 1 := mul_left_cancel₀ hv (hact.trans (mul_one v).symm)
  have hti1 : n (N.res (hrX 1)) = 1 := by
    have : n (N.res (hrX 0)) * n (N.res (hrX 1)) = 1 := by
      have hm : N.res (hrX 0 : HrGrp.Coord) * N.res (hrX 1 : HrGrp.Coord) = 1 := by
        rw [← map_mul N.res];
        exact (congrArg N.res (hr_mul : (hrX 0 : HrGrp.Coord) * hrX 1 = 1)).trans (map_one N.res)
      rw [← map_mul, hm, map_one]
    rwa [ht1, one_mul] at this
  ext a
  obtain ⟨q, rfl⟩ := N.res_surjective a
  have heq : (mapPoint N.res ℂ n) q = HrGrp.onePoint ℂ q :=
    quot_algHom_ext hrMk Ideal.Quotient.mk_surjective (mapPoint N.res ℂ n) (HrGrp.onePoint ℂ)
      (fun i =>
        by fin_cases i <;> (change n (N.res (hrX _)) = algebraMap ℂ ℂ (Coalgebra.counit (R :=
        ℂ) (A := HrGrp.Coord) (hrX _)); rw [hr_counit, map_one]; first | exact ht1 | exact hti1)) q
  simpa [mapPoint, AffineAlgGroup.onePoint, LinearMap.congr_fun N.res.counit_comp q] using heq

noncomputable def gStdComodule (a b c d : Ggrp.Coord)
    (hda : Coalgebra.comul (R := ℂ) a = a ⊗ₜ a + b ⊗ₜ c)
    (hdb : Coalgebra.comul (R := ℂ) b = a ⊗ₜ b + b ⊗ₜ d)
    (hdc : Coalgebra.comul (R := ℂ) c = c ⊗ₜ a + d ⊗ₜ c)
    (hdd : Coalgebra.comul (R := ℂ) d = c ⊗ₜ b + d ⊗ₜ d)
    (hea : Coalgebra.counit (R := ℂ) a = 1) (heb : Coalgebra.counit (R := ℂ) b = 0)
    (hec : Coalgebra.counit (R := ℂ) c = 0) (hed : Coalgebra.counit (R := ℂ) d = 1) :
    RightComodule Ggrp (Fin 2 → ℂ) := by
  let e0 : Fin 2 → ℂ := ![1, 0]
  let e1 : Fin 2 → ℂ := ![0, 1]
  let coact : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) ⊗[ℂ] Ggrp.Coord :=
    { toFun := fun v => e0 ⊗ₜ[ℂ] (v 0 • a + v 1 • b) + e1 ⊗ₜ[ℂ] (v 0 • c + v 1 • d)
      map_add' := fun _ _ => by simp only [Pi.add_apply, add_smul, TensorProduct.tmul_add]; abel
      map_smul' := fun _ _ => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add,
          ← TensorProduct.tmul_smul, mul_smul] }
  refine { coact := coact, counit_coact := fun v => ?_, coassoc := fun v => ?_ }
  · simp only [coact, LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.lTensor_tmul,
      map_smul, hea, heb, hec, hed, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add,
      TensorProduct.rid_tmul]
    ext i; fin_cases i <;> simp [e0, e1]
  · simp only [coact, LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, map_smul, hda, hdb, hdc, hdd, e0, e1, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_smul, zero_smul, TensorProduct.add_tmul,
      TensorProduct.tmul_add, TensorProduct.assoc_tmul, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul', smul_add, TensorProduct.zero_tmul, add_zero, zero_add]
    abel

noncomputable def mkGPoint (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ)
    (h₁ : a₁ * d₁ - b₁ * c₁ = 1) (h₂ : a₂ * d₂ - b₂ * c₂ = 1) : Ggrp.Point ℂ :=
  quotLift gIdeal ![a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂] (lift_rel_le _ _ (by
    rintro _ (rfl | rfl) <;> simp [h₁, h₂]))

lemma sl2_trace_two_of_unipotent_fix (a b c d : ℂ) (hdet : a * d - b * c = 1)
    (v : Fin 2 → ℂ) (hv : v ≠ 0)
    (h0 : a * v 0 + b * v 1 = v 0) (h1 : c * v 0 + d * v 1 = v 1) :
    a + d = 2 := by
  have h1' : (a + d - 2) * v 0 = 0 := by
    linear_combination (1 - d) * h0 + b * h1 + v 0 * hdet
  have h2' : (a + d - 2) * v 1 = 0 := by
    linear_combination (1 - a) * h1 + c * h0 + v 1 * hdet
  by_contra hne
  have hsub : a + d - 2 ≠ 0 := fun h => hne (by linear_combination h)
  apply hv; ext i; fin_cases i
  · exact (mul_eq_zero.mp h1').resolve_left hsub
  · exact (mul_eq_zero.mp h2').resolve_left hsub

lemma g_isReductive : Ggrp.IsReductive := by
  refine ⟨instIsDomainGCoord, fun N hNnorm _ hNuni => ?_⟩
  let ρ₁ : RightComodule Ggrp (Fin 2 → ℂ) :=
    gStdComodule (gX 0) (gX 1) (gX 2) (gX 3) (g_comul 0) (g_comul 1) (g_comul 2) (g_comul 3)
      (g_counit 0) (g_counit 1) (g_counit 2) (g_counit 3)
  let ρ₂ : RightComodule Ggrp (Fin 2 → ℂ) :=
    gStdComodule (gX 4) (gX 5) (gX 6) (gX 7) (g_comul 4) (g_comul 5) (g_comul 6) (g_comul 7)
      (g_counit 4) (g_counit 5) (g_counit 6) (g_counit 7)
  have htr1 : ∀ n : N.grp.Point ℂ, N.incl ℂ n (gX 0) + N.incl ℂ n (gX 3) = 2 := by
    obtain ⟨v, hv, hfix⟩ := hNuni (Fin 2 → ℂ) (restrictComodule N.res ρ₁)
    intro n
    have hact := comoduleAct_eq_of_fixed (restrictComodule N.res ρ₁) hfix n
    rw [comoduleAct_restrict] at hact
    have hg0 : N.incl ℂ n (gX 0) * v 0 + N.incl ℂ n (gX 1) * v 1 = v 0 := by
      simpa [ClosedSubgroup.incl, comoduleAct, ρ₁, gStdComodule, mul_comm] using congrFun hact 0
    have hg1 : N.incl ℂ n (gX 2) * v 0 + N.incl ℂ n (gX 3) * v 1 = v 1 := by
      simpa [ClosedSubgroup.incl, comoduleAct, ρ₁, gStdComodule, mul_comm] using congrFun hact 1
    have hdet : N.incl ℂ n (gX 0) * N.incl ℂ n (gX 3) -
        N.incl ℂ n (gX 1) * N.incl ℂ n (gX 2) = 1 := by
      rw [← map_mul, ← map_mul, ← map_sub, g_det1, map_one]
    exact sl2_trace_two_of_unipotent_fix _ _ _ _ hdet v hv hg0 hg1
  have htr2 : ∀ n : N.grp.Point ℂ, N.incl ℂ n (gX 4) + N.incl ℂ n (gX 7) = 2 := by
    obtain ⟨v, hv, hfix⟩ := hNuni (Fin 2 → ℂ) (restrictComodule N.res ρ₂)
    intro n
    have hact := comoduleAct_eq_of_fixed (restrictComodule N.res ρ₂) hfix n
    rw [comoduleAct_restrict] at hact
    have hg0 : N.incl ℂ n (gX 4) * v 0 + N.incl ℂ n (gX 5) * v 1 = v 0 := by
      simpa [ClosedSubgroup.incl, comoduleAct, ρ₂, gStdComodule, mul_comm] using congrFun hact 0
    have hg1 : N.incl ℂ n (gX 6) * v 0 + N.incl ℂ n (gX 7) * v 1 = v 1 := by
      simpa [ClosedSubgroup.incl, comoduleAct, ρ₂, gStdComodule, mul_comm] using congrFun hact 1
    have hdet : N.incl ℂ n (gX 4) * N.incl ℂ n (gX 7) -
        N.incl ℂ n (gX 5) * N.incl ℂ n (gX 6) = 1 := by
      rw [← map_mul, ← map_mul, ← map_sub, g_det2, map_one]
    exact sl2_trace_two_of_unipotent_fix _ _ _ _ hdet v hv hg0 hg1
  have hconj : ∀ (k ki : Ggrp.Point ℂ), Ggrp.mulPoint k ki = Ggrp.onePoint ℂ →
      ∀ n : N.grp.Point ℂ, ∃ n' : N.grp.Point ℂ,
        N.incl ℂ n' = Ggrp.mulPoint (Ggrp.mulPoint k (N.incl ℂ n)) ki :=
    fun k ki hk n => by
      obtain ⟨n', hn'⟩ := hNnorm ℂ k n
      refine ⟨n', ?_⟩
      calc N.incl ℂ n' = Ggrp.mulPoint (N.incl ℂ n') (Ggrp.onePoint ℂ) :=
              (mulPoint_onePoint Ggrp _).symm
        _ = Ggrp.mulPoint (Ggrp.mulPoint (N.incl ℂ n') k) ki := by
              rw [← hk, mulPoint_assoc]
        _ = Ggrp.mulPoint (Ggrp.mulPoint k (N.incl ℂ n)) ki := by rw [hn']
  have hmv : ∀ (p q : Ggrp.Point ℂ),
      Ggrp.mulPoint p q (gX 0) = p (gX 0) * q (gX 0) + p (gX 1) * q (gX 2) ∧
      Ggrp.mulPoint p q (gX 1) = p (gX 0) * q (gX 1) + p (gX 1) * q (gX 3) ∧
      Ggrp.mulPoint p q (gX 2) = p (gX 2) * q (gX 0) + p (gX 3) * q (gX 2) ∧
      Ggrp.mulPoint p q (gX 3) = p (gX 2) * q (gX 1) + p (gX 3) * q (gX 3) ∧
      Ggrp.mulPoint p q (gX 4) = p (gX 4) * q (gX 4) + p (gX 5) * q (gX 6) ∧
      Ggrp.mulPoint p q (gX 5) = p (gX 4) * q (gX 5) + p (gX 5) * q (gX 7) ∧
      Ggrp.mulPoint p q (gX 6) = p (gX 6) * q (gX 4) + p (gX 7) * q (gX 6) ∧
      Ggrp.mulPoint p q (gX 7) = p (gX 6) * q (gX 5) + p (gX 7) * q (gX 7) :=
    fun p q => by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (rw [mulPoint_apply, g_comul]; simp [gComulVec])
  have hmk : ∀ (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ) (h₁ h₂) (k : Fin 8),
      mkGPoint a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ h₁ h₂ (gX k) =
        (![a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂] : Fin 8 → ℂ) k :=
    fun _ _ _ _ _ _ _ _ _ _ k => MvPolynomial.aeval_X _ k
  have hmk_inv : ∀ (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ)
      (h₁ : a₁ * d₁ - b₁ * c₁ = 1) (h₂ : a₂ * d₂ - b₂ * c₂ = 1),
      Ggrp.mulPoint (mkGPoint a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ h₁ h₂)
        (mkGPoint d₁ (-b₁) (-c₁) a₁ d₂ (-b₂) (-c₂) a₂
          (by linear_combination h₁) (by linear_combination h₂)) =
      Ggrp.onePoint ℂ := fun a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ h₁ h₂ =>
    AlgHom.ext <| quot_algHom_ext gMk Ideal.Quotient.mk_surjective _ _ fun i => by
      change Ggrp.mulPoint _ _ (gX i) =
        algebraMap ℂ ℂ (Coalgebra.counit (R := ℂ) (A := GCoord) (gX i))
      rw [mulPoint_apply, g_comul i, g_counit i]
      fin_cases i <;> simp only [Fin.mk_zero, Fin.reduceFinMk, gComulVec, gCounitVec,
        Matrix.cons_val, map_add, map_one, map_zero, Algebra.TensorProduct.lift_tmul, hmk] <;>
        [linear_combination h₁; ring; ring; linear_combination h₁;
         linear_combination h₂; ring; ring; linear_combination h₂]
  have hc1_zero : ∀ n : N.grp.Point ℂ, N.incl ℂ n (gX 2) = 0 := fun n => by
    obtain ⟨n', hn'⟩ := hconj _ _ (hmk_inv 1 1 0 1 1 0 0 1 (by norm_num) (by norm_num)) n
    have htr := htr1 (N.grp.mulPoint n' n)
    have htr_n := htr1 n
    have hdet_n : N.incl ℂ n (gX 0) * N.incl ℂ n (gX 3) -
        N.incl ℂ n (gX 1) * N.incl ℂ n (gX 2) = 1 := by
      rw [← map_mul, ← map_mul, ← map_sub, g_det1, map_one]
    rw [show N.incl ℂ (N.grp.mulPoint n' n) = Ggrp.mulPoint (N.incl ℂ n') (N.incl ℂ n) from
      mapPoint_mul N.res ℂ n' n, hn'] at htr
    simp only [hmv, hmk, Matrix.cons_val] at htr htr_n hdet_n ⊢
    exact eq_zero_of_pow_eq_zero (n := 2) (by
      linear_combination -htr +
        (N.incl ℂ n (gX 0) + N.incl ℂ n (gX 3) + 2) * htr_n - 2 * hdet_n)
  have hb1_zero : ∀ n : N.grp.Point ℂ, N.incl ℂ n (gX 1) = 0 := fun n => by
    obtain ⟨n', hn'⟩ := hconj _ _ (hmk_inv 0 1 (-1) 0 1 0 0 1 (by norm_num) (by norm_num)) n
    have hc := hc1_zero n'; rw [hn'] at hc
    simp only [hmv, hmk, Matrix.cons_val] at hc ⊢
    linear_combination -hc
  have hc2_zero : ∀ n : N.grp.Point ℂ, N.incl ℂ n (gX 6) = 0 := fun n => by
    obtain ⟨n', hn'⟩ := hconj _ _ (hmk_inv 1 0 0 1 1 1 0 1 (by norm_num) (by norm_num)) n
    have htr := htr2 (N.grp.mulPoint n' n)
    have htr_n := htr2 n
    have hdet_n : N.incl ℂ n (gX 4) * N.incl ℂ n (gX 7) -
        N.incl ℂ n (gX 5) * N.incl ℂ n (gX 6) = 1 := by
      rw [← map_mul, ← map_mul, ← map_sub, g_det2, map_one]
    rw [show N.incl ℂ (N.grp.mulPoint n' n) = Ggrp.mulPoint (N.incl ℂ n') (N.incl ℂ n) from
      mapPoint_mul N.res ℂ n' n, hn'] at htr
    simp only [hmv, hmk, Matrix.cons_val] at htr htr_n hdet_n ⊢
    exact eq_zero_of_pow_eq_zero (n := 2) (by
      linear_combination -htr +
        (N.incl ℂ n (gX 4) + N.incl ℂ n (gX 7) + 2) * htr_n - 2 * hdet_n)
  have hb2_zero : ∀ n : N.grp.Point ℂ, N.incl ℂ n (gX 5) = 0 := fun n => by
    obtain ⟨n', hn'⟩ := hconj _ _ (hmk_inv 1 0 0 1 0 1 (-1) 0 (by norm_num) (by norm_num)) n
    have hc := hc2_zero n'; rw [hn'] at hc
    simp only [hmv, hmk, Matrix.cons_val] at hc ⊢
    linear_combination -hc
  apply isTrivial_of_points_trivial
  intro n
  have hg : N.incl ℂ n = Ggrp.onePoint ℂ := by
    have hb1 := hb1_zero n; have hc1 := hc1_zero n
    have hb2 := hb2_zero n; have hc2 := hc2_zero n
    have ht1 := htr1 n; have ht2 := htr2 n
    have hd1 : N.incl ℂ n (gX 0) * N.incl ℂ n (gX 3) -
        N.incl ℂ n (gX 1) * N.incl ℂ n (gX 2) = 1 := by
      rw [← map_mul, ← map_mul, ← map_sub, g_det1, map_one]
    have hd2 : N.incl ℂ n (gX 4) * N.incl ℂ n (gX 7) -
        N.incl ℂ n (gX 5) * N.incl ℂ n (gX 6) = 1 := by
      rw [← map_mul, ← map_mul, ← map_sub, g_det2, map_one]
    have ha1 : N.incl ℂ n (gX 0) = 1 := sub_eq_zero.mp <| eq_zero_of_pow_eq_zero (n := 2) <| by
      rw [hb1, hc1] at hd1; linear_combination N.incl ℂ n (gX 0) * ht1 - hd1
    have hdd1 : N.incl ℂ n (gX 3) = 1 := by linear_combination ht1 - ha1
    have ha2 : N.incl ℂ n (gX 4) = 1 := sub_eq_zero.mp <| eq_zero_of_pow_eq_zero (n := 2) <| by
      rw [hb2, hc2] at hd2; linear_combination N.incl ℂ n (gX 4) * ht2 - hd2
    have hdd2 : N.incl ℂ n (gX 7) = 1 := by linear_combination ht2 - ha2
    refine AlgHom.ext <| quot_algHom_ext gMk Ideal.Quotient.mk_surjective _ _ fun i => ?_
    change N.incl ℂ n (gX i) = algebraMap ℂ ℂ (Coalgebra.counit (R := ℂ) (A := GCoord) (gX i))
    rw [g_counit i]
    fin_cases i <;> simp [gCounitVec, ha1, hb1, hc1, hdd1, ha2, hb2, hc2, hdd2]
  ext a
  obtain ⟨q, rfl⟩ := N.res_surjective a
  simpa [ClosedSubgroup.incl, mapPoint, AffineAlgGroup.onePoint,
    LinearMap.congr_fun N.res.counit_comp q] using AlgHom.congr_fun hg q

noncomputable def bIdeal : Ideal (MvPolynomial (Fin 6) ℂ) :=
  Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1 - 1, MvPolynomial.X 3 * MvPolynomial.X 4 - 1}

abbrev BCoord : Type := MvPolynomial (Fin 6) ℂ ⧸ bIdeal

noncomputable def bMk : MvPolynomial (Fin 6) ℂ →ₐ[ℂ] BCoord := Ideal.Quotient.mkₐ ℂ bIdeal

noncomputable def bX (i : Fin 6) : BCoord := bMk (MvPolynomial.X i)

lemma b_mul1 : bX 0 * bX 1 = 1 :=
  sub_eq_zero.mp (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inl rfl)))

lemma b_mul2 : bX 3 * bX 4 = 1 :=
  sub_eq_zero.mp (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inr rfl)))

local instance instIsDomainBCoord : IsDomain BCoord := by
  let HBase : Type := HCoord
  let _ : CommRing HBase := Ideal.Quotient.commRing hIdeal
  have : IsDomain HBase := instIsDomainHCoord
  let J : Ideal (MvPolynomial (Fin 2) HBase) :=
    Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1 - 1}
  have : IsDomain (MvPolynomial (Fin 2) HBase ⧸ J) := isDomain_laurent_quot HBase
  let qJ := Ideal.Quotient.mk J
  let toJ : BCoord →ₐ[ℂ] (MvPolynomial (Fin 2) HBase ⧸ J) :=
    quotLift bIdeal
      ![qJ (MvPolynomial.C (hX 0)), qJ (MvPolynomial.C (hX 1)), qJ (MvPolynomial.C (hX 2)),
        qJ (MvPolynomial.X 0), qJ (MvPolynomial.X 1), qJ (MvPolynomial.C (hX 3))]
      (Ideal.span_le.mpr (by
        rintro _ (rfl | rfl)
        · change MvPolynomial.aeval _ _ = 0
          simp only [map_sub, map_mul, map_one, MvPolynomial.aeval_X, Matrix.cons_val]
          rw [← map_mul, ← map_mul, h_mul, map_one, map_one, sub_self]
        · change MvPolynomial.aeval _ _ = 0
          simp only [map_sub, map_mul, map_one, MvPolynomial.aeval_X, Matrix.cons_val]
          rw [← map_mul, ← map_one qJ, ← map_sub]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)))
  let baseB : HBase →+* BCoord :=
    (quotLift hIdeal ![bX 0, bX 1, bX 2, bX 5] (lift_rel_le _ _ (by
      rintro _ rfl; simp [b_mul1]))).toRingHom
  let fromJ : (MvPolynomial (Fin 2) HBase ⧸ J) →+* BCoord :=
    Ideal.Quotient.lift J (MvPolynomial.eval₂Hom baseB ![bX 3, bX 4]) (fun _ ha =>
      (Ideal.span_le (I := RingHom.ker (MvPolynomial.eval₂Hom baseB ![bX 3, bX 4]))).mpr
        (by rintro _ rfl; exact eval₂_unit_rel baseB ![bX 3, bX 4] 0 1 b_mul2) ha)
  have hli : Function.LeftInverse fromJ toJ.toRingHom := by
    have hc : fromJ.comp (toJ.toRingHom.comp bMk.toRingHom) = bMk.toRingHom := by
      apply MvPolynomial.ringHom_ext'
      · ext c
        have h0 : toJ (bMk (MvPolynomial.C c)) = qJ (MvPolynomial.C (algebraMap ℂ HCoord c)) := by
          rw [MvPolynomial.C_eq_algebraMap, bMk.commutes, toJ.commutes]; rfl
        have h1 : fromJ (qJ (MvPolynomial.C (algebraMap ℂ HCoord c))) = bMk (MvPolynomial.C c) :=
          (MvPolynomial.eval₂Hom_C baseB ![bX 3, bX 4] _).trans
            ((quotLift hIdeal ![bX 0, bX 1, bX 2, bX 5] _).commutes c)
        exact (congrArg fromJ h0).trans h1
      · intro i
        let tv : Fin 6 → (MvPolynomial (Fin 2) HBase ⧸ J) :=
          ![qJ (MvPolynomial.C (hX 0)), qJ (MvPolynomial.C (hX 1)), qJ (MvPolynomial.C (hX 2)),
            qJ (MvPolynomial.X 0), qJ (MvPolynomial.X 1), qJ (MvPolynomial.C (hX 3))]
        have ht : toJ (bMk (MvPolynomial.X i)) = tv i := MvPolynomial.aeval_X tv i
        refine (congrArg fromJ ht).trans ?_
        fin_cases i
        · exact (MvPolynomial.eval₂Hom_C baseB ![bX 3, bX 4] _).trans (MvPolynomial.aeval_X _ 0)
        · exact (MvPolynomial.eval₂Hom_C baseB ![bX 3, bX 4] _).trans (MvPolynomial.aeval_X _ 1)
        · exact (MvPolynomial.eval₂Hom_C baseB ![bX 3, bX 4] _).trans (MvPolynomial.aeval_X _ 2)
        · exact MvPolynomial.eval₂Hom_X' baseB ![bX 3, bX 4] 0
        · exact MvPolynomial.eval₂Hom_X' baseB ![bX 3, bX 4] 1
        · exact (MvPolynomial.eval₂Hom_C baseB ![bX 3, bX 4] _).trans (MvPolynomial.aeval_X _ 3)
    intro q; obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact RingHom.congr_fun hc p
  exact Function.Injective.isDomain toJ.toRingHom hli.injective

noncomputable abbrev bHopf : HopfAlgebra ℂ BCoord := by
  let d : Fin 6 → BCoord ⊗[ℂ] BCoord :=
    ![bX 0 ⊗ₜ bX 0, bX 1 ⊗ₜ bX 1, bX 2 ⊗ₜ bX 1 + bX 0 ⊗ₜ bX 2,
      bX 3 ⊗ₜ bX 3, bX 4 ⊗ₜ bX 4, bX 5 ⊗ₜ bX 4 + bX 3 ⊗ₜ bX 5]
  let e : Fin 6 → ℂ := ![1, 1, 0, 1, 1, 0]
  let s : Fin 6 → BCoord := ![bX 1, bX 0, -bX 2, bX 4, bX 3, -bX 5]
  let Δ := quotLift bIdeal d (lift_rel_le _ _ (by
    rintro _ (rfl | rfl)
    · exact aeval_unit_rel d 0 1 ((Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans
        (by rw [b_mul1, Algebra.TensorProduct.one_def]))
    · exact aeval_unit_rel d 3 4 ((Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans
        (by rw [b_mul2, Algebra.TensorProduct.one_def]))))
  let ε := quotLift bIdeal e (lift_rel_le _ _ (by
    rintro _ (rfl | rfl) <;> simp [e]))
  let S := quotLift bIdeal s (lift_rel_le _ _ (by
    rintro _ (rfl | rfl)
    · change MvPolynomial.aeval s _ = 0
      simp only [s, map_sub, map_mul, map_one, MvPolynomial.aeval_X, Matrix.cons_val]
      linear_combination b_mul1
    · change MvPolynomial.aeval s _ = 0
      simp only [s, map_sub, map_mul, map_one, MvPolynomial.aeval_X, Matrix.cons_val]
      linear_combination b_mul2))
  have hΔ : ∀ i, Δ (bX i) = d i := quotLift_mk bIdeal d _
  have hε : ∀ i, ε (bX i) = e i := quotLift_mk bIdeal e _
  have hS : ∀ i, S (bX i) = s i := quotLift_mk bIdeal s _
  refine mkHopfOnGen bMk Ideal.Quotient.mk_surjective Δ ε S
    (fun i => by
      rw [show bMk (MvPolynomial.X i) = bX i from rfl]
      fin_cases i <;>
        simp only [Fin.mk_zero, Fin.reduceFinMk, hΔ, d, Matrix.cons_val, map_add,
          Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
          TensorProduct.tmul_add, TensorProduct.add_tmul] <;>
        simp only [algAssoc_tmul] <;> abel)
    (fun i => by rw [show bMk (MvPolynomial.X i) = bX i from rfl]; fin_cases i <;> simp [hΔ, hε, d,
      e])
    (fun i => by rw [show bMk (MvPolynomial.X i) = bX i from rfl]; fin_cases i <;> simp [hΔ, hε, d,
      e])
    (fun i => by
      rw [show bMk (MvPolynomial.X i) = bX i from rfl]
      fin_cases i <;>
        simp only [Fin.mk_zero, Fin.reduceFinMk, hΔ, hε, hS, d, e, s, Matrix.cons_val,
          map_add, map_one, map_zero, Algebra.TensorProduct.lift_tmul, AlgHom.id_apply] <;>
        [linear_combination b_mul1; linear_combination b_mul1; ring;
         linear_combination b_mul2; linear_combination b_mul2; ring])
    (fun i => by
      rw [show bMk (MvPolynomial.X i) = bX i from rfl]
      fin_cases i <;>
        simp only [Fin.mk_zero, Fin.reduceFinMk, hΔ, hε, hS, d, e, s, Matrix.cons_val,
          map_add, map_one, map_zero, Algebra.TensorProduct.lift_tmul, AlgHom.id_apply] <;>
        [linear_combination b_mul1; linear_combination b_mul1; ring;
         linear_combination b_mul2; linear_combination b_mul2; ring])

noncomputable local instance instHopfBCoord : HopfAlgebra ℂ BCoord := bHopf
local instance instFTBCoord : Algebra.FiniteType ℂ BCoord :=
  Algebra.FiniteType.of_surjective bMk Ideal.Quotient.mk_surjective
noncomputable abbrev BGrp : AffineAlgGroup := { Coord := BCoord }

lemma b_comul (i : Fin 6) :
    Coalgebra.comul (R := ℂ) (A := BGrp.Coord) (bX i) =
      (![bX 0 ⊗ₜ bX 0, bX 1 ⊗ₜ bX 1, bX 2 ⊗ₜ bX 1 + bX 0 ⊗ₜ bX 2,
        bX 3 ⊗ₜ bX 3, bX 4 ⊗ₜ bX 4, bX 5 ⊗ₜ bX 4 + bX 3 ⊗ₜ bX 5] :
        Fin 6 → BCoord ⊗[ℂ] BCoord) i :=
  MvPolynomial.aeval_X _ i
lemma b_counit (i : Fin 6) :
    Coalgebra.counit (R := ℂ) (A := BGrp.Coord) (bX i) = (![1, 1, 0, 1, 1, 0] : Fin 6 → ℂ) i := by
  fin_cases i <;> exact MvPolynomial.aeval_X (![1, 1, 0, 1, 1, 0] : Fin 6 → ℂ) _

noncomputable def bResVec : Fin 8 → BGrp.Coord :=
  ![bX 1, 0, bX 2, bX 0, bX 4, 0, bX 5, bX 3]

noncomputable def bResAlg : Ggrp.Coord →ₐ[ℂ] BGrp.Coord :=
  quotLift gIdeal bResVec (lift_rel_le _ _ (by
    rintro _ (rfl | rfl)
    · exact aeval_det_rel bResVec 0 1 2 3 (by
        change bX 1 * bX 0 - 0 * bX 2 = 1; rw [zero_mul, sub_zero, mul_comm]; exact b_mul1)
    · exact aeval_det_rel bResVec 4 5 6 7 (by
        change bX 4 * bX 3 - 0 * bX 5 = 1; rw [zero_mul, sub_zero, mul_comm]; exact b_mul2)))

noncomputable abbrev BSub : ClosedSubgroup Ggrp :=
  have hd : ∀ i : Fin 8,
      Coalgebra.comul (R := ℂ) (A := BGrp.Coord) (bResAlg (gMk (MvPolynomial.X i))) =
        Algebra.TensorProduct.map bResAlg bResAlg
          (Coalgebra.comul (R := ℂ) (A := Ggrp.Coord) (gMk (MvPolynomial.X i))) := fun i => by
    have hφ : ∀ k, bResAlg (gX k) = bResVec k := MvPolynomial.aeval_X bResVec
    change Coalgebra.comul (R := ℂ) (A := BGrp.Coord) (bResAlg (gX i)) =
      Algebra.TensorProduct.map bResAlg bResAlg (Coalgebra.comul (R := ℂ) (A := Ggrp.Coord) (gX i))
    rw [hφ i, g_comul i]
    have hd0 := b_comul 0; have hd1 := b_comul 1; have hd2 := b_comul 2
    have hd3 := b_comul 3; have hd4 := b_comul 4; have hd5 := b_comul 5
    fin_cases i <;> simp [bResVec, gComulVec, hφ, hd0, hd1, hd2, hd3, hd4, hd5]
  have he : ∀ i : Fin 8,
      Coalgebra.counit (R := ℂ) (A := BGrp.Coord) (bResAlg (gMk (MvPolynomial.X i))) =
        Coalgebra.counit (R := ℂ) (A := Ggrp.Coord) (gMk (MvPolynomial.X i)) := fun i => by
    have h1 : bResAlg (gX i) = bResVec i := MvPolynomial.aeval_X bResVec i
    change Coalgebra.counit (R := ℂ) (A := BGrp.Coord) (bResAlg (gX i)) =
      Coalgebra.counit (R := ℂ) (A := Ggrp.Coord) (gX i)
    rw [h1, g_counit i]
    have he0 := b_counit 0; have he1 := b_counit 1; have he2 := b_counit 2
    have he3 := b_counit 3; have he4 := b_counit 4; have he5 := b_counit 5
    fin_cases i <;> simp [bResVec, gCounitVec, he0, he1, he2, he3, he4, he5]
  { grp := BGrp
    res := mkBialgHomOnGen (Q := Ggrp.Coord) (B :=
      BGrp.Coord) gMk Ideal.Quotient.mk_surjective bResAlg hd he
    res_surjective := mkBialgHomOnGen_surj (Q := Ggrp.Coord) (B :=
      BGrp.Coord) gMk Ideal.Quotient.mk_surjective bMk Ideal.Quotient.mk_surjective bResAlg hd he
      ![3, 0, 2, 7, 4, 6]
      (fun k => by
        fin_cases k
        · exact MvPolynomial.aeval_X bResVec 3
        · exact MvPolynomial.aeval_X bResVec 0
        · exact MvPolynomial.aeval_X bResVec 2
        · exact MvPolynomial.aeval_X bResVec 7
        · exact MvPolynomial.aeval_X bResVec 4
        · exact MvPolynomial.aeval_X bResVec 6) }

lemma bSub_res (i : Fin 8) : BSub.res (gX i) = bResVec i := MvPolynomial.aeval_X bResVec i

noncomputable abbrev TrivGrp : AffineAlgGroup := { Coord := ℂ }

lemma hu_isCommutative : HuGrp.IsCommutative := by
  have heq : (Algebra.TensorProduct.comm ℂ HuGrp.Coord HuGrp.Coord).toAlgHom.comp
      (Bialgebra.comulAlgHom ℂ HuGrp.Coord) = Bialgebra.comulAlgHom ℂ HuGrp.Coord :=
    MvPolynomial.algHom_ext fun i => by
      change TensorProduct.comm ℂ _ _ (Coalgebra.comul (MvPolynomial.X i)) =
        Coalgebra.comul (MvPolynomial.X i); rw [hu_comul]
      simp [add_comm]
  exact fun a => AlgHom.congr_fun heq a

lemma hu_isSolvable : OMA.S_mo_442763.IsSolvable HuGrp := by
  let trivSub : ClosedSubgroup HuGrp :=
    { grp := TrivGrp
      res := mkBialgHomOnGen (AlgHom.id ℂ HuCoord) Function.surjective_id
        (Bialgebra.counitAlgHom ℂ HuGrp.Coord)
        (fun i => by
          change Coalgebra.comul (R := ℂ) (A := ℂ) (Coalgebra.counit (MvPolynomial.X i : HuCoord)) =
            Algebra.TensorProduct.map (Bialgebra.counitAlgHom ℂ HuCoord)
              (Bialgebra.counitAlgHom ℂ HuCoord) (Coalgebra.comul (MvPolynomial.X i : HuCoord))
          simp [hu_counit, hu_comul])
        (fun i => by
          change Coalgebra.counit (R := ℂ) (A :=
            ℂ) (Coalgebra.counit (MvPolynomial.X i : HuCoord)) =
            Coalgebra.counit (MvPolynomial.X i : HuCoord)
          simp [hu_counit])
      res_surjective := fun c => ⟨algebraMap ℂ HuCoord c,
        (Bialgebra.counitAlgHom ℂ HuCoord).commutes c⟩ }
  refine OMA.S_mo_442763.IsSolvable.ext trivSub HuGrp (BialgHom.id ℂ HuGrp.Coord)
    (fun R _ _ g n => ⟨n, mulPoint_comm_of_isCommutative hu_isCommutative g (trivSub.incl R n)⟩)
    hu_isCommutative Function.injective_id ?_
    (OMA.S_mo_442763.IsSolvable.trivial TrivGrp fun c => ⟨c, rfl⟩)
  intro R _ _ g
  refine ⟨fun hg => ⟨Algebra.ofId ℂ R, hg.symm⟩, fun ⟨n, hn⟩ => ?_⟩
  rw [← hn]
  have : n = Algebra.ofId ℂ R := AlgHom.ext fun c => n.commutes c
  rw [this]; rfl

noncomputable def gm2Ideal : Ideal (MvPolynomial (Fin 4) ℂ) :=
  Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1 - 1, MvPolynomial.X 2 * MvPolynomial.X 3 - 1}

abbrev Gm2Coord : Type := MvPolynomial (Fin 4) ℂ ⧸ gm2Ideal

noncomputable def gm2Mk : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] Gm2Coord := Ideal.Quotient.mkₐ ℂ gm2Ideal

noncomputable def gm2X (i : Fin 4) : Gm2Coord := gm2Mk (MvPolynomial.X i)

lemma gm2_mul1 : gm2X 0 * gm2X 1 = 1 :=
  sub_eq_zero.mp (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inl rfl)))

lemma gm2_mul2 : gm2X 2 * gm2X 3 = 1 :=
  sub_eq_zero.mp (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inr rfl)))

noncomputable def gm2ToB : Gm2Coord →ₐ[ℂ] BCoord :=
  quotLift gm2Ideal ![bX 0, bX 1, bX 3, bX 4] (lift_rel_le _ _ (by
    rintro _ (rfl | rfl) <;> simp [b_mul1, b_mul2]))

lemma gm2ToB_injective : Function.Injective gm2ToB := by
  let ret : BCoord →ₐ[ℂ] Gm2Coord :=
    quotLift bIdeal ![gm2X 0, gm2X 1, 0, gm2X 2, gm2X 3, 0] (lift_rel_le _ _ (by
      rintro _ (rfl | rfl) <;> simp [gm2_mul1, gm2_mul2]))
  exact (Function.LeftInverse.injective
    (g := ret) (quot_algHom_ext gm2Mk Ideal.Quotient.mk_surjective
      (ret.comp gm2ToB) (AlgHom.id ℂ _) fun i => by
        have h1 : ∀ k, gm2ToB (gm2X k) = (![bX 0, bX 1, bX 3, bX 4] : Fin 4 → BCoord) k :=
          MvPolynomial.aeval_X _
        have h2 : ∀ k, ret (bX k) = (![gm2X 0, gm2X 1, 0, gm2X 2, gm2X 3, 0] : Fin
            6 → Gm2Coord) k :=
          MvPolynomial.aeval_X _
        change ret (gm2ToB (gm2X i)) = gm2X i; rw [h1 i]; fin_cases i <;> simp [h2]))

local instance instIsDomainGm2Coord : IsDomain Gm2Coord :=
  isDomain_of_injective_ringHom gm2ToB.toRingHom gm2ToB_injective

noncomputable abbrev gm2Hopf : HopfAlgebra ℂ Gm2Coord := by
  let d : Fin 4 → Gm2Coord ⊗[ℂ] Gm2Coord :=
    ![gm2X 0 ⊗ₜ gm2X 0, gm2X 1 ⊗ₜ gm2X 1, gm2X 2 ⊗ₜ gm2X 2, gm2X 3 ⊗ₜ gm2X 3]
  let e : Fin 4 → ℂ := ![1, 1, 1, 1]
  let s : Fin 4 → Gm2Coord := ![gm2X 1, gm2X 0, gm2X 3, gm2X 2]
  let Δ := quotLift gm2Ideal d (lift_rel_le _ _ (by
    rintro _ (rfl | rfl)
    · exact aeval_unit_rel d 0 1 ((Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans
        (by rw [gm2_mul1, Algebra.TensorProduct.one_def]))
    · exact aeval_unit_rel d 2 3 ((Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans
        (by rw [gm2_mul2, Algebra.TensorProduct.one_def]))))
  let ε := quotLift gm2Ideal e (lift_rel_le _ _ (by
    rintro _ (rfl | rfl) <;> simp [e]))
  let S := quotLift gm2Ideal s (lift_rel_le _ _ (by
    rintro _ (rfl | rfl)
    · change MvPolynomial.aeval s _ = 0
      simp only [s, map_sub, map_mul, map_one, MvPolynomial.aeval_X, Matrix.cons_val]
      linear_combination gm2_mul1
    · change MvPolynomial.aeval s _ = 0
      simp only [s, map_sub, map_mul, map_one, MvPolynomial.aeval_X, Matrix.cons_val]
      linear_combination gm2_mul2))
  have hΔ : ∀ i, Δ (gm2X i) = d i := quotLift_mk gm2Ideal d _
  have hε : ∀ i, ε (gm2X i) = e i := quotLift_mk gm2Ideal e _
  have hS : ∀ i, S (gm2X i) = s i := quotLift_mk gm2Ideal s _
  refine mkHopfOnGen gm2Mk Ideal.Quotient.mk_surjective Δ ε S
    (fun i => by rw [show gm2Mk (MvPolynomial.X i) = gm2X i from rfl]; fin_cases i <;> simp [hΔ, d])
    (fun i => by rw [show gm2Mk (MvPolynomial.X i) = gm2X i from rfl]; fin_cases i <;> simp [hΔ, hε,
      d, e])
    (fun i => by rw [show gm2Mk (MvPolynomial.X i) = gm2X i from rfl]; fin_cases i <;> simp [hΔ, hε,
      d, e])
    (fun i => by
      rw [show gm2Mk (MvPolynomial.X i) = gm2X i from rfl]
      fin_cases i <;>
        simp only [Fin.mk_zero, Fin.reduceFinMk, hΔ, hε, hS, d, e, s, Matrix.cons_val,
          map_one, Algebra.TensorProduct.lift_tmul, AlgHom.id_apply] <;>
        [linear_combination gm2_mul1; linear_combination gm2_mul1;
         linear_combination gm2_mul2; linear_combination gm2_mul2])
    (fun i => by
      rw [show gm2Mk (MvPolynomial.X i) = gm2X i from rfl]
      fin_cases i <;>
        simp only [Fin.mk_zero, Fin.reduceFinMk, hΔ, hε, hS, d, e, s, Matrix.cons_val,
          map_one, Algebra.TensorProduct.lift_tmul, AlgHom.id_apply] <;>
        [linear_combination gm2_mul1; linear_combination gm2_mul1;
         linear_combination gm2_mul2; linear_combination gm2_mul2])

noncomputable local instance instHopfGm2Coord : HopfAlgebra ℂ Gm2Coord := gm2Hopf
local instance instFTGm2Coord : Algebra.FiniteType ℂ Gm2Coord :=
  Algebra.FiniteType.of_surjective gm2Mk Ideal.Quotient.mk_surjective
noncomputable abbrev Gm2Grp : AffineAlgGroup := { Coord := Gm2Coord }

lemma gm2_comul (i : Fin 4) :
    Coalgebra.comul (R := ℂ) (A := Gm2Grp.Coord) (gm2X i) =
      (![gm2X 0 ⊗ₜ gm2X 0, gm2X 1 ⊗ₜ gm2X 1, gm2X 2 ⊗ₜ gm2X 2, gm2X 3 ⊗ₜ gm2X 3] :
        Fin 4 → Gm2Coord ⊗[ℂ] Gm2Coord) i :=
  MvPolynomial.aeval_X _ i
lemma gm2_counit (i : Fin 4) :
    Coalgebra.counit (R := ℂ) (A := Gm2Grp.Coord) (gm2X i) = 1 := by
  fin_cases i <;> exact MvPolynomial.aeval_X (![1, 1, 1, 1] : Fin 4 → ℂ) _

lemma b_isSolvable : OMA.S_mo_442763.IsSolvable BGrp := by
  let fu : Fin 6 → HuGrp.Coord := ![1, 1, MvPolynomial.X 0, 1, 1, MvPolynomial.X 1]
  let φu : BGrp.Coord →ₐ[ℂ] HuGrp.Coord := quotLift bIdeal fu (lift_rel_le _ _ (by
    rintro _ (rfl | rfl) <;> simp [fu]))
  let N : ClosedSubgroup BGrp :=
    { grp := HuGrp
      res := mkBialgHomOnGen bMk Ideal.Quotient.mk_surjective φu
        (fun i => by
          have hφ' : ∀ k, φu (bX k) = fu k := MvPolynomial.aeval_X fu
          change Coalgebra.comul (R := ℂ) (A := HuGrp.Coord) (φu (bX i)) =
            Algebra.TensorProduct.map φu φu (Coalgebra.comul (R := ℂ) (A := BGrp.Coord) (bX i))
          rw [hφ' i, b_comul i]
          have hc1 : Coalgebra.comul (R := ℂ) (A := HuGrp.Coord) (1 : HuGrp.Coord) = 1 ⊗ₜ[ℂ] 1 :=
            Bialgebra.comul_one
          fin_cases i <;> simp [hφ', fu, hu_comul, hc1])
        (fun i => by
          have hφ : φu (bX i) = fu i := MvPolynomial.aeval_X fu i
          change Coalgebra.counit (R := ℂ) (A := HuGrp.Coord) (φu (bX i)) =
            Coalgebra.counit (R := ℂ) (A := BGrp.Coord) (bX i)
          rw [hφ, b_counit i]
          have he1 : Coalgebra.counit (R := ℂ) (A := HuGrp.Coord) (1 : HuGrp.Coord) = 1 :=
            Bialgebra.counit_one
          fin_cases i <;> simp [fu, hu_counit, he1])
      res_surjective := fun p => by
        let lp : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 6) ℂ :=
          MvPolynomial.aeval ![MvPolynomial.X 2, MvPolynomial.X 5]
        have heq : (φu.comp bMk).comp lp = AlgHom.id ℂ _ := MvPolynomial.algHom_ext fun i => by
          fin_cases i <;> (simp only [Fin.mk_zero, Fin.reduceFinMk, AlgHom.comp_apply, lp,
            MvPolynomial.aeval_X, Matrix.cons_val]; exact MvPolynomial.aeval_X fu _)
        exact ⟨bMk (lp p), AlgHom.congr_fun heq p⟩ }
  let pB : BialgHom ℂ Gm2Grp.Coord BGrp.Coord :=
    mkBialgHomOnGen gm2Mk Ideal.Quotient.mk_surjective gm2ToB
      (fun i => by
        have hφ' : ∀ k, gm2ToB (gm2X k) = (![bX 0, bX 1, bX 3, bX 4] : Fin 4 → BCoord) k :=
          MvPolynomial.aeval_X _
        change Coalgebra.comul (R := ℂ) (A := BGrp.Coord) (gm2ToB (gm2X i)) =
          Algebra.TensorProduct.map (gm2ToB : Gm2Grp.Coord →ₐ[ℂ] BGrp.Coord)
            (gm2ToB : Gm2Grp.Coord →ₐ[ℂ] BGrp.Coord)
            (Coalgebra.comul (R := ℂ) (A := Gm2Grp.Coord) (gm2X i))
        rw [hφ' i, gm2_comul i]
        have hd0 := b_comul 0; have hd1 := b_comul 1; have hd3 := b_comul 3; have hd4 := b_comul 4
        fin_cases i <;> simp [hφ', hd0, hd1, hd3, hd4])
      (fun i => by
        have hφ' : ∀ k, gm2ToB (gm2X k) = (![bX 0, bX 1, bX 3, bX 4] : Fin 4 → BCoord) k :=
          MvPolynomial.aeval_X _
        change Coalgebra.counit (R := ℂ) (A := BGrp.Coord) (gm2ToB (gm2X i)) =
          Coalgebra.counit (R := ℂ) (A := Gm2Grp.Coord) (gm2X i)
        rw [hφ' i, gm2_counit i]
        have he0 := b_counit 0; have he1 := b_counit 1; have he3 := b_counit 3; have he4 :=
            b_counit 4
        fin_cases i <;> simp [he0, he1, he3, he4])
  have hGm2Comm : Gm2Grp.IsCommutative := by
    let cAlg : Gm2Coord ⊗[ℂ] Gm2Coord →ₐ[ℂ] Gm2Coord ⊗[ℂ] Gm2Coord :=
      Algebra.TensorProduct.lift
        (Algebra.TensorProduct.includeRight (R := ℂ) (A := Gm2Coord) (B := Gm2Coord))
        (Algebra.TensorProduct.includeLeft)
        (fun a b => by
          change (1 ⊗ₜ[ℂ] a) * (b ⊗ₜ[ℂ] 1) = (b ⊗ₜ[ℂ] 1) * (1 ⊗ₜ[ℂ] a)
          simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one])
    have hce : ∀ z, (TensorProduct.comm ℂ Gm2Coord Gm2Coord) z = cAlg z := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        change b ⊗ₜ[ℂ] a = (1 ⊗ₜ[ℂ] a) * (b ⊗ₜ[ℂ] 1)
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    intro q; rw [hce]
    let lhs : MvPolynomial (Fin 4) ℂ →+* Gm2Coord ⊗[ℂ] Gm2Coord :=
      (cAlg.comp (Bialgebra.comulAlgHom ℂ Gm2Coord)).toRingHom.comp gm2Mk.toRingHom
    let rhs : MvPolynomial (Fin 4) ℂ →+* Gm2Coord ⊗[ℂ] Gm2Coord :=
      (Bialgebra.comulAlgHom ℂ Gm2Coord).toRingHom.comp gm2Mk.toRingHom
    have heq : lhs = rhs := by
      apply MvPolynomial.ringHom_ext'
      · ext c
        change cAlg ((Bialgebra.comulAlgHom ℂ Gm2Coord) (algebraMap ℂ Gm2Coord c)) =
          (Bialgebra.comulAlgHom ℂ Gm2Coord) (algebraMap ℂ Gm2Coord c)
        simp only [AlgHom.commutes]
      · intro i
        change cAlg (Coalgebra.comul (R := ℂ) (A := Gm2Coord) (gm2X i)) =
          Coalgebra.comul (R := ℂ) (A := Gm2Coord) (gm2X i)
        rw [gm2_comul i]; fin_cases i <;> simp [cAlg]
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact RingHom.congr_fun heq p
  refine OMA.S_mo_442763.IsSolvable.ext N Gm2Grp pB ?_ hGm2Comm gm2ToB_injective ?_ hu_isSolvable
  · intro R _ _ (g : BGrp.Point R) (n : HuGrp.Point R)
    have h1 : g (bX 0) * g (bX 1) = 1 := by
      have hm1 : (bX 0 : BGrp.Coord) * bX 1 = 1 := b_mul1; rw [← map_mul, hm1, map_one]
    have h2 : g (bX 3) * g (bX 4) = 1 := by
      have hm2 : (bX 3 : BGrp.Coord) * bX 4 = 1 := b_mul2; rw [← map_mul, hm2, map_one]
    let n' : HuGrp.Point R := MvPolynomial.aeval
      ![g (bX 0) ^ 2 * n (MvPolynomial.X 0), g (bX 3) ^ 2 * n (MvPolynomial.X 1)]
    have hinc : ∀ (u : HuGrp.Point R) (k : Fin 6), N.incl R u (bX k) = u (fu k) :=
      fun u k => congrArg u (MvPolynomial.aeval_X fu k)
    have hm : ∀ (p q : BGrp.Point R) (k : Fin 6), BGrp.mulPoint p q (bX k) =
        Algebra.TensorProduct.lift p q (fun _ _ => Commute.all _ _)
          (Coalgebra.comul (R := ℂ) (A := BGrp.Coord) (bX k)) := fun _ _ _ => rfl
    refine ⟨n', AlgHom.ext <| quot_algHom_ext bMk Ideal.Quotient.mk_surjective _ _ fun i => ?_⟩
    change BGrp.mulPoint g (N.incl R n) (bX i) = BGrp.mulPoint (N.incl R n') g (bX i)
    rw [hm, hm, b_comul i]
    fin_cases i <;> simp only [Fin.mk_zero, Fin.reduceFinMk, Matrix.cons_val, map_add,
      Algebra.TensorProduct.lift_tmul, hinc, fu, map_one, n'] <;>
      try (rw [MvPolynomial.aeval_X]; simp only [Matrix.cons_val])
    · ring
    · ring
    · linear_combination -g (bX 0) * n (MvPolynomial.X 0) * h1
    · ring
    · ring
    · linear_combination -g (bX 3) * n (MvPolynomial.X 1) * h2
  · intro R _ _ (g : BGrp.Point R)
    have hpB : ∀ k : Fin 4, pB (gm2X k) = (![bX 0, bX 1, bX 3, bX 4] : Fin 4 → BCoord) k :=
      MvPolynomial.aeval_X _
    have hN : ∀ k : Fin 6, N.res (bX k) = fu k := MvPolynomial.aeval_X fu
    constructor
    · intro hg
      have hev : ∀ k : Fin 4, g (pB (gm2X k)) = 1 := fun k => by
        have := congrArg (fun f : Gm2Grp.Point R => f (gm2X k)) hg
        change g (pB (gm2X k)) = algebraMap ℂ R (Coalgebra.counit (R := ℂ) (A :=
          Gm2Grp.Coord) (gm2X k)) at this
        rwa [gm2_counit k, map_one] at this
      have h0 : g (bX 0) = 1 := by simpa [hpB] using hev 0
      have h1 : g (bX 1) = 1 := by simpa [hpB] using hev 1
      have h3 : g (bX 3) = 1 := by simpa [hpB] using hev 2
      have h4 : g (bX 4) = 1 := by simpa [hpB] using hev 3
      let u : HuGrp.Point R := MvPolynomial.aeval ![g (bX 2), g (bX 5)]
      refine ⟨u, AlgHom.ext <| quot_algHom_ext bMk Ideal.Quotient.mk_surjective _ _ fun i => ?_⟩
      change u (N.res (bX i)) = g (bX i); rw [hN i]
      fin_cases i <;> simp [fu, u, h0, h1, h3, h4] <;> exact MvPolynomial.aeval_X ![g (bX 2),
        g (bX 5)] _
    · rintro ⟨n, rfl⟩
      refine AlgHom.ext <| quot_algHom_ext gm2Mk Ideal.Quotient.mk_surjective _ _ fun i => ?_
      change n (N.res (pB (gm2X i))) =
        algebraMap ℂ R (Coalgebra.counit (R := ℂ) (A := Gm2Grp.Coord) (gm2X i))
      rw [hpB i, gm2_counit i, map_one]
      fin_cases i <;> simp [hN, fu]

structure SL2C where
  a : ℂ
  b : ℂ
  c : ℂ
  d : ℂ
  det : a * d - b * c = 1

lemma sl2c_ext {x y : SL2C} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) (hd : x.d = y.d) :
    x = y := by
  cases x; cases y; simp_all

noncomputable local instance instMulSL2C : Mul SL2C where
  mul x y := ⟨x.a * y.a + x.b * y.c, x.a * y.b + x.b * y.d,
    x.c * y.a + x.d * y.c, x.c * y.b + x.d * y.d,
    by linear_combination (x.a * x.d - x.b * x.c) * y.det + x.det⟩

noncomputable local instance instOneSL2C : One SL2C where
  one := ⟨1, 0, 0, 1, by norm_num⟩

noncomputable local instance instInvSL2C : Inv SL2C where
  inv x := ⟨x.d, -x.b, -x.c, x.a, by linear_combination x.det⟩

lemma sl2c_mul_a (x y : SL2C) : (x * y).a = x.a * y.a + x.b * y.c := rfl
lemma sl2c_mul_b (x y : SL2C) : (x * y).b = x.a * y.b + x.b * y.d := rfl
lemma sl2c_mul_c (x y : SL2C) : (x * y).c = x.c * y.a + x.d * y.c := rfl
lemma sl2c_mul_d (x y : SL2C) : (x * y).d = x.c * y.b + x.d * y.d := rfl
lemma sl2c_inv_a (x : SL2C) : x⁻¹.a = x.d := rfl
lemma sl2c_inv_b (x : SL2C) : x⁻¹.b = -x.b := rfl
lemma sl2c_inv_c (x : SL2C) : x⁻¹.c = -x.c := rfl
lemma sl2c_inv_d (x : SL2C) : x⁻¹.d = x.a := rfl
lemma sl2c_one_a : (1 : SL2C).a = 1 := rfl
lemma sl2c_one_b : (1 : SL2C).b = 0 := rfl
lemma sl2c_one_c : (1 : SL2C).c = 0 := rfl
lemma sl2c_one_d : (1 : SL2C).d = 1 := rfl

noncomputable local instance instGroupSL2C : Group SL2C where
  mul_assoc _ _ _ := sl2c_ext
    (by simp only [sl2c_mul_a, sl2c_mul_b, sl2c_mul_c]; ring)
    (by simp only [sl2c_mul_a, sl2c_mul_b, sl2c_mul_d]; ring)
    (by simp only [sl2c_mul_a, sl2c_mul_c, sl2c_mul_d]; ring)
    (by simp only [sl2c_mul_b, sl2c_mul_c, sl2c_mul_d]; ring)
  one_mul _ := sl2c_ext
    (by simp only [sl2c_mul_a, sl2c_one_a, sl2c_one_b]; ring)
    (by simp only [sl2c_mul_b, sl2c_one_a, sl2c_one_b]; ring)
    (by simp only [sl2c_mul_c, sl2c_one_c, sl2c_one_d]; ring)
    (by simp only [sl2c_mul_d, sl2c_one_c, sl2c_one_d]; ring)
  mul_one _ := sl2c_ext
    (by simp only [sl2c_mul_a, sl2c_one_a, sl2c_one_c]; ring)
    (by simp only [sl2c_mul_b, sl2c_one_b, sl2c_one_d]; ring)
    (by simp only [sl2c_mul_c, sl2c_one_a, sl2c_one_c]; ring)
    (by simp only [sl2c_mul_d, sl2c_one_b, sl2c_one_d]; ring)
  inv_mul_cancel x := sl2c_ext
    (by simp only [sl2c_mul_a, sl2c_inv_a, sl2c_inv_b, sl2c_one_a]; linear_combination x.det)
    (by simp only [sl2c_mul_b, sl2c_inv_a, sl2c_inv_b, sl2c_one_b]; ring)
    (by simp only [sl2c_mul_c, sl2c_inv_c, sl2c_inv_d, sl2c_one_c]; ring)
    (by simp only [sl2c_mul_d, sl2c_inv_c, sl2c_inv_d, sl2c_one_d]; linear_combination x.det)

lemma sl2c_not_solvable : ¬ Group.IsSolvable SL2C := by
  have hu : ∀ u : ℂ, (⟨1, u, 0, 1, by norm_num⟩ : SL2C) ∈ commutator SL2C := fun u => by
    apply Subgroup.subset_closure
    let t : SL2C := ⟨2, 0, 0, 1 / 2, by norm_num⟩
    let s : SL2C := ⟨1, u / 3, 0, 1, by norm_num⟩
    have hmul : ∀ x y : SL2C, x * y = ⟨x.a * y.a + x.b * y.c, x.a * y.b + x.b * y.d,
        x.c * y.a + x.d * y.c, x.c * y.b + x.d * y.d, (x * y).det⟩ := fun _ _ => rfl
    have hinv : ∀ x : SL2C, x⁻¹ = ⟨x.d, -x.b, -x.c, x.a, x⁻¹.det⟩ := fun _ => rfl
    refine ⟨t, trivial, s, trivial, ?_⟩
    rw [commutatorElement_def, hinv t, hinv s, hmul t s, hmul _ _, hmul _ _]
    exact sl2c_ext (by dsimp only [t, s]; ring) (by dsimp only [t, s]; ring)
      (by dsimp only [t, s]; ring) (by dsimp only [t, s]; ring)
  have hl : ∀ v : ℂ, (⟨1, 0, v, 1, by norm_num⟩ : SL2C) ∈ commutator SL2C := fun v => by
    apply Subgroup.subset_closure
    let t : SL2C := ⟨1 / 2, 0, 0, 2, by norm_num⟩
    let s : SL2C := ⟨1, 0, v / 3, 1, by norm_num⟩
    have hmul : ∀ x y : SL2C, x * y = ⟨x.a * y.a + x.b * y.c, x.a * y.b + x.b * y.d,
        x.c * y.a + x.d * y.c, x.c * y.b + x.d * y.d, (x * y).det⟩ := fun _ _ => rfl
    have hinv : ∀ x : SL2C, x⁻¹ = ⟨x.d, -x.b, -x.c, x.a, x⁻¹.det⟩ := fun _ => rfl
    refine ⟨t, trivial, s, trivial, ?_⟩
    rw [commutatorElement_def, hinv t, hinv s, hmul t s, hmul _ _, hmul _ _]
    exact sl2c_ext (by dsimp only [t, s]; ring) (by dsimp only [t, s]; ring)
      (by dsimp only [t, s]; ring) (by dsimp only [t, s]; ring)
  have hcomm_top : commutator SL2C = ⊤ := by
    rw [eq_top_iff]
    rintro g -
    have hgen : ∀ x : SL2C, x.c ≠ 0 → x ∈ commutator SL2C := fun x hxc => by
      have heq : x = (⟨1, (x.a - 1) / x.c, 0, 1, by norm_num⟩ : SL2C) *
          ⟨1, 0, x.c, 1, by norm_num⟩ * ⟨1, (x.d - 1) / x.c, 0, 1, by norm_num⟩ :=
        sl2c_ext (by repeat (first | rw [sl2c_mul_a] | rw [sl2c_mul_b] | rw [sl2c_mul_c] |
                       rw [sl2c_mul_d]); dsimp only; field_simp; ring)
          (by have hd := x.det
              repeat (first | rw [sl2c_mul_a] | rw [sl2c_mul_b] | rw [sl2c_mul_c] |
                rw [sl2c_mul_d])
              dsimp only; field_simp; linear_combination -hd)
          (by repeat (first | rw [sl2c_mul_a] | rw [sl2c_mul_b] | rw [sl2c_mul_c] |
                rw [sl2c_mul_d]); dsimp only; ring)
          (by repeat (first | rw [sl2c_mul_a] | rw [sl2c_mul_b] | rw [sl2c_mul_c] |
                rw [sl2c_mul_d]); dsimp only; field_simp; ring)
      rw [heq]; exact mul_mem (mul_mem (hu _) (hl _)) (hu _)
    by_cases hgc : g.c ≠ 0
    · exact hgen g hgc
    · push Not at hgc
      let l1 : SL2C := ⟨1, 0, 1, 1, by norm_num⟩
      have hga : g.a ≠ 0 := fun h => by have := g.det; rw [h, hgc] at this; norm_num at this
      have hc' : (l1 * g).c ≠ 0 := by change 1 * g.a + 1 * g.c ≠ 0; rw [hgc]; simpa using hga
      have : g = l1⁻¹ * (l1 * g) := by group
      rw [this]; exact mul_mem (inv_mem (hl 1)) (hgen (l1 * g) hc')
  have hds : ∀ k : ℕ, derivedSeries SL2C k = ⊤ := fun k => by
    induction k with
    | zero => exact derivedSeries_zero SL2C
    | succ k ih => rw [derivedSeries_succ, ih]; exact hcomm_top
  rintro ⟨k, hk⟩
  have h1 : (⊤ : Subgroup SL2C) = ⊥ := (hds k).symm.trans hk
  have hne : (⟨1, 1, 0, 1, by norm_num⟩ : SL2C) ≠ 1 := fun h => one_ne_zero (congrArg SL2C.b h)
  exact hne (Subgroup.mem_bot.mp (h1 ▸ Subgroup.mem_top _))

lemma sl2c_eq_top_of_lower_and_b_ne_zero (S : Subgroup SL2C)
    (hlow : ∀ (x : ℂ) (hx : x ≠ 0) (y : ℂ), (⟨x⁻¹, 0, y, x, by rw [inv_mul_cancel₀ hx, zero_mul,
      sub_zero]⟩ : SL2C) ∈ S)
    (g : SL2C) (hg : g ∈ S) (hgb : g.b ≠ 0) : S = ⊤ := by
  have hl : ∀ v : ℂ, (⟨1, 0, v, 1, by norm_num⟩ : SL2C) ∈ S := fun v => by
    have := hlow 1 one_ne_zero v
    rwa [show (⟨(1 : ℂ)⁻¹, 0, v, 1, by rw [inv_mul_cancel₀ one_ne_zero, zero_mul,
      sub_zero]⟩ : SL2C) = ⟨1, 0, v, 1, by norm_num⟩ from
      sl2c_ext (by norm_num) rfl rfl rfl] at this
  have hw : (⟨0, 1, -1, 0, by norm_num⟩ : SL2C) ∈ S := by
    let l1 : SL2C := ⟨1, 0, -g.d / g.b, 1, by norm_num⟩
    let l2 : SL2C := ⟨(g.b⁻¹)⁻¹, 0, -g.a, g.b⁻¹, by rw [inv_inv, mul_inv_cancel₀ hgb, zero_mul,
        sub_zero]⟩
    have heq : l1 * g * l2 = ⟨0, 1, -1, 0, by norm_num⟩ :=
      sl2c_ext
        (by rw [sl2c_mul_a, sl2c_mul_a, sl2c_mul_b]; dsimp only [l1, l2]; rw [inv_inv];
            field_simp [hgb]; ring)
        (by rw [sl2c_mul_b, sl2c_mul_a, sl2c_mul_b]; dsimp only [l1, l2]; field_simp [hgb]; ring)
        (by have hd := g.det; rw [sl2c_mul_c, sl2c_mul_c, sl2c_mul_d]; dsimp only [l1, l2];
            rw [inv_inv]; field_simp [hgb]; linear_combination -hd)
        (by rw [sl2c_mul_d, sl2c_mul_c, sl2c_mul_d]; dsimp only [l1, l2]; field_simp [hgb]; ring)
    rw [← heq]; exact mul_mem (mul_mem (hl _) hg) (hlow g.b⁻¹ (inv_ne_zero hgb) (-g.a))
  have hu : ∀ u : ℂ, (⟨1, u, 0, 1, by norm_num⟩ : SL2C) ∈ S := fun u => by
    let w : SL2C := ⟨0, 1, -1, 0, by norm_num⟩
    let l : SL2C := ⟨1, 0, -u, 1, by norm_num⟩
    have heq : w * l * w⁻¹ = ⟨1, u, 0, 1, by norm_num⟩ :=
      sl2c_ext
        (by repeat (first | rw [sl2c_mul_a] | rw [sl2c_mul_b] | rw [sl2c_mul_c] | rw [sl2c_mul_d] |
              rw [sl2c_inv_a] | rw [sl2c_inv_b] | rw [sl2c_inv_c] | rw [sl2c_inv_d])
            dsimp only [w, l]; ring)
        (by repeat (first | rw [sl2c_mul_a] | rw [sl2c_mul_b] | rw [sl2c_mul_c] | rw [sl2c_mul_d] |
              rw [sl2c_inv_a] | rw [sl2c_inv_b] | rw [sl2c_inv_c] | rw [sl2c_inv_d])
            dsimp only [w, l]; ring)
        (by repeat (first | rw [sl2c_mul_a] | rw [sl2c_mul_b] | rw [sl2c_mul_c] | rw [sl2c_mul_d] |
              rw [sl2c_inv_a] | rw [sl2c_inv_b] | rw [sl2c_inv_c] | rw [sl2c_inv_d])
            dsimp only [w, l]; ring)
        (by repeat (first | rw [sl2c_mul_a] | rw [sl2c_mul_b] | rw [sl2c_mul_c] | rw [sl2c_mul_d] |
              rw [sl2c_inv_a] | rw [sl2c_inv_b] | rw [sl2c_inv_c] | rw [sl2c_inv_d])
            dsimp only [w, l]; ring)
    rw [← heq]; exact mul_mem (mul_mem hw (hl (-u))) (inv_mem hw)
  rw [eq_top_iff]; rintro x -
  have hgen : ∀ z : SL2C, z.c ≠ 0 → z ∈ S := fun z hzc => by
    have heq : z = (⟨1, (z.a - 1) / z.c, 0, 1, by norm_num⟩ : SL2C) *
        ⟨1, 0, z.c, 1, by norm_num⟩ * ⟨1, (z.d - 1) / z.c, 0, 1, by norm_num⟩ :=
      sl2c_ext (by repeat (first | rw [sl2c_mul_a] | rw [sl2c_mul_b] | rw [sl2c_mul_c] |
                     rw [sl2c_mul_d]); dsimp only; field_simp; ring)
        (by have hd := z.det
            repeat (first | rw [sl2c_mul_a] | rw [sl2c_mul_b] | rw [sl2c_mul_c] | rw [sl2c_mul_d])
            dsimp only; field_simp; linear_combination -hd)
        (by repeat (first | rw [sl2c_mul_a] | rw [sl2c_mul_b] | rw [sl2c_mul_c] | rw [sl2c_mul_d]);
            dsimp only; ring)
        (by repeat (first | rw [sl2c_mul_a] | rw [sl2c_mul_b] | rw [sl2c_mul_c] | rw [sl2c_mul_d]);
            dsimp only; field_simp; ring)
    rw [heq]; exact mul_mem (mul_mem (hu _) (hl _)) (hu _)
  by_cases hxc : x.c ≠ 0
  · exact hgen x hxc
  · push Not at hxc
    let l1 : SL2C := ⟨1, 0, 1, 1, by norm_num⟩
    have hxa : x.a ≠ 0 := fun h => by have := x.det; rw [h, hxc] at this; norm_num at this
    have hc' : (l1 * x).c ≠ 0 := by change 1 * x.a + 1 * x.c ≠ 0; rw [hxc]; simpa using hxa
    have : x = l1⁻¹ * (l1 * x) := by group
    rw [this]; exact mul_mem (inv_mem (hl 1)) (hgen (l1 * x) hc')

noncomputable def pr1SL2 : PtGrp Ggrp ℂ →* SL2C where
  toFun g := ⟨g.val (gX 0), g.val (gX 1), g.val (gX 2), g.val (gX 3), by
    rw [← map_mul, ← map_mul, ← map_sub, g_det1, map_one]⟩
  map_one' := sl2c_ext
    (by change Ggrp.onePoint ℂ (gX 0) = 1; rw [onePoint_apply, g_counit 0]; simp [gCounitVec])
    (by change Ggrp.onePoint ℂ (gX 1) = 0; rw [onePoint_apply, g_counit 1]; simp [gCounitVec])
    (by change Ggrp.onePoint ℂ (gX 2) = 0; rw [onePoint_apply, g_counit 2]; simp [gCounitVec])
    (by change Ggrp.onePoint ℂ (gX 3) = 1; rw [onePoint_apply, g_counit 3]; simp [gCounitVec])
  map_mul' p q := sl2c_ext
    (by change Ggrp.mulPoint p.val q.val (gX 0) = _; rw [mulPoint_apply, g_comul 0, sl2c_mul_a];
        simp [gComulVec])
    (by change Ggrp.mulPoint p.val q.val (gX 1) = _; rw [mulPoint_apply, g_comul 1, sl2c_mul_b];
        simp [gComulVec])
    (by change Ggrp.mulPoint p.val q.val (gX 2) = _; rw [mulPoint_apply, g_comul 2, sl2c_mul_c];
        simp [gComulVec])
    (by change Ggrp.mulPoint p.val q.val (gX 3) = _; rw [mulPoint_apply, g_comul 3, sl2c_mul_d];
        simp [gComulVec])

noncomputable def pr2SL2 : PtGrp Ggrp ℂ →* SL2C where
  toFun g := ⟨g.val (gX 4), g.val (gX 5), g.val (gX 6), g.val (gX 7), by
    rw [← map_mul, ← map_mul, ← map_sub, g_det2, map_one]⟩
  map_one' := sl2c_ext
    (by change Ggrp.onePoint ℂ (gX 4) = 1; rw [onePoint_apply, g_counit 4]; simp [gCounitVec])
    (by change Ggrp.onePoint ℂ (gX 5) = 0; rw [onePoint_apply, g_counit 5]; simp [gCounitVec])
    (by change Ggrp.onePoint ℂ (gX 6) = 0; rw [onePoint_apply, g_counit 6]; simp [gCounitVec])
    (by change Ggrp.onePoint ℂ (gX 7) = 1; rw [onePoint_apply, g_counit 7]; simp [gCounitVec])
  map_mul' p q := sl2c_ext
    (by change Ggrp.mulPoint p.val q.val (gX 4) = _; rw [mulPoint_apply, g_comul 4, sl2c_mul_a];
        simp [gComulVec])
    (by change Ggrp.mulPoint p.val q.val (gX 5) = _; rw [mulPoint_apply, g_comul 5, sl2c_mul_b];
        simp [gComulVec])
    (by change Ggrp.mulPoint p.val q.val (gX 6) = _; rw [mulPoint_apply, g_comul 6, sl2c_mul_c];
        simp [gComulVec])
    (by change Ggrp.mulPoint p.val q.val (gX 7) = _; rw [mulPoint_apply, g_comul 7, sl2c_mul_d];
        simp [gComulVec])

lemma b_isBorel : IsBorelSubgroup BSub := by
  refine ⟨instIsDomainBCoord, b_isSolvable, fun P _ hPsolv ⟨qBP, hqBP⟩ => ?_⟩
  have : Group.IsSolvable (PtGrp P.grp ℂ) := isSolvable_ptGrp hPsolv
  let f1 : PtGrp P.grp ℂ →* SL2C := pr1SL2.comp (ptGrpHom P.res ℂ)
  let f2 : PtGrp P.grp ℂ →* SL2C := pr2SL2.comp (ptGrpHom P.res ℂ)
  have hBpt : ∀ (x₁ : ℂ) (hx₁ : x₁ ≠ 0) (y₁ : ℂ) (x₂ : ℂ) (hx₂ : x₂ ≠ 0) (y₂ : ℂ),
      ∃ b : BGrp.Point ℂ,
        b (bX 0) = x₁ ∧ b (bX 1) = x₁⁻¹ ∧ b (bX 2) = y₁ ∧
        b (bX 3) = x₂ ∧ b (bX 4) = x₂⁻¹ ∧ b (bX 5) = y₂ := fun x₁ hx₁ y₁ x₂ hx₂ y₂ =>
    ⟨quotLift bIdeal ![x₁, x₁⁻¹, y₁, x₂, x₂⁻¹, y₂] (lift_rel_le _ _ (by
      rintro _ (rfl | rfl) <;>
        simp [mul_inv_cancel₀ hx₁, mul_inv_cancel₀ hx₂])),
     by exact ⟨MvPolynomial.aeval_X _ 0, MvPolynomial.aeval_X _ 1, MvPolynomial.aeval_X _ 2,
       MvPolynomial.aeval_X _ 3, MvPolynomial.aeval_X _ 4, MvPolynomial.aeval_X _ 5⟩⟩
  have hlow1 : ∀ (x : ℂ) (hx : x ≠ 0) (y : ℂ),
      (⟨x⁻¹, 0, y, x, by rw [inv_mul_cancel₀ hx, zero_mul, sub_zero]⟩ : SL2C) ∈ f1.range := by
    intro x hx y
    obtain ⟨b, hb0, hb1, hb2, _, _, _⟩ := hBpt x hx y 1 one_ne_zero 0
    refine ⟨⟨b.comp qBP.toAlgHom⟩, ?_⟩
    have hcomp : (b.comp qBP.toAlgHom).comp P.res.toAlgHom = b.comp BSub.res.toAlgHom :=
      AlgHom.ext fun a => congrArg b (DFunLike.congr_fun hqBP a)
    exact sl2c_ext
      (by change ((b.comp qBP.toAlgHom).comp P.res.toAlgHom) (gX 0) = x⁻¹
          refine (AlgHom.congr_fun hcomp (gX 0)).trans ?_
          change b (BSub.res (gX 0)) = _
          rw [bSub_res 0]; simp only [bResVec, Matrix.cons_val]; exact hb1)
      (by change ((b.comp qBP.toAlgHom).comp P.res.toAlgHom) (gX 1) = 0
          refine (AlgHom.congr_fun hcomp (gX 1)).trans ?_
          change b (BSub.res (gX 1)) = _
          rw [bSub_res 1]; simp only [bResVec, Matrix.cons_val]; exact map_zero b)
      (by change ((b.comp qBP.toAlgHom).comp P.res.toAlgHom) (gX 2) = y
          refine (AlgHom.congr_fun hcomp (gX 2)).trans ?_
          change b (BSub.res (gX 2)) = _
          rw [bSub_res 2]; simp only [bResVec, Matrix.cons_val]; exact hb2)
      (by change ((b.comp qBP.toAlgHom).comp P.res.toAlgHom) (gX 3) = x
          refine (AlgHom.congr_fun hcomp (gX 3)).trans ?_
          change b (BSub.res (gX 3)) = _
          rw [bSub_res 3]; simp only [bResVec, Matrix.cons_val]; exact hb0)
  have hlow2 : ∀ (x : ℂ) (hx : x ≠ 0) (y : ℂ),
      (⟨x⁻¹, 0, y, x, by rw [inv_mul_cancel₀ hx, zero_mul, sub_zero]⟩ : SL2C) ∈ f2.range := by
    intro x hx y
    obtain ⟨b, _, _, _, hb3, hb4, hb5⟩ := hBpt 1 one_ne_zero 0 x hx y
    refine ⟨⟨b.comp qBP.toAlgHom⟩, ?_⟩
    have hcomp : (b.comp qBP.toAlgHom).comp P.res.toAlgHom = b.comp BSub.res.toAlgHom :=
      AlgHom.ext fun a => congrArg b (DFunLike.congr_fun hqBP a)
    exact sl2c_ext
      (by change ((b.comp qBP.toAlgHom).comp P.res.toAlgHom) (gX 4) = x⁻¹
          refine (AlgHom.congr_fun hcomp (gX 4)).trans ?_
          change b (BSub.res (gX 4)) = _
          rw [bSub_res 4]; simp only [bResVec, Matrix.cons_val]; exact hb4)
      (by change ((b.comp qBP.toAlgHom).comp P.res.toAlgHom) (gX 5) = 0
          refine (AlgHom.congr_fun hcomp (gX 5)).trans ?_
          change b (BSub.res (gX 5)) = _
          rw [bSub_res 5]; simp only [bResVec, Matrix.cons_val]; exact map_zero b)
      (by change ((b.comp qBP.toAlgHom).comp P.res.toAlgHom) (gX 6) = y
          refine (AlgHom.congr_fun hcomp (gX 6)).trans ?_
          change b (BSub.res (gX 6)) = _
          rw [bSub_res 6]; simp only [bResVec, Matrix.cons_val]; exact hb5)
      (by change ((b.comp qBP.toAlgHom).comp P.res.toAlgHom) (gX 7) = x
          refine (AlgHom.congr_fun hcomp (gX 7)).trans ?_
          change b (BSub.res (gX 7)) = _
          rw [bSub_res 7]; simp only [bResVec, Matrix.cons_val]; exact hb3)
  have hb1P : P.res (gX 1) = 0 := eq_zero_of_forall_algHom_complex _ fun p => by
    by_contra hne
    have htop := sl2c_eq_top_of_lower_and_b_ne_zero f1.range hlow1 (f1 ⟨p⟩) ⟨⟨p⟩, rfl⟩ hne
    exact sl2c_not_solvable (Group.isSolvable_of_surjective (f := f1) fun z =>
      MonoidHom.mem_range.mp (htop ▸ Subgroup.mem_top z))
  have hb2P : P.res (gX 5) = 0 := eq_zero_of_forall_algHom_complex _ fun p => by
    by_contra hne
    have htop := sl2c_eq_top_of_lower_and_b_ne_zero f2.range hlow2 (f2 ⟨p⟩) ⟨⟨p⟩, rfl⟩ hne
    exact sl2c_not_solvable (Group.isSolvable_of_surjective (f := f2) fun z =>
      MonoidHom.mem_range.mp (htop ▸ Subgroup.mem_top z))
  let fv : Fin 6 → P.grp.Coord :=
    ![P.res (gX 3), P.res (gX 0), P.res (gX 2), P.res (gX 7), P.res (gX 4), P.res (gX 6)]
  have hPdet1 : P.res (gX 3) * P.res (gX 0) = 1 := by
    have := congrArg P.res g_det1
    rw [map_sub, map_mul, map_mul, map_one, hb1P, zero_mul, sub_zero] at this
    linear_combination this
  have hPdet2 : P.res (gX 7) * P.res (gX 4) = 1 := by
    have := congrArg P.res g_det2
    rw [map_sub, map_mul, map_mul, map_one, hb2P, zero_mul, sub_zero] at this
    linear_combination this
  let φPB : BGrp.Coord →ₐ[ℂ] P.grp.Coord := quotLift bIdeal fv (lift_rel_le _ _ (by
    rintro _ (rfl | rfl) <;>
      simp [fv, hPdet1, hPdet2]))
  have hfac : φPB.comp BSub.res.toAlgHom = P.res.toAlgHom :=
    AlgHom.ext <| quot_algHom_ext gMk Ideal.Quotient.mk_surjective _ _ fun i => by
      have hfv : ∀ k : Fin 6, φPB (bX k) = fv k := MvPolynomial.aeval_X fv
      change φPB (BSub.res (gX i)) = P.res (gX i)
      rw [bSub_res i]
      fin_cases i <;> simp only [Fin.mk_zero, Fin.reduceFinMk, bResVec, Matrix.cons_val,
        hfv, fv, map_zero, hb1P, hb2P]
  refine ⟨{ toFun := φPB
            map_one' := map_one φPB
            map_mul' := map_mul φPB
            map_add' := map_add φPB
            map_smul' := map_smul φPB
            counit_comp := LinearMap.ext fun q => by
              obtain ⟨a, rfl⟩ := BSub.res_surjective q
              change Coalgebra.counit (R := ℂ) (φPB (BSub.res a)) =
                Coalgebra.counit (R := ℂ) (BSub.res a)
              have h1 := AlgHom.congr_fun hfac a
              have h2 : Coalgebra.counit (R := ℂ) (P.res a) = Coalgebra.counit (R := ℂ) a :=
                DFunLike.congr_fun P.res.counit_comp a
              have h3 : Coalgebra.counit (R := ℂ) (BSub.res a) = Coalgebra.counit (R := ℂ) a :=
                DFunLike.congr_fun BSub.res.counit_comp a
              exact (congrArg (Coalgebra.counit (R := ℂ)) h1).trans (h2.trans h3.symm)
            map_comp_comul := LinearMap.ext fun q => by
              obtain ⟨a, rfl⟩ := BSub.res_surjective q
              change TensorProduct.map φPB.toLinearMap φPB.toLinearMap
                (Coalgebra.comul (R := ℂ) (BSub.res a)) =
                Coalgebra.comul (R := ℂ) (φPB (BSub.res a))
              have h1 := AlgHom.congr_fun hfac a
              have h2 : Coalgebra.comul (R := ℂ) (P.res a) =
                  TensorProduct.map P.res.toLinearMap P.res.toLinearMap (Coalgebra.comul (R :=
                    ℂ) a) :=
                (DFunLike.congr_fun P.res.map_comp_comul a).symm
              have h3 : Coalgebra.comul (R := ℂ) (BSub.res a) =
                  TensorProduct.map BSub.res.toLinearMap BSub.res.toLinearMap (Coalgebra.comul (R :=
                    ℂ) a) :=
                (DFunLike.congr_fun BSub.res.map_comp_comul a).symm
              have hlin : φPB.toLinearMap.comp BSub.res.toLinearMap = P.res.toLinearMap :=
                LinearMap.ext (AlgHom.congr_fun hfac)
              have h1' : φPB (BSub.res a) = P.res a := h1
              rw [h1', h2, h3, ← LinearMap.comp_apply, ← TensorProduct.map_comp, hlin] },
    BialgHom.ext fun a => AlgHom.congr_fun hfac a⟩

lemma h_isSpherical : IsSphericalRightQuotient HSub := by
  let W : Ggrp.scheme.Opens := PrimeSpectrum.basicOpen (gX 3 * gX 7)
  refine ⟨BSub, W, Ggrp.onePoint ℂ, b_isBorel, fun g => ?_⟩
  have hmem : specClosedPoint g ∈ W ↔ g (gX 3) * g (gX 7) ≠ 0 := by
    change gX 3 * gX 7 ∉ (specClosedPoint g).asIdeal ↔ _
    simp [specClosedPoint, RingHom.mem_ker]
  rw [hmem]
  constructor
  · intro hne
    have hd1 : g (gX 3) ≠ 0 := left_ne_zero_of_mul hne
    have hd2 : g (gX 7) ≠ 0 := right_ne_zero_of_mul hne
    have hdet1 : g (gX 0) * g (gX 3) - g (gX 1) * g (gX 2) = 1 := by
      rw [← map_mul, ← map_mul, ← map_sub, g_det1, map_one]
    have hdet2 : g (gX 4) * g (gX 7) - g (gX 5) * g (gX 6) = 1 := by
      rw [← map_mul, ← map_mul, ← map_sub, g_det2, map_one]
    let h : HGrp.Point ℂ :=
      quotLift hIdeal ![1, 1, g (gX 1) / g (gX 3), g (gX 5) / g (gX 7)]
        (Ideal.span_le.mpr (by rintro _ rfl; change MvPolynomial.aeval _ _ = 0; simp))
    let b : BGrp.Point ℂ :=
      quotLift bIdeal
        ![g (gX 3), (g (gX 3))⁻¹, g (gX 2), g (gX 7), (g (gX 7))⁻¹, g (gX 6)]
        (Ideal.span_le.mpr (by
          rintro _ (rfl | rfl) <;>
            (change MvPolynomial.aeval _ _ = 0
             simp [mul_inv_cancel₀ hd1, mul_inv_cancel₀ hd2])))
    refine ⟨h, b, ?_⟩
    rw [mulPoint_onePoint]
    have hh_val : ∀ k : Fin 4, h (hX k) =
        (![1, 1, g (gX 1) / g (gX 3), g (gX 5) / g (gX 7)] : Fin 4 → ℂ) k := MvPolynomial.aeval_X _
    have hb_val : ∀ k : Fin 6, b (bX k) =
        (![g (gX 3), (g (gX 3))⁻¹, g (gX 2), g (gX 7), (g (gX 7))⁻¹, g (gX 6)] : Fin 6 → ℂ) k :=
      MvPolynomial.aeval_X _
    have hHinc : ∀ k : Fin 8, HSub.incl ℂ h (gX k) = h (hResVec k) :=
      fun k => congrArg h (hSub_res k)
    have hBinc : ∀ k : Fin 8, BSub.incl ℂ b (gX k) = b (bResVec k) :=
      fun k => congrArg b (bSub_res k)
    refine AlgHom.ext <| quot_algHom_ext gMk Ideal.Quotient.mk_surjective _ _ fun i => ?_
    change g (gX i) = Ggrp.mulPoint (HSub.incl ℂ h) (BSub.incl ℂ b) (gX i)
    rw [mulPoint_apply, g_comul i]
    fin_cases i <;> simp only [Fin.mk_zero, Fin.reduceFinMk, gComulVec, Matrix.cons_val,
      map_add, Algebra.TensorProduct.lift_tmul, hHinc, hBinc, hResVec, bResVec,
      hh_val, hb_val, map_zero]
    · rw [one_mul, div_mul_eq_mul_div, inv_eq_one_div, ← add_div, eq_div_iff hd1]
      linear_combination hdet1
    · rw [mul_zero, zero_add, div_mul_cancel₀ _ hd1]
    · ring
    · ring
    · rw [one_mul, div_mul_eq_mul_div, inv_eq_one_div, ← add_div, eq_div_iff hd2]
      linear_combination hdet2
    · rw [mul_zero, zero_add, div_mul_cancel₀ _ hd2]
    · ring
    · ring
  · rintro ⟨h, b, rfl⟩
    rw [mulPoint_onePoint]
    have hh : h (hX 0) * h (hX 1) = 1 := by
      have hm : (hX 0 : HGrp.Coord) * hX 1 = 1 := h_mul; rw [← map_mul, hm, map_one]
    have hb1 : b (bX 0) * b (bX 1) = 1 := by
      have hm : (bX 0 : BGrp.Coord) * bX 1 = 1 := b_mul1; rw [← map_mul, hm, map_one]
    have hb2 : b (bX 3) * b (bX 4) = 1 := by
      have hm : (bX 3 : BGrp.Coord) * bX 4 = 1 := b_mul2; rw [← map_mul, hm, map_one]
    have hH : ∀ k, HSub.incl ℂ h (gX k) = h (hResVec k) := fun k => congrArg h (hSub_res k)
    have hB : ∀ k, BSub.incl ℂ b (gX k) = b (bResVec k) := fun k => congrArg b (bSub_res k)
    have h3 : Ggrp.mulPoint (HSub.incl ℂ h) (BSub.incl ℂ b) (gX 3) =
        0 * 0 + h (hX 1) * b (bX 0) := by
      rw [mulPoint_apply, g_comul 3]
      simp only [gComulVec, Matrix.cons_val, map_add, Algebra.TensorProduct.lift_tmul, hH, hB,
        hResVec, bResVec, map_zero]
    have h7 : Ggrp.mulPoint (HSub.incl ℂ h) (BSub.incl ℂ b) (gX 7) =
        0 * 0 + h (hX 0) * b (bX 3) := by
      rw [mulPoint_apply, g_comul 7]
      simp only [gComulVec, Matrix.cons_val, map_add, Algebra.TensorProduct.lift_tmul, hH, hB,
        hResVec, bResVec, map_zero]
    rw [h3, h7]
    intro hz
    have hprod : (0 * 0 + h (hX 1) * b (bX 0)) * (0 * 0 + h (hX 0) * b (bX 3)) *
        (b (bX 1) * b (bX 4)) = 1 := by
      calc _ = (h (hX 0) * h (hX 1)) * (b (bX 0) * b (bX 1)) * (b (bX 3) * b (bX 4)) := by ring
        _ = 1 := by rw [hh, hb1, hb2, mul_one, mul_one]
    rw [hz, zero_mul] at hprod
    exact one_ne_zero hprod.symm

lemma leftCoact_gX (K : ClosedSubgroup Ggrp) (i : Fin 8) :
    leftCoact K (gX i) =
      Algebra.TensorProduct.map K.res.toAlgHom (AlgHom.id ℂ GCoord) (gComulVec i) := by
  change Algebra.TensorProduct.map K.res.toAlgHom (AlgHom.id ℂ GCoord)
    (Coalgebra.comul (R := ℂ) (A := GCoord) (gX i)) = _
  rw [g_comul i]

/-! ### Section 4: Computing `ℂ[G]^{H_u} ≅ ℂ[c₁, d₁, c₂, d₂]` and `ℂ[G]^H = ℂ[w₀, w₁, w₂, w₃]` -/

/-- Single-factor `U`-invariants: in `S = D[a, b, c, d] / (a d - b c - 1)` over a domain `D`,
`uAct` fixes `c, d` and sends `a ↦ C a + C c * X`, `b ↦ C b + C d * X`; its fixed subring is
`D[c, d]`, isomorphic to `MvPolynomial (Fin 2) D`. -/
noncomputable def sl2OverIdeal (D : Type) [CommRing D] : Ideal (MvPolynomial (Fin 4) D) :=
  Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 3 - MvPolynomial.X 1 * MvPolynomial.X 2 - 1}

noncomputable def sl2OverCD (D : Type) [CommRing D] :
    MvPolynomial (Fin 2) D →ₐ[D] (MvPolynomial (Fin 4) D ⧸ sl2OverIdeal D) :=
  MvPolynomial.aeval ![Ideal.Quotient.mk (sl2OverIdeal D) (MvPolynomial.X 2),
    Ideal.Quotient.mk (sl2OverIdeal D) (MvPolynomial.X 3)]

lemma sl2OverCD_injective (D : Type) [CommRing D] [IsDomain D] :
    Function.Injective (sl2OverCD D) := by
  have hd3_sub : Submonoid.powers (MvPolynomial.X 2 : MvPolynomial (Fin 3) D) ≤
      nonZeroDivisors (MvPolynomial (Fin 3) D) :=
    Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero (MvPolynomial.X_ne_zero 2))
  have hloc_inj : Function.Injective (algebraMap (MvPolynomial (Fin 3) D)
      (Localization.Away (MvPolynomial.X 2 : MvPolynomial (Fin 3) D))) :=
    IsLocalization.injective
      (Localization.Away (MvPolynomial.X 2 : MvPolynomial (Fin 3) D)) hd3_sub
  let ren : MvPolynomial (Fin 2) D →ₐ[D] MvPolynomial (Fin 3) D :=
    MvPolynomial.rename ![1, 2]
  have hren_inj : Function.Injective ren :=
    MvPolynomial.rename_injective _ fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have hcomp : ∀ p : MvPolynomial (Fin 2) D,
      sl2OverLocHom D (sl2OverCD D p) = algebraMap _ _ (ren p) := by
    let algL : MvPolynomial (Fin 3) D →ₐ[D]
        Localization.Away (MvPolynomial.X 2 : MvPolynomial (Fin 3) D) :=
      { toRingHom := algebraMap _ _, commutes' := fun _ => rfl }
    have heq : (sl2OverLocHom D).comp (sl2OverCD D) = algL.comp ren :=
      MvPolynomial.algHom_ext fun i => by
        fin_cases i
        · change sl2OverLocHom D (sl2OverCD D (MvPolynomial.X 0)) = algL (ren (MvPolynomial.X 0))
          have h1 : sl2OverCD D (MvPolynomial.X 0) =
              Ideal.Quotient.mk (sl2OverIdeal D) (MvPolynomial.X 2) :=
            MvPolynomial.aeval_X _ 0
          have h2 : ren (MvPolynomial.X 0) = MvPolynomial.X 1 :=
            by simp [ren]
          rw [h1, h2]; exact MvPolynomial.aeval_X _ 2
        · change sl2OverLocHom D (sl2OverCD D (MvPolynomial.X 1)) = algL (ren (MvPolynomial.X 1))
          have h1 : sl2OverCD D (MvPolynomial.X 1) =
              Ideal.Quotient.mk (sl2OverIdeal D) (MvPolynomial.X 3) :=
            MvPolynomial.aeval_X _ 1
          have h2 : ren (MvPolynomial.X 1) = MvPolynomial.X 2 :=
            by simp [ren]
          rw [h1, h2]; exact MvPolynomial.aeval_X _ 3
    exact fun p => AlgHom.congr_fun heq p
  intro p₁ p₂ h
  exact hren_inj (hloc_inj ((hcomp p₁).symm.trans ((congrArg (sl2OverLocHom D) h).trans (hcomp
    p₂))))

noncomputable def sl2OverUAct (D : Type) [CommRing D] :
    (MvPolynomial (Fin 4) D ⧸ sl2OverIdeal D) →ₐ[D]
      Polynomial (MvPolynomial (Fin 4) D ⧸ sl2OverIdeal D) := by
  let mk := Ideal.Quotient.mk (sl2OverIdeal D)
  let a := mk (MvPolynomial.X 0); let b := mk (MvPolynomial.X 1)
  let c := mk (MvPolynomial.X 2); let d := mk (MvPolynomial.X 3)
  have hdet : a * d - b * c = 1 :=
    sub_eq_zero.mp (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl))
  let ev : MvPolynomial (Fin 4) D →ₐ[D] Polynomial (MvPolynomial (Fin 4) D ⧸ sl2OverIdeal D) :=
    MvPolynomial.aeval
      ![Polynomial.C a + Polynomial.C c * Polynomial.X,
        Polynomial.C b + Polynomial.C d * Polynomial.X,
        Polynomial.C c, Polynomial.C d]
  refine Ideal.Quotient.liftₐ (sl2OverIdeal D) ev (fun _ hx => (Ideal.span_le (I :=
    RingHom.ker ev.toRingHom)).mpr ?_ hx)
  rintro _ rfl
  change ev (MvPolynomial.X 0 * MvPolynomial.X 3 - MvPolynomial.X 1 * MvPolynomial.X 2 - 1) = 0
  simp only [ev, map_sub, map_mul, map_one, MvPolynomial.aeval_X, Matrix.cons_val]
  have h1 : Polynomial.C a * Polynomial.C d - Polynomial.C b * Polynomial.C c = 1 := by
    rw [← Polynomial.C_mul, ← Polynomial.C_mul, ← Polynomial.C_sub, hdet, Polynomial.C_1]
  linear_combination h1

lemma sl2Over_u_inv (D : Type) [CommRing D] [IsDomain D]
    (q : MvPolynomial (Fin 4) D ⧸ sl2OverIdeal D)
    (hq : sl2OverUAct D q = Polynomial.C q) :
    ∃ p : MvPolynomial (Fin 2) D, sl2OverCD D p = q := by
  let S := MvPolynomial (Fin 4) D ⧸ sl2OverIdeal D
  let mk := Ideal.Quotient.mk (sl2OverIdeal D)
  let aQ : S := mk (MvPolynomial.X 0); let bQ : S := mk (MvPolynomial.X 1)
  let cQ : S := mk (MvPolynomial.X 2); let dQ : S := mk (MvPolynomial.X 3)
  have : IsDomain S := isDomain_sl2_over D
  -- Step 1: any U-invariant q' satisfies ∃ n p₁, dQ ^ n * q' = sl2OverCD D p₁
  have hd_clear : ∀ q' : S, sl2OverUAct D q' = Polynomial.C q' →
      ∃ (n : ℕ) (p₁ : MvPolynomial (Fin 2) D), dQ ^ n * q' = sl2OverCD D p₁ := by
    intro q' hq'
    let P3 := MvPolynomial (Fin 3) D
    let L := Localization.Away (MvPolynomial.X 2 : P3)
    let bL : L := algebraMap P3 L (MvPolynomial.X 0)
    let cL : L := algebraMap P3 L (MvPolynomial.X 1)
    let dL : L := algebraMap P3 L (MvPolynomial.X 2)
    let diL : L := IsLocalization.Away.invSelf (MvPolynomial.X 2 : P3)
    have hdd : dL * diL = 1 := IsLocalization.Away.mul_invSelf (MvPolynomial.X 2 : P3)
    -- Specialize X = -bL * diL after applying Polynomial.map (sl2OverLocHom D)
    let spec : Polynomial S →+* L :=
      Polynomial.eval₂RingHom (sl2OverLocHom D).toRingHom (-bL * diL)
    -- On S, spec ∘ sl2OverUAct D equals the map killB : S →ₐ[D] L sending b ↦ 0, c ↦ cL, d ↦ dL, a
    -- ↦ diL
    let killB : S →ₐ[D] L :=
      Ideal.Quotient.liftₐ (sl2OverIdeal D) (MvPolynomial.aeval ![diL, 0, cL, dL])
        (fun _ hx => (Ideal.span_le (I := RingHom.ker (MvPolynomial.aeval ![diL, 0, cL,
          dL]).toRingHom)).mpr (by
          rintro _ rfl; change MvPolynomial.aeval ![diL, 0, cL, dL] _ = 0
          simp only [map_sub, map_mul, map_one, MvPolynomial.aeval_X, Matrix.cons_val]
          linear_combination hdd) hx)
    have hspec_eq : ∀ s : S, spec (sl2OverUAct D s) = killB s := by
      have hring : spec.comp (sl2OverUAct D).toRingHom = killB.toRingHom := by
        have hlift : (spec.comp (sl2OverUAct D).toRingHom).comp mk =
            killB.toRingHom.comp mk := by
          apply MvPolynomial.ringHom_ext'
          · ext r
            have h1 : spec (sl2OverUAct D (mk (MvPolynomial.C r))) = algebraMap D L r := by
              have hs : sl2OverUAct D (mk (MvPolynomial.C r)) = Polynomial.C (algebraMap D S r) :=
                (sl2OverUAct D).commutes r
              rw [hs]; exact (Polynomial.eval₂_C _ _).trans ((sl2OverLocHom D).commutes r)
            have h2 : killB (mk (MvPolynomial.C r)) = algebraMap D L r := killB.commutes r
            exact h1.trans h2.symm
          · intro i
            have hu : ∀ k, sl2OverUAct D (mk (MvPolynomial.X k)) =
                (![Polynomial.C aQ + Polynomial.C cQ * Polynomial.X,
                   Polynomial.C bQ + Polynomial.C dQ * Polynomial.X,
                   Polynomial.C cQ, Polynomial.C dQ] : Fin 4 → Polynomial S) k :=
              MvPolynomial.aeval_X _
            have hl : ∀ k, sl2OverLocHom D (mk (MvPolynomial.X k)) =
                (![(1 + bL * cL) * diL, bL, cL, dL] : Fin 4 → L) k := MvPolynomial.aeval_X _
            have hk : ∀ k, killB (mk (MvPolynomial.X k)) =
                (![diL, 0, cL, dL] : Fin 4 → L) k := MvPolynomial.aeval_X _
            change spec (sl2OverUAct D (mk (MvPolynomial.X i))) = killB (mk (MvPolynomial.X i))
            rw [hu i, hk i]
            have hspC : ∀ x : S, spec (Polynomial.C x) = sl2OverLocHom D x := fun _ =>
                Polynomial.eval₂_C _ _
            have hspX : spec Polynomial.X = -bL * diL := Polynomial.eval₂_X _ _
            fin_cases i <;> simp only [Fin.mk_zero, Fin.reduceFinMk, Matrix.cons_val, map_add,
              map_mul, hspC, hspX, aQ, bQ, cQ, dQ, hl]
            · ring
            · linear_combination -bL * hdd
        exact RingHom.ext fun s => by
          obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective s; exact RingHom.congr_fun hlift f
      exact fun s => RingHom.congr_fun hring s
    have hkill_q : sl2OverLocHom D q' = killB q' := by
      have := hspec_eq q'; rw [hq'] at this
      exact (Polynomial.eval₂_C _ _).symm.trans this
    -- Clear denominator dL^n in killB q': for every s ∈ S, ∃ n p₁, dL^n * killB s = loc(cd p₁)
    have hred : ∀ s : S, ∃ (n : ℕ) (p₁ : MvPolynomial (Fin 2) D),
        dL ^ n * killB s = sl2OverLocHom D (sl2OverCD D p₁) := by
      intro s; obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective s
      induction f using MvPolynomial.induction_on with
      | C r =>
        refine ⟨0, MvPolynomial.C r, ?_⟩
        have h1 : killB (mk (MvPolynomial.C r)) = algebraMap D L r := killB.commutes r
        have h2 : sl2OverLocHom D (sl2OverCD D (MvPolynomial.C r)) = algebraMap D L r := by
          exact (congrArg (sl2OverLocHom D) (MvPolynomial.aeval_C _ r)).trans ((sl2OverLocHom
            D).commutes r)
        rw [pow_zero, one_mul, h1, h2]
      | add f₁ f₂ hf₁ hf₂ =>
        obtain ⟨n₁, p₁, h₁⟩ := hf₁; obtain ⟨n₂, p₂, h₂⟩ := hf₂
        refine ⟨n₁ + n₂, MvPolynomial.X 1 ^ n₂ * p₁ + MvPolynomial.X 1 ^ n₁ * p₂, ?_⟩
        have hd_cd : sl2OverLocHom D (sl2OverCD D (MvPolynomial.X 1)) = dL :=
            (congrArg (sl2OverLocHom D) (MvPolynomial.aeval_X _ 1)).trans (MvPolynomial.aeval_X _ 3)
        let cdL : MvPolynomial (Fin 2) D →ₐ[D] L := (sl2OverLocHom D).comp (sl2OverCD D)
        have hrhs : sl2OverLocHom D (sl2OverCD D
            (MvPolynomial.X 1 ^ n₂ * p₁ + MvPolynomial.X 1 ^ n₁ * p₂)) =
            dL ^ n₂ * (dL ^ n₁ * killB (mk f₁)) + dL ^ n₁ * (dL ^ n₂ * killB (mk f₂)) := by
          change cdL (MvPolynomial.X 1 ^ n₂ * p₁ + MvPolynomial.X 1 ^ n₁ * p₂) = _
          rw [map_add, map_mul, map_mul, map_pow, map_pow]
          change (sl2OverLocHom D (sl2OverCD D (MvPolynomial.X 1))) ^ n₂ *
              sl2OverLocHom D (sl2OverCD D p₁) +
            (sl2OverLocHom D (sl2OverCD D (MvPolynomial.X 1))) ^ n₁ *
              sl2OverLocHom D (sl2OverCD D p₂) = _
          rw [hd_cd, ← h₁, ← h₂]
        rw [map_add, map_add, hrhs]; ring
      | mul_X f i hf =>
        obtain ⟨n, p, h⟩ := hf; fin_cases i
        · refine ⟨n + 1, p, ?_⟩
          have hka : killB aQ = diL := MvPolynomial.aeval_X ![diL, 0, cL, dL] 0
          change dL ^ (n + 1) * killB (mk f * aQ) = _
          rw [map_mul, hka]
          calc dL ^ (n + 1) * (killB (mk f) * diL)
              = (dL ^ n * killB (mk f)) * (dL * diL) := by ring
            _ = _ := by rw [hdd, mul_one, h]
        · refine ⟨0, 0, ?_⟩
          have hkb : killB bQ = 0 := MvPolynomial.aeval_X ![diL, 0, cL, dL] 1
          change dL ^ 0 * killB (mk f * bQ) = _
          rw [map_mul, hkb, mul_zero, mul_zero];
          exact ((sl2OverLocHom D).comp (sl2OverCD D)).map_zero.symm
        · refine ⟨n, p * MvPolynomial.X 0, ?_⟩
          have hkc : killB cQ = cL := MvPolynomial.aeval_X ![diL, 0, cL, dL] 2
          have hc_cd : sl2OverLocHom D (sl2OverCD D (MvPolynomial.X 0)) = cL :=
              (congrArg (sl2OverLocHom D) (MvPolynomial.aeval_X _ 0)).trans (MvPolynomial.aeval_X _
              2)
          change dL ^ n * killB (mk f * cQ) = _
          rw [map_mul, hkc,
            show sl2OverLocHom D (sl2OverCD D (p * MvPolynomial.X 0)) =
            sl2OverLocHom D (sl2OverCD D p) * sl2OverLocHom D (sl2OverCD D (MvPolynomial.X 0)) from
            ((sl2OverLocHom D).comp (sl2OverCD D)).map_mul _ _, hc_cd, ← h]; ring
        · refine ⟨n, p * MvPolynomial.X 1, ?_⟩
          have hkd : killB dQ = dL := MvPolynomial.aeval_X ![diL, 0, cL, dL] 3
          have hd_cd : sl2OverLocHom D (sl2OverCD D (MvPolynomial.X 1)) = dL :=
              (congrArg (sl2OverLocHom D) (MvPolynomial.aeval_X _ 1)).trans (MvPolynomial.aeval_X _
              3)
          change dL ^ n * killB (mk f * dQ) = _
          rw [map_mul, hkd,
            show sl2OverLocHom D (sl2OverCD D (p * MvPolynomial.X 1)) =
            sl2OverLocHom D (sl2OverCD D p) * sl2OverLocHom D (sl2OverCD D (MvPolynomial.X 1)) from
            ((sl2OverLocHom D).comp (sl2OverCD D)).map_mul _ _, hd_cd, ← h]; ring
    obtain ⟨n, p₁, hp₁⟩ := hred q'
    refine ⟨n, p₁, sl2OverLocHom_injective D ?_⟩
    have hld : sl2OverLocHom D dQ = dL := MvPolynomial.aeval_X _ 3
    have hm : sl2OverLocHom D (dQ ^ n * q') = (sl2OverLocHom D dQ) ^ n * sl2OverLocHom D q' :=
      ((sl2OverLocHom D).toRingHom.map_mul (dQ ^ n) q').trans
        (congrArg (· * sl2OverLocHom D q') ((sl2OverLocHom D).toRingHom.map_pow dQ n))
    rw [hm, hld, hkill_q, hp₁]
  -- Step 2: apply hd_clear to q and to rot(q) where rot : (a,b,c,d) ↦ (-b, a, -d, c)
  obtain ⟨n, p₁, hp₁⟩ := hd_clear q hq
  have had : aQ * dQ - bQ * cQ = 1 :=
    sub_eq_zero.mp (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl))
  let rot : S →ₐ[D] S := Ideal.Quotient.liftₐ (sl2OverIdeal D)
    (MvPolynomial.aeval ![-bQ, aQ, -dQ, cQ]) (fun _ hx =>
      (Ideal.span_le (I := RingHom.ker (MvPolynomial.aeval ![-bQ, aQ, -dQ, cQ]).toRingHom)).mpr (by
        rintro _ rfl; change MvPolynomial.aeval ![-bQ, aQ, -dQ, cQ] _ = 0
        simp only [map_sub, map_mul, map_one, MvPolynomial.aeval_X, Matrix.cons_val]
        linear_combination had) hx)
  let roti : S →ₐ[D] S := Ideal.Quotient.liftₐ (sl2OverIdeal D)
    (MvPolynomial.aeval ![bQ, -aQ, dQ, -cQ]) (fun _ hx =>
      (Ideal.span_le (I := RingHom.ker (MvPolynomial.aeval ![bQ, -aQ, dQ, -cQ]).toRingHom)).mpr (by
        rintro _ rfl; change MvPolynomial.aeval ![bQ, -aQ, dQ, -cQ] _ = 0
        simp only [map_sub, map_mul, map_one, MvPolynomial.aeval_X, Matrix.cons_val]
        linear_combination had) hx)
  have hrot_inv : ∀ s : S, roti (rot s) = s := by
    have heq : (roti.comp rot).toRingHom.comp mk = mk := by
      apply MvPolynomial.ringHom_ext'
      · ext r; change roti (rot (algebraMap D S r)) = algebraMap D S r
        rw [AlgHom.commutes, AlgHom.commutes]
      · intro i
        have h1 : ∀ k, rot (mk (MvPolynomial.X k)) = (![-bQ, aQ, -dQ, cQ] : Fin 4 → S) k :=
          MvPolynomial.aeval_X _
        have h2 : ∀ k, roti (mk (MvPolynomial.X k)) = (![bQ, -aQ, dQ, -cQ] : Fin 4 → S) k :=
          MvPolynomial.aeval_X _
        change roti (rot (mk (MvPolynomial.X i))) = mk (MvPolynomial.X i)
        rw [h1 i]; fin_cases i <;> (simp only [Fin.mk_zero, Fin.reduceFinMk, Matrix.cons_val, aQ,
          bQ, cQ, dQ, map_neg, h2]; try rw [neg_neg])
    intro s; obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective s; exact RingHom.congr_fun heq f
  have hrot_u : sl2OverUAct D (rot q) = Polynomial.C (rot q) := by
    let pmap : Polynomial S →ₐ[D] Polynomial S := Polynomial.mapAlgHom rot
    have hcomm : (sl2OverUAct D).comp rot = pmap.comp (sl2OverUAct D) := by
      refine AlgHom.ext fun s => ?_
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective s
      have heq : (((sl2OverUAct D).comp rot).toRingHom).comp mk =
          ((pmap.comp (sl2OverUAct D)).toRingHom).comp mk := by
        apply MvPolynomial.ringHom_ext
        · intro r
          have h1 : sl2OverUAct D (rot (mk (MvPolynomial.C r))) = algebraMap D (Polynomial S) r :=
            (congrArg (sl2OverUAct D) (rot.commutes r)).trans ((sl2OverUAct D).commutes r)
          have h2 : pmap (sl2OverUAct D (mk (MvPolynomial.C r))) = algebraMap D (Polynomial S) r :=
            (congrArg pmap ((sl2OverUAct D).commutes r)).trans (pmap.commutes r)
          exact h1.trans h2.symm
        · intro i
          have hr : ∀ k, rot (mk (MvPolynomial.X k)) = (![-bQ, aQ, -dQ, cQ] : Fin 4 → S) k :=
            MvPolynomial.aeval_X _
          have hr' : ∀ k, rot.toRingHom (mk (MvPolynomial.X k)) =
              (![-bQ, aQ, -dQ, cQ] : Fin 4 → S) k := hr
          have hu : ∀ k, sl2OverUAct D (mk (MvPolynomial.X k)) =
              (![Polynomial.C aQ + Polynomial.C cQ * Polynomial.X,
                 Polynomial.C bQ + Polynomial.C dQ * Polynomial.X,
                 Polynomial.C cQ, Polynomial.C dQ] : Fin 4 → Polynomial S) k :=
            MvPolynomial.aeval_X _
          change sl2OverUAct D (rot (mk (MvPolynomial.X i))) =
            Polynomial.map rot.toRingHom (sl2OverUAct D (mk (MvPolynomial.X i)))
          rw [hr i, hu i]
          fin_cases i <;>
            (simp only [Fin.mk_zero, Fin.reduceFinMk, Matrix.cons_val, aQ, bQ, cQ, dQ,
               map_neg, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
               Polynomial.map_X, hu, hr']
             try rw [neg_add, ← neg_mul])
      exact RingHom.congr_fun heq f
    have h1 := AlgHom.congr_fun hcomm q
    change sl2OverUAct D (rot q) = Polynomial.map rot.toRingHom (sl2OverUAct D q) at h1
    rw [hq, Polynomial.map_C] at h1; exact h1
  obtain ⟨m, p₂', hp₂'⟩ := hd_clear (rot q) hrot_u
  -- Apply roti: (-cQ)^m * q = roti (sl2OverCD D p₂') = sl2OverCD D p₂
  let flipCD : MvPolynomial (Fin 2) D →ₐ[D] MvPolynomial (Fin 2) D :=
    MvPolynomial.aeval ![MvPolynomial.X 1, -MvPolynomial.X 0]
  have hroti_cd : roti.comp (sl2OverCD D) = (sl2OverCD D).comp flipCD :=
    MvPolynomial.algHom_ext fun i => by
      have hri : ∀ k, roti (mk (MvPolynomial.X k)) =
          (![bQ, -aQ, dQ, -cQ] : Fin 4 → MvPolynomial (Fin 4) D ⧸ sl2OverIdeal D) k :=
        MvPolynomial.aeval_X _
      have hcd : ∀ k : Fin 2, sl2OverCD D (MvPolynomial.X k) =
          (![cQ, dQ] : Fin 2 → MvPolynomial (Fin 4) D ⧸ sl2OverIdeal D) k :=
        MvPolynomial.aeval_X _
      fin_cases i
      · exact (congrArg roti (hcd 0)).trans ((hri 2).trans (by
          change dQ = sl2OverCD D (flipCD (MvPolynomial.X 0))
          rw [show flipCD (MvPolynomial.X 0) = MvPolynomial.X 1 from MvPolynomial.aeval_X _ 0]
          exact (hcd 1).symm))
      · exact (congrArg roti (hcd 1)).trans ((hri 3).trans (by
          change -cQ = sl2OverCD D (flipCD (MvPolynomial.X 1))
          rw [show flipCD (MvPolynomial.X 1) = -MvPolynomial.X 0 from MvPolynomial.aeval_X _ 1,
            map_neg]
          exact congrArg Neg.neg (hcd 0).symm))
  let p₂ : MvPolynomial (Fin 2) D := (-1 : MvPolynomial (Fin 2) D) ^ m * flipCD p₂'
  have hp₂ : cQ ^ m * q = sl2OverCD D p₂ := by
    have h1 := congrArg roti hp₂'
    have hroti_d : roti dQ = -cQ :=
      MvPolynomial.aeval_X (![bQ, -aQ, dQ, -cQ] : Fin 4 → MvPolynomial (Fin 4) D ⧸ sl2OverIdeal D) 3
    rw [map_mul, map_pow, hroti_d, hrot_inv q] at h1
    have h2 : roti (sl2OverCD D p₂') = sl2OverCD D (flipCD p₂') := AlgHom.congr_fun hroti_cd p₂'
    rw [h2] at h1
    have hsign : (-1 : MvPolynomial (Fin 4) D ⧸ sl2OverIdeal D) ^ m * ((-cQ) ^ m * q) =
        cQ ^ m * q := by
      have hnc : (-cQ : MvPolynomial (Fin 4) D ⧸ sl2OverIdeal D) = (-1 : MvPolynomial (Fin
          4) D ⧸ sl2OverIdeal D) * cQ := (neg_one_mul cQ).symm
      have hns : ((-1 : MvPolynomial (Fin 4) D ⧸ sl2OverIdeal D) ^ 2) = 1 :=
        (sq (-1 : MvPolynomial (Fin 4) D ⧸ sl2OverIdeal D)).trans
          ((neg_mul_neg (1 : MvPolynomial (Fin 4) D ⧸ sl2OverIdeal D) 1).trans (one_mul 1))
      rw [hnc, mul_pow, ← mul_assoc, ← mul_assoc, ← pow_add,
        ← two_mul, pow_mul, hns, one_pow, one_mul]
    rw [show p₂ = (-1) ^ m * flipCD p₂' from rfl, map_mul, map_pow, map_neg, map_one, ← h1, hsign]
  -- Step 3: X 0 ^ m * p₁ = X 1 ^ n * p₂ in MvPolynomial (Fin 2) D, so X 1 ^ n ∣ p₁!
  have hpoly : MvPolynomial.X 0 ^ m * p₁ = MvPolynomial.X 1 ^ n * p₂ := by
    apply sl2OverCD_injective D
    have hc0 : sl2OverCD D (MvPolynomial.X 0) = cQ :=
        (MvPolynomial.aeval_X _ 0 : sl2OverCD D (MvPolynomial.X 0) = cQ)
    have hd1 : sl2OverCD D (MvPolynomial.X 1) = dQ :=
        (MvPolynomial.aeval_X _ 1 : sl2OverCD D (MvPolynomial.X 1) = dQ)
    rw [map_mul, map_mul, map_pow, map_pow, hc0, hd1, ← hp₁, ← hp₂]; ring
  let e0 : Fin 2 →₀ ℕ := Finsupp.single 0 m
  let e1 : Fin 2 →₀ ℕ := Finsupp.single 1 n
  have hmon_pow0 : (MvPolynomial.X 0 ^ m : MvPolynomial (Fin 2) D) = MvPolynomial.monomial e0 1 :=
      by
    rw [MvPolynomial.X_pow_eq_monomial]
  have hmon_pow1 : (MvPolynomial.X 1 ^ n : MvPolynomial (Fin 2) D) = MvPolynomial.monomial e1 1 :=
      by
    rw [MvPolynomial.X_pow_eq_monomial]
  let p : MvPolynomial (Fin 2) D :=
    ∑ k ∈ p₁.support, MvPolynomial.monomial (k - e1) (MvPolynomial.coeff k p₁)
  have hp1_div : p₁ = MvPolynomial.X 1 ^ n * p := by
    conv_lhs => rw [p₁.as_sum]
    rw [hmon_pow1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [MvPolynomial.monomial_mul, one_mul]
    have hkn : n ≤ k 1 := by
      have hne : MvPolynomial.coeff k p₁ ≠ 0 := MvPolynomial.mem_support_iff.mp hk
      have hcl : MvPolynomial.coeff (e0 + k) (MvPolynomial.X 0 ^ m * p₁) =
          MvPolynomial.coeff k p₁ := by
        rw [hmon_pow0, MvPolynomial.coeff_monomial_mul, one_mul]
      rw [hpoly, hmon_pow1] at hcl
      by_contra hlt
      have hle : ¬ e1 ≤ e0 + k := fun h => hlt (by simpa [e1, e0] using h 1)
      rw [MvPolynomial.coeff_monomial_mul'] at hcl
      rw [if_neg hle] at hcl
      exact hne hcl.symm
    have hadd : e1 + (k - e1) = k := by
      ext i; fin_cases i
      · simp [e1]
      · simp [e1]; omega
    rw [hadd]
  have hd_ne : dQ ≠ 0 := fun h => by
    have h0 : sl2OverLocHom D dQ = 0 := by rw [h]; exact (sl2OverLocHom D).map_zero
    have h1 : sl2OverLocHom D dQ =
        algebraMap (MvPolynomial (Fin 3) D)
          (Localization.Away (MvPolynomial.X 2 : MvPolynomial (Fin 3) D)) (MvPolynomial.X 2) :=
      MvPolynomial.aeval_X _ 3
    have hd3_sub : Submonoid.powers (MvPolynomial.X 2 : MvPolynomial (Fin 3) D) ≤
        nonZeroDivisors (MvPolynomial (Fin 3) D) :=
      Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero (MvPolynomial.X_ne_zero 2))
    exact MvPolynomial.X_ne_zero (R := D) 2
      (IsLocalization.injective
        (Localization.Away (MvPolynomial.X 2 : MvPolynomial (Fin 3) D)) hd3_sub
        ((h1.symm.trans h0).trans (map_zero _).symm))
  refine ⟨p, mul_left_cancel₀ (pow_ne_zero n hd_ne) ?_⟩
  have hd1 : sl2OverCD D (MvPolynomial.X 1) = dQ :=
      (MvPolynomial.aeval_X _ 1 : sl2OverCD D (MvPolynomial.X 1) = dQ)
  rw [hp₁, hp1_div, map_mul, map_pow, hd1]

/-- Canonical algebra map `ℂ[c₁, d₁, c₂, d₂] →ₐ[ℂ] Ggrp.Coord`. -/
noncomputable def cd4ToG : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] Ggrp.Coord :=
  MvPolynomial.aeval ![gX 2, gX 3, gX 6, gX 7]

lemma cd4ToG_injective : Function.Injective cd4ToG := by
  have : IsDomain SL2Coord := isDomain_SL2Coord
  let cd1 : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] SL2Coord := sl2OverCD ℂ
  have hcd1 : Function.Injective cd1 := sl2OverCD_injective ℂ
  have hcd2 : Function.Injective (sl2OverCD SL2Coord) := sl2OverCD_injective SL2Coord
  -- Map MvPolynomial (Fin 4) ℂ → MvPolynomial (Fin 2) (MvPolynomial (Fin 2) ℂ) → MvPolynomial (Fin
  -- 2) SL2Coord
  let split4 : MvPolynomial (Fin 4) ℂ →+* MvPolynomial (Fin 2) (MvPolynomial (Fin 2) ℂ) :=
    (MvPolynomial.aeval
      ![MvPolynomial.C (MvPolynomial.X 0), MvPolynomial.C (MvPolynomial.X 1),
        MvPolynomial.X 0, MvPolynomial.X 1]).toRingHom
  let unsplit4 : MvPolynomial (Fin 2) (MvPolynomial (Fin 2) ℂ) →+* MvPolynomial (Fin 4) ℂ :=
    MvPolynomial.eval₂Hom (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1]).toRingHom
      ![MvPolynomial.X 2, MvPolynomial.X 3]
  have hsplit_inj : Function.Injective split4 := Function.LeftInverse.injective (g :=
      unsplit4) <| by
    have hc : unsplit4.comp split4 = RingHom.id _ := by
      apply MvPolynomial.ringHom_ext
      · intro r
        have h1 : split4 (MvPolynomial.C r) = MvPolynomial.C (MvPolynomial.C r) :=
          (MvPolynomial.aeval _).commutes r
        have h2 : unsplit4 (MvPolynomial.C (MvPolynomial.C r)) = MvPolynomial.C r :=
          (MvPolynomial.eval₂Hom_C _ _ _).trans (MvPolynomial.aeval_C _ r)
        exact (congrArg unsplit4 h1).trans h2
      · intro i
        change unsplit4 (split4 (MvPolynomial.X i)) = MvPolynomial.X i
        have hs : ∀ k, split4 (MvPolynomial.X k) =
            (![MvPolynomial.C (MvPolynomial.X 0), MvPolynomial.C (MvPolynomial.X 1),
               MvPolynomial.X 0, MvPolynomial.X 1] :
              Fin 4 → MvPolynomial (Fin 2) (MvPolynomial (Fin 2) ℂ)) k := MvPolynomial.aeval_X _
        rw [hs i]
        fin_cases i
        · exact (MvPolynomial.eval₂Hom_C _ _ _).trans (MvPolynomial.aeval_X _ 0)
        · exact (MvPolynomial.eval₂Hom_C _ _ _).trans (MvPolynomial.aeval_X _ 1)
        · exact MvPolynomial.eval₂Hom_X' _ _ 0
        · exact MvPolynomial.eval₂Hom_X' _ _ 1
    exact fun p => RingHom.congr_fun hc p
  have hmap_inj : Function.Injective
      (MvPolynomial.map cd1.toRingHom :
        MvPolynomial (Fin 2) (MvPolynomial (Fin 2) ℂ) →+* MvPolynomial (Fin 2) SL2Coord) :=
    MvPolynomial.map_injective cd1.toRingHom hcd1
  have hcomp : gToIter.comp cd4ToG.toRingHom =
      ((sl2OverCD SL2Coord).toRingHom.comp (MvPolynomial.map cd1.toRingHom)).comp split4 := by
    apply MvPolynomial.ringHom_ext
    · intro c
      let S2 := MvPolynomial (Fin 4) SL2Coord ⧸ sl2OverIdeal SL2Coord
      have h1 : gToIter (cd4ToG (MvPolynomial.C c)) = algebraMap ℂ S2 c := by
        rw [MvPolynomial.C_eq_algebraMap, cd4ToG.commutes]
        exact MvPolynomial.eval₂Hom_C _ gIterVec c
      have h2 : sl2OverCD SL2Coord (MvPolynomial.map cd1.toRingHom (split4 (MvPolynomial.C c))) =
          algebraMap ℂ S2 c := by
        have hs : split4 (MvPolynomial.C c) = MvPolynomial.C (MvPolynomial.C c) :=
          (MvPolynomial.aeval _).commutes c
        rw [hs, MvPolynomial.map_C]
        exact (congrArg (sl2OverCD SL2Coord) (congrArg MvPolynomial.C (cd1.commutes c))).trans
          ((sl2OverCD SL2Coord).commutes (algebraMap ℂ SL2Coord c))
      exact h1.trans h2.symm
    · intro i
      have hs : ∀ k, split4 (MvPolynomial.X k) =
          (![MvPolynomial.C (MvPolynomial.X 0), MvPolynomial.C (MvPolynomial.X 1),
             MvPolynomial.X 0, MvPolynomial.X 1] :
            Fin 4 → MvPolynomial (Fin 2) (MvPolynomial (Fin 2) ℂ)) k := MvPolynomial.aeval_X _
      have hc4 : ∀ k, cd4ToG (MvPolynomial.X k) = (![gX 2, gX 3, gX 6, gX 7] : Fin 4 → GCoord) k :=
        MvPolynomial.aeval_X _
      have hgi : ∀ k, gToIter (gX k) = gIterVec k := MvPolynomial.eval₂Hom_X' _ gIterVec
      change gToIter (cd4ToG (MvPolynomial.X i)) =
        sl2OverCD SL2Coord (MvPolynomial.map cd1.toRingHom (split4 (MvPolynomial.X i)))
      rw [hc4 i, hs i]
      fin_cases i
      · simp only [Fin.mk_zero, Matrix.cons_val, hgi, gIterVec, MvPolynomial.map_C]
        have hcd0 : cd1.toRingHom (MvPolynomial.X 0) =
            Ideal.Quotient.mk sl2Ideal (MvPolynomial.X 2) := MvPolynomial.aeval_X _ 0
        exact ((sl2OverCD SL2Coord).commutes
          (Ideal.Quotient.mk sl2Ideal (MvPolynomial.X 2))).symm.trans
          (congrArg (fun u => sl2OverCD SL2Coord (MvPolynomial.C u)) hcd0.symm)
      · simp only [Fin.reduceFinMk, Matrix.cons_val, hgi, gIterVec, MvPolynomial.map_C]
        have hcd1' : cd1.toRingHom (MvPolynomial.X 1) =
            Ideal.Quotient.mk sl2Ideal (MvPolynomial.X 3) := MvPolynomial.aeval_X _ 1
        exact ((sl2OverCD SL2Coord).commutes
          (Ideal.Quotient.mk sl2Ideal (MvPolynomial.X 3))).symm.trans
          (congrArg (fun u => sl2OverCD SL2Coord (MvPolynomial.C u)) hcd1'.symm)
      · simp only [Fin.reduceFinMk, Matrix.cons_val, hgi, gIterVec, MvPolynomial.map_X]
        exact (MvPolynomial.aeval_X
          (![Ideal.Quotient.mk (sl2OverIdeal SL2Coord) (MvPolynomial.X 2),
             Ideal.Quotient.mk (sl2OverIdeal SL2Coord) (MvPolynomial.X 3)] :
            Fin 2 → MvPolynomial (Fin 4) SL2Coord ⧸ sl2OverIdeal SL2Coord) 0).symm
      · simp only [Fin.reduceFinMk, Matrix.cons_val, hgi, gIterVec, MvPolynomial.map_X]
        exact (MvPolynomial.aeval_X
          (![Ideal.Quotient.mk (sl2OverIdeal SL2Coord) (MvPolynomial.X 2),
             Ideal.Quotient.mk (sl2OverIdeal SL2Coord) (MvPolynomial.X 3)] :
            Fin 2 → MvPolynomial (Fin 4) SL2Coord ⧸ sl2OverIdeal SL2Coord) 1).symm
  intro p₁ p₂ h
  apply hsplit_inj; apply hmap_inj; apply hcd2
  exact (RingHom.congr_fun hcomp p₁).symm.trans
    ((congrArg gToIter h).trans (RingHom.congr_fun hcomp p₂))

lemma cd4ToG_mem_huInv (p : MvPolynomial (Fin 4) ℂ) :
    cd4ToG p ∈ leftInvariants HuSub := by
  have heq : (leftCoact HuSub).comp cd4ToG =
      (Algebra.TensorProduct.includeRight (R := ℂ) (A := HuCoord) (B := GCoord)).comp cd4ToG :=
    MvPolynomial.algHom_ext fun i => by
      simp only [AlgHom.comp_apply, cd4ToG, MvPolynomial.aeval_X,
        Algebra.TensorProduct.includeRight_apply]
      have hHu : ∀ k, HuSub.res.toAlgHom (gX k) = huResVec k := huSub_res
      fin_cases i <;>
        (simp only [Fin.mk_zero, Fin.reduceFinMk, Matrix.cons_val]; rw [leftCoact_gX]
         simp only [gComulVec, Matrix.cons_val, map_add, Algebra.TensorProduct.map_tmul,
           AlgHom.id_apply, hHu, huResVec, TensorProduct.zero_tmul, zero_add])
  exact AlgHom.congr_fun heq p

private abbrev GIterS2 : Type := MvPolynomial (Fin 4) SL2Coord ⧸ sl2OverIdeal SL2Coord

private noncomputable def gToIterAlgDef : GCoord →ₐ[ℂ] GIterS2 where
  toRingHom := gToIter
  commutes' c := by
    change gToIter (gMk (MvPolynomial.C c)) =
      Ideal.Quotient.mk gRelOver (MvPolynomial.C (algebraMap ℂ SL2Coord c))
    exact MvPolynomial.eval₂Hom_C _ gIterVec c

private lemma mem_huInv_step1 (f : Ggrp.Coord) (hf : f ∈ leftInvariants HuSub) :
    ∃ P : MvPolynomial (Fin 2) SL2Coord, sl2OverCD SL2Coord P = gToIter f := by
  have : IsDomain SL2Coord := isDomain_SL2Coord
  have hfeq : leftCoact HuSub f = 1 ⊗ₜ[ℂ] f := hf
  let u2Alg : HuCoord →ₐ[ℂ] Polynomial GIterS2 :=
    (Polynomial.mapAlgHom (Algebra.ofId ℂ GIterS2)).comp
      (MvPolynomial.aeval (![0, (Polynomial.X : Polynomial ℂ)] : Fin 2 → Polynomial ℂ))
  let cAlg : GCoord →ₐ[ℂ] Polynomial GIterS2 :=
    { toRingHom := Polynomial.C.comp gToIterAlgDef.toRingHom
      commutes' := fun c => by
        change Polynomial.C (gToIterAlgDef (algebraMap ℂ GCoord c)) =
          algebraMap ℂ (Polynomial GIterS2) c
        rw [gToIterAlgDef.commutes]; rfl }
  have hu2c : ∀ a b, Commute (u2Alg a) (cAlg b) := fun a b =>
    show u2Alg a * Polynomial.C (gToIterAlgDef b) = Polynomial.C (gToIterAlgDef b) * u2Alg a from
      Polynomial.ext fun n => by
        rw [Polynomial.coeff_mul_C, Polynomial.coeff_C_mul]; exact mul_comm _ _
  let p2Ring : HuCoord ⊗[ℂ] GCoord →+* Polynomial GIterS2 :=
    (Algebra.TensorProduct.lift u2Alg cAlg hu2c).toRingHom
  have hproj2 : ∀ g : Ggrp.Coord, p2Ring (leftCoact HuSub g) = sl2OverUAct SL2Coord (gToIter g) :=
      by
    have hgen : (p2Ring.comp (leftCoact HuSub).toRingHom).comp gMk.toRingHom =
        ((sl2OverUAct SL2Coord).toRingHom.comp gToIter).comp gMk.toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        have h1 : p2Ring (leftCoact HuSub (gMk (MvPolynomial.C c))) =
            algebraMap ℂ (Polynomial GIterS2) c := by
          change (Algebra.TensorProduct.lift u2Alg cAlg hu2c)
            (leftCoact HuSub (algebraMap ℂ GCoord c)) = _
          rw [(leftCoact HuSub).commutes, AlgHom.commutes]
        have h2 : sl2OverUAct SL2Coord (gToIter (gMk (MvPolynomial.C c))) =
            algebraMap ℂ (Polynomial GIterS2) c := by
          change sl2OverUAct SL2Coord (gToIterAlgDef (algebraMap ℂ GCoord c)) = _
          rw [gToIterAlgDef.commutes]
          change sl2OverUAct SL2Coord (algebraMap SL2Coord GIterS2 (algebraMap ℂ SL2Coord c)) = _
          rw [(sl2OverUAct SL2Coord).commutes]; rfl
        exact h1.trans h2.symm
      · intro i
        have hHu : ∀ k, HuSub.res.toAlgHom (gX k) = huResVec k := huSub_res
        have hgi : ∀ k, gToIterAlgDef (gX k) = gIterVec k := MvPolynomial.eval₂Hom_X' _ gIterVec
        have hgi' : ∀ k, gToIterAlgDef.toRingHom (gX k) = gIterVec k := hgi
        have hsl2 : ∀ k : Fin 4,
            sl2OverUAct SL2Coord (Ideal.Quotient.mk gRelOver (MvPolynomial.X k)) =
            (![Polynomial.C (Ideal.Quotient.mk gRelOver (MvPolynomial.X 0)) +
                 Polynomial.C (Ideal.Quotient.mk gRelOver (MvPolynomial.X 2)) * Polynomial.X,
               Polynomial.C (Ideal.Quotient.mk gRelOver (MvPolynomial.X 1)) +
                 Polynomial.C (Ideal.Quotient.mk gRelOver (MvPolynomial.X 3)) * Polynomial.X,
               Polynomial.C (Ideal.Quotient.mk gRelOver (MvPolynomial.X 2)),
               Polynomial.C (Ideal.Quotient.mk gRelOver (MvPolynomial.X 3))] :
              Fin 4 → Polynomial GIterS2) k := MvPolynomial.aeval_X _
        have hsl2C : ∀ s : SL2Coord,
            sl2OverUAct SL2Coord (Ideal.Quotient.mk gRelOver (MvPolynomial.C s)) =
            Polynomial.C (Ideal.Quotient.mk gRelOver (MvPolynomial.C s)) :=
          fun s => (sl2OverUAct SL2Coord).commutes s
        have hxc : ∀ t : GIterS2, Polynomial.X * Polynomial.C t = Polynomial.C t * Polynomial.X :=
          fun t => Polynomial.ext fun d => by
            rw [Polynomial.coeff_mul_C, Polynomial.coeff_C_mul, Polynomial.coeff_X]
            split_ifs <;> simp only [mul_one, one_mul, mul_zero, zero_mul]
        change (Algebra.TensorProduct.lift u2Alg cAlg hu2c) (leftCoact HuSub (gX i)) =
          sl2OverUAct SL2Coord (gToIterAlgDef (gX i))
        rw [leftCoact_gX, hgi i]
        fin_cases i <;>
          (simp only [Fin.mk_zero, Fin.reduceFinMk, gComulVec, Matrix.cons_val, map_add,
             Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lift_tmul, AlgHom.id_apply,
             hHu, huResVec, u2Alg, cAlg, AlgHom.comp_apply, AlgHom.coe_mk, RingHom.coe_comp,
             Function.comp_apply, hgi', gIterVec, Polynomial.coe_mapAlgHom]
           repeat rw [MvPolynomial.aeval_X]
           try dsimp only [Matrix.cons_val]
           repeat rw [map_one]
           repeat rw [Polynomial.map_one]
           repeat rw [map_zero]
           repeat rw [Polynomial.map_zero]
           repeat rw [Polynomial.map_X]
           repeat rw [one_mul]
           repeat rw [zero_mul]
           repeat rw [add_zero]
           repeat rw [zero_add]
           try rw [hsl2C]
           try rw [hsl2]
           try dsimp only [Matrix.cons_val]
           try rw [hxc (Ideal.Quotient.mk gRelOver _)]
           try rfl)
    intro g; obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective g
    exact RingHom.congr_fun hgen q
  have hu2 : sl2OverUAct SL2Coord (gToIter f) = Polynomial.C (gToIter f) := by
    rw [← hproj2 f, hfeq]
    change u2Alg 1 * Polynomial.C (gToIterAlgDef f) = _
    rw [map_one, one_mul]; rfl
  exact sl2Over_u_inv SL2Coord (gToIter f) hu2

private noncomputable def gIterIncSL2 : SL2Coord →+* GIterS2 :=
  (Ideal.Quotient.mk (sl2OverIdeal SL2Coord)).comp MvPolynomial.C

private noncomputable def gIterCdPoly : MvPolynomial (Fin 2) SL2Coord →+* Polynomial GIterS2 :=
  MvPolynomial.eval₂Hom
    ((Polynomial.mapRingHom
      ((Ideal.Quotient.mk (sl2OverIdeal SL2Coord)).comp
        (MvPolynomial.C.comp (RingHom.id SL2Coord)))).comp (sl2OverUAct ℂ).toRingHom)
    ![Polynomial.C (Ideal.Quotient.mk (sl2OverIdeal SL2Coord) (MvPolynomial.X 2)),
      Polynomial.C (Ideal.Quotient.mk (sl2OverIdeal SL2Coord) (MvPolynomial.X 3))]

private noncomputable def gIterP1Alg : HuCoord ⊗[ℂ] GCoord →ₐ[ℂ] Polynomial GIterS2 :=
  Algebra.TensorProduct.lift
    ((Polynomial.mapAlgHom (Algebra.ofId ℂ GIterS2)).comp
      (MvPolynomial.aeval (![(Polynomial.X : Polynomial ℂ), 0] : Fin 2 → Polynomial ℂ)))
    { toRingHom := Polynomial.C.comp gToIterAlgDef.toRingHom
      commutes' := fun c => by
        change Polynomial.C (gToIterAlgDef (algebraMap ℂ GCoord c)) =
          algebraMap ℂ (Polynomial GIterS2) c
        rw [gToIterAlgDef.commutes]; rfl }
    (fun _ b => show _ * Polynomial.C (gToIterAlgDef b) = Polynomial.C (gToIterAlgDef b) * _ from
      Polynomial.ext fun _ => by
        rw [Polynomial.coeff_mul_C, Polynomial.coeff_C_mul]; exact mul_comm _ _)

private lemma gIterP1Alg_tmul (u : HuCoord) (g : GCoord) :
    gIterP1Alg (u ⊗ₜ[ℂ] g) =
      Polynomial.map (algebraMap ℂ GIterS2)
        (MvPolynomial.aeval (![(Polynomial.X : Polynomial ℂ), 0] : Fin 2 → Polynomial ℂ) u) *
        Polynomial.C (gToIterAlgDef g) := rfl

private lemma mem_huInv_step2_C :
    ((gIterP1Alg.toRingHom.comp (leftCoact HuSub).toRingHom).comp
      (gFromIter.comp (sl2OverCD SL2Coord).toRingHom)).comp
      (MvPolynomial.C.comp (Ideal.Quotient.mk sl2Ideal)) =
    gIterCdPoly.comp (MvPolynomial.C.comp (Ideal.Quotient.mk sl2Ideal)) := by
  have hHu : ∀ k, HuSub.res.toAlgHom (gX k) = huResVec k := huSub_res
  have hgi : ∀ k, gToIterAlgDef (gX k) = gIterVec k := MvPolynomial.eval₂Hom_X' _ gIterVec
  have hmc : ∀ u : SL2Coord,
      Polynomial.map gIterIncSL2 (Polynomial.C u) = Polynomial.C (gIterIncSL2 u) :=
    fun _ => Polynomial.map_C gIterIncSL2
  have hxc : ∀ t : GIterS2, Polynomial.X * Polynomial.C t = Polynomial.C t * Polynomial.X :=
    fun t => Polynomial.ext fun d => by
      rw [Polynomial.coeff_mul_C, Polynomial.coeff_C_mul, Polynomial.coeff_X]
      split_ifs <;> simp only [mul_one, one_mul, mul_zero, zero_mul]
  apply MvPolynomial.ringHom_ext
  · intro c
    have h1 : gIterP1Alg (leftCoact HuSub (gFromIter (sl2OverCD SL2Coord
        (MvPolynomial.C (Ideal.Quotient.mk sl2Ideal (MvPolynomial.C c)))))) =
        algebraMap ℂ (Polynomial GIterS2) c := by
      have hc : gFromIter (sl2OverCD SL2Coord
          (MvPolynomial.C (Ideal.Quotient.mk sl2Ideal (MvPolynomial.C c)))) =
          algebraMap ℂ GCoord c :=
        (congrArg gFromIter ((sl2OverCD SL2Coord).commutes
          (Ideal.Quotient.mk sl2Ideal (MvPolynomial.C c)))).trans
          ((MvPolynomial.eval₂Hom_C gSl2ToG.toRingHom _ _).trans (gSl2ToG.commutes c))
      rw [hc, (leftCoact HuSub).commutes]; exact gIterP1Alg.commutes c
    have h2 : Polynomial.map gIterIncSL2 (sl2OverUAct ℂ
        (Ideal.Quotient.mk sl2Ideal (MvPolynomial.C c))) =
        algebraMap ℂ (Polynomial GIterS2) c :=
      (congrArg (Polynomial.map gIterIncSL2) ((sl2OverUAct ℂ).commutes c)).trans
        (Polynomial.map_C gIterIncSL2)
    have hcdC0 : gIterCdPoly (MvPolynomial.C (Ideal.Quotient.mk sl2Ideal (MvPolynomial.C c))) =
        Polynomial.map gIterIncSL2 (sl2OverUAct ℂ
          (Ideal.Quotient.mk sl2Ideal (MvPolynomial.C c))) :=
      MvPolynomial.eval₂Hom_C _ _ _
    exact h1.trans (h2.symm.trans hcdC0.symm)
  · intro j
    have hsc : ∀ k : Fin 4,
        gFromIter (sl2OverCD SL2Coord (MvPolynomial.C
          (Ideal.Quotient.mk sl2Ideal (MvPolynomial.X k)))) =
          (![gX 0, gX 1, gX 2, gX 3] : Fin 4 → GCoord) k := fun k =>
      (congrArg gFromIter ((sl2OverCD SL2Coord).commutes
        (Ideal.Quotient.mk sl2Ideal (MvPolynomial.X k)))).trans
        ((MvPolynomial.eval₂Hom_C gSl2ToG.toRingHom _ _).trans (MvPolynomial.aeval_X _ k))
    have hu1 : ∀ k : Fin 4,
        sl2OverUAct ℂ (Ideal.Quotient.mk sl2Ideal (MvPolynomial.X k)) =
        (![Polynomial.C (Ideal.Quotient.mk sl2Ideal (MvPolynomial.X 0)) +
             Polynomial.C (Ideal.Quotient.mk sl2Ideal (MvPolynomial.X 2)) * Polynomial.X,
           Polynomial.C (Ideal.Quotient.mk sl2Ideal (MvPolynomial.X 1)) +
             Polynomial.C (Ideal.Quotient.mk sl2Ideal (MvPolynomial.X 3)) * Polynomial.X,
           Polynomial.C (Ideal.Quotient.mk sl2Ideal (MvPolynomial.X 2)),
           Polynomial.C (Ideal.Quotient.mk sl2Ideal (MvPolynomial.X 3))] :
          Fin 4 → Polynomial SL2Coord) k := MvPolynomial.aeval_X _
    have hcdC : gIterCdPoly (MvPolynomial.C (Ideal.Quotient.mk sl2Ideal (MvPolynomial.X j))) =
        Polynomial.map gIterIncSL2
          (sl2OverUAct ℂ (Ideal.Quotient.mk sl2Ideal (MvPolynomial.X j))) :=
      MvPolynomial.eval₂Hom_C _ _ _
    refine Eq.trans ?_ hcdC.symm
    change gIterP1Alg (leftCoact HuSub (gFromIter (sl2OverCD SL2Coord
      (MvPolynomial.C (Ideal.Quotient.mk sl2Ideal (MvPolynomial.X j)))))) = _
    rw [hsc j, hu1 j]
    have hma : ∀ a b : SL2Coord,
        Polynomial.map gIterIncSL2 (Polynomial.C a + Polynomial.C b * Polynomial.X) =
          Polynomial.C (gIterIncSL2 a) + Polynomial.X * Polynomial.C (gIterIncSL2 b) :=
      fun a b => by
        rw [Polynomial.map_add, Polynomial.map_mul, hmc, hmc, Polynomial.map_X, hxc]
    fin_cases j <;>
      (dsimp only [Fin.mk_zero, Fin.reduceFinMk, Matrix.cons_val]
       rw [leftCoact_gX]
       simp only [gComulVec, Matrix.cons_val, map_add, Algebra.TensorProduct.map_tmul,
         AlgHom.id_apply, hHu, huResVec, gIterP1Alg_tmul, hgi]
       try rw [MvPolynomial.aeval_X]
       try dsimp only [Matrix.cons_val, gIterVec]
       repeat rw [map_one]
       repeat rw [Polynomial.map_one]
       repeat rw [map_zero]
       repeat rw [Polynomial.map_zero]
       try rw [Polynomial.map_X]
       try rw [hmc (Ideal.Quotient.mk sl2Ideal _)]
       repeat rw [one_mul]
       repeat rw [zero_mul]
       repeat rw [zero_add]
       first | rfl | exact (hma _ _).symm)

private lemma mem_huInv_step2 (f : Ggrp.Coord) (hf : f ∈ leftInvariants HuSub)
    (P : MvPolynomial (Fin 2) SL2Coord) (hP : sl2OverCD SL2Coord P = gToIter f) :
    gIterCdPoly P = Polynomial.C (sl2OverCD SL2Coord P) := by
  have hfeq : leftCoact HuSub f = 1 ⊗ₜ[ℂ] f := hf
  have hring : (gIterP1Alg.toRingHom.comp (leftCoact HuSub).toRingHom).comp
      (gFromIter.comp (sl2OverCD SL2Coord).toRingHom) = gIterCdPoly := by
    apply MvPolynomial.ringHom_ext
    · intro s; obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective s
      exact RingHom.congr_fun mem_huInv_step2_C r
    · intro k
      have hHu : ∀ j, HuSub.res.toAlgHom (gX j) = huResVec j := huSub_res
      have hgi : ∀ j, gToIterAlgDef (gX j) = gIterVec j := MvPolynomial.eval₂Hom_X' _ gIterVec
      have hfk : ∀ j : Fin 2, gFromIter (sl2OverCD SL2Coord (MvPolynomial.X j)) =
          (![gX 6, gX 7] : Fin 2 → GCoord) j := fun j => by
        fin_cases j
        · exact (congrArg gFromIter (MvPolynomial.aeval_X _ 0)).trans
            (MvPolynomial.eval₂Hom_X' gSl2ToG.toRingHom ![gX 4, gX 5, gX 6, gX 7] 2)
        · exact (congrArg gFromIter (MvPolynomial.aeval_X _ 1)).trans
            (MvPolynomial.eval₂Hom_X' gSl2ToG.toRingHom ![gX 4, gX 5, gX 6, gX 7] 3)
      have hcdX : ∀ j : Fin 2, gIterCdPoly (MvPolynomial.X j) =
          (![Polynomial.C (Ideal.Quotient.mk (sl2OverIdeal SL2Coord) (MvPolynomial.X 2)),
             Polynomial.C (Ideal.Quotient.mk (sl2OverIdeal SL2Coord) (MvPolynomial.X 3))] :
            Fin 2 → Polynomial GIterS2) j := MvPolynomial.eval₂Hom_X' _ _
      change gIterP1Alg (leftCoact HuSub (gFromIter (sl2OverCD SL2Coord (MvPolynomial.X k)))) =
        gIterCdPoly (MvPolynomial.X k)
      rw [hfk k, hcdX k]
      fin_cases k <;>
        (dsimp only [Fin.mk_zero, Fin.reduceFinMk, Matrix.cons_val]
         rw [leftCoact_gX]
         simp only [gComulVec, Matrix.cons_val, map_add, Algebra.TensorProduct.map_tmul,
           AlgHom.id_apply, hHu, huResVec, gIterP1Alg_tmul, hgi, gIterVec,
           map_one, map_zero, Polynomial.map_one, Polynomial.map_zero,
           one_mul, zero_mul, zero_add]
         rfl)
  have hf_from : gFromIter (sl2OverCD SL2Coord P) = f := by
    rw [hP]; exact gFromIter_gToIter f
  have h1 : gIterCdPoly P = gIterP1Alg (leftCoact HuSub (gFromIter (sl2OverCD SL2Coord P))) :=
    (RingHom.congr_fun hring P).symm
  rw [hf_from, hfeq] at h1
  rw [h1, hP, gIterP1Alg_tmul, map_one, Polynomial.map_one, one_mul]; rfl

private lemma mem_huInv_poly_k (P : MvPolynomial (Fin 2) SL2Coord)
    (hcdP : gIterCdPoly P = Polynomial.C (sl2OverCD SL2Coord P)) (k : ℕ) :
    sl2OverCD SL2Coord (∑ m ∈ P.support,
      MvPolynomial.monomial m ((sl2OverUAct ℂ (MvPolynomial.coeff m P)).coeff k)) =
    (Polynomial.C (sl2OverCD SL2Coord P)).coeff k := by
  let cdPoly := gIterCdPoly
  let incSL2 := gIterIncSL2
  rw [← hcdP]
  have hl : sl2OverCD SL2Coord (∑ m ∈ P.support,
      MvPolynomial.monomial m ((sl2OverUAct ℂ (MvPolynomial.coeff m P)).coeff k)) =
      ∑ m ∈ P.support, sl2OverCD SL2Coord
        (MvPolynomial.monomial m ((sl2OverUAct ℂ (MvPolynomial.coeff m P)).coeff k)) :=
    map_sum (sl2OverCD SL2Coord) _ _
  have hr : (cdPoly P).coeff k =
      ∑ m ∈ P.support, (cdPoly (MvPolynomial.monomial m (MvPolynomial.coeff m P))).coeff k := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum cdPoly, Polynomial.finsetSum_coeff]
  rw [hl, hr]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hcC : cdPoly (MvPolynomial.C (MvPolynomial.coeff m P)) =
      Polynomial.map incSL2 (sl2OverUAct ℂ (MvPolynomial.coeff m P)) :=
    MvPolynomial.eval₂Hom_C _ _ _
  have hprod : cdPoly (m.prod fun i e => MvPolynomial.X i ^ e) =
      Polynomial.C (sl2OverCD SL2Coord (m.prod fun i e => MvPolynomial.X i ^ e)) := by
    have hx : ∀ i : Fin 2, cdPoly (MvPolynomial.X i) =
        Polynomial.C (sl2OverCD SL2Coord (MvPolynomial.X i)) := fun i =>
      (MvPolynomial.eval₂Hom_X' _ _ i).trans (by
        fin_cases i
        · exact congrArg Polynomial.C (MvPolynomial.aeval_X
            (![Ideal.Quotient.mk (sl2OverIdeal SL2Coord) (MvPolynomial.X 2),
               Ideal.Quotient.mk (sl2OverIdeal SL2Coord) (MvPolynomial.X 3)] :
              Fin 2 → MvPolynomial (Fin 4) SL2Coord ⧸ sl2OverIdeal SL2Coord) 0).symm
        · exact congrArg Polynomial.C (MvPolynomial.aeval_X
            (![Ideal.Quotient.mk (sl2OverIdeal SL2Coord) (MvPolynomial.X 2),
               Ideal.Quotient.mk (sl2OverIdeal SL2Coord) (MvPolynomial.X 3)] :
              Fin 2 → MvPolynomial (Fin 4) SL2Coord ⧸ sl2OverIdeal SL2Coord) 1).symm)
    have hfp : (m.prod fun i e => (MvPolynomial.X i : MvPolynomial (Fin 2) SL2Coord) ^ e) =
        MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 := by
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    let cR : GIterS2 →+* Polynomial GIterS2 := Polynomial.C
    have h1 : cdPoly (MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1) =
        cR (sl2OverCD SL2Coord (MvPolynomial.X 0)) ^ m 0 *
          cR (sl2OverCD SL2Coord (MvPolynomial.X 1)) ^ m 1 := by
      rw [map_mul cdPoly, map_pow cdPoly, map_pow cdPoly, hx 0, hx 1]
    have h2 : cR (sl2OverCD SL2Coord (MvPolynomial.X 0)) ^ m 0 *
          cR (sl2OverCD SL2Coord (MvPolynomial.X 1)) ^ m 1 =
        cR (sl2OverCD SL2Coord (MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1)) := by
      rw [← map_pow cR, ← map_pow cR, ← map_mul cR]
      exact congrArg cR
        ((map_mul (sl2OverCD SL2Coord) (MvPolynomial.X 0 ^ m 0)
          (MvPolynomial.X 1 ^ m 1)).trans
          (congrArg₂ (· * ·) (map_pow (sl2OverCD SL2Coord) _ _)
            (map_pow (sl2OverCD SL2Coord) _ _))).symm
    rw [hfp]; exact h1.trans h2
  have hrm : (cdPoly (MvPolynomial.monomial m (MvPolynomial.coeff m P))).coeff k =
      incSL2 ((sl2OverUAct ℂ (MvPolynomial.coeff m P)).coeff k) *
        sl2OverCD SL2Coord (m.prod fun i e => MvPolynomial.X i ^ e) := by
    let q0 : Polynomial SL2Coord := sl2OverUAct ℂ (MvPolynomial.coeff m P)
    let s0 : GIterS2 := sl2OverCD SL2Coord (m.prod fun i e => MvPolynomial.X i ^ e)
    have h1' : cdPoly (MvPolynomial.monomial m (MvPolynomial.coeff m P)) =
        Polynomial.map incSL2 q0 * Polynomial.C s0 := by
      rw [MvPolynomial.monomial_eq, map_mul cdPoly, hcC, hprod]
    have h2' : (Polynomial.map incSL2 q0 * Polynomial.C s0).coeff k =
        (Polynomial.map incSL2 q0).coeff k * s0 := Polynomial.coeff_mul_C _ _ _
    have h3' : (Polynomial.map incSL2 q0).coeff k = incSL2 (q0.coeff k) :=
      Polynomial.coeff_map incSL2 k
    exact (congrArg (fun u => u.coeff k) h1').trans (h2'.trans (congrArg (· * s0) h3'))
  rw [hrm]
  have hme : MvPolynomial.monomial m ((sl2OverUAct ℂ (MvPolynomial.coeff m P)).coeff k) =
      MvPolynomial.C ((sl2OverUAct ℂ (MvPolynomial.coeff m P)).coeff k) *
        (m.prod fun i e => MvPolynomial.X i ^ e) := MvPolynomial.monomial_eq
  exact (congrArg (sl2OverCD SL2Coord) hme).trans
    (((sl2OverCD SL2Coord).map_mul _ _).trans
      (congrArg (· * _) ((sl2OverCD SL2Coord).commutes _)))

private lemma mem_huInv_sum_coeff (P : MvPolynomial (Fin 2) SL2Coord)
    (m : Fin 2 →₀ ℕ) (hmP : m ∈ P.support) (k : ℕ) :
    (∑ x ∈ P.support, MvPolynomial.coeff m
      (MvPolynomial.monomial x ((sl2OverUAct ℂ (MvPolynomial.coeff x P)).coeff k))) =
    (sl2OverUAct ℂ (MvPolynomial.coeff m P)).coeff k := by
  rw [Finset.sum_eq_single m
    (fun b _ hb => by rw [MvPolynomial.coeff_monomial, if_neg hb])
    (fun h => False.elim (h hmP)),
    MvPolynomial.coeff_monomial, if_pos rfl]

private lemma mem_huInv_coeff (P : MvPolynomial (Fin 2) SL2Coord)
    (hcdP : gIterCdPoly P = Polynomial.C (sl2OverCD SL2Coord P)) (m : Fin 2 →₀ ℕ) :
    sl2OverUAct ℂ (MvPolynomial.coeff m P) = Polynomial.C (MvPolynomial.coeff m P) := by
  by_cases hmP : m ∈ P.support
  · have : IsDomain SL2Coord := isDomain_SL2Coord
    refine Polynomial.ext fun k => ?_
    have hk := mem_huInv_poly_k P hcdP k
    rw [Polynomial.coeff_C] at hk
    have hcr : (Polynomial.C (MvPolynomial.coeff m P)).coeff k =
        if k = 0 then MvPolynomial.coeff m P else 0 := Polynomial.coeff_C
    refine Eq.trans ?_ hcr.symm
    by_cases hk0 : k = 0
    · subst hk0; rw [if_pos rfl] at hk ⊢
      have hcm := congrArg (MvPolynomial.coeff m) (sl2OverCD_injective SL2Coord hk)
      rw [MvPolynomial.coeff_sum] at hcm
      exact (mem_huInv_sum_coeff P m hmP 0).symm.trans hcm
    · rw [if_neg hk0] at hk ⊢
      rw [← map_zero (sl2OverCD SL2Coord)] at hk
      have hcm := congrArg (MvPolynomial.coeff m) (sl2OverCD_injective SL2Coord hk)
      rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_zero] at hcm
      exact (mem_huInv_sum_coeff P m hmP k).symm.trans hcm
  · have h0 : MvPolynomial.coeff m P = 0 := MvPolynomial.notMem_support_iff.mp hmP
    exact (congrArg (sl2OverUAct ℂ) h0).trans
      ((map_zero (sl2OverUAct ℂ)).trans ((map_zero Polynomial.C).symm.trans
        (congrArg Polynomial.C h0.symm)))

lemma mem_huInv_iff (f : Ggrp.Coord) :
    f ∈ leftInvariants HuSub ↔ ∃ p : MvPolynomial (Fin 4) ℂ, cd4ToG p = f := by
  refine ⟨fun hf => ?_, fun ⟨p, hp⟩ => hp ▸ cd4ToG_mem_huInv p⟩
  obtain ⟨P, hP⟩ := mem_huInv_step1 f hf
  let incSL2 := gIterIncSL2
  have hcdP : gIterCdPoly P = Polynomial.C (sl2OverCD SL2Coord P) := mem_huInv_step2 f hf P hP
  have hf_from : gFromIter (sl2OverCD SL2Coord P) = f := by
    rw [hP]; exact gFromIter_gToIter f
  have hcoeff_inv : ∀ m : Fin 2 →₀ ℕ,
      sl2OverUAct ℂ (MvPolynomial.coeff m P) = Polynomial.C (MvPolynomial.coeff m P) :=
    mem_huInv_coeff P hcdP
  -- Assemble p : MvPolynomial (Fin 4) ℂ from the lifts of `coeff m P`
  have hlift_m : ∀ m : Fin 2 →₀ ℕ, ∃ qm : MvPolynomial (Fin 2) ℂ,
      sl2OverCD ℂ qm = MvPolynomial.coeff m P :=
    fun m => sl2Over_u_inv ℂ (MvPolynomial.coeff m P) (hcoeff_inv m)
  choose qm hqm using hlift_m
  let emb12 : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 4) ℂ :=
    MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1]
  let p : MvPolynomial (Fin 4) ℂ :=
    ∑ m ∈ P.support, emb12 (qm m) * (MvPolynomial.X 2 ^ (m 0) * MvPolynomial.X 3 ^ (m 1))
  refine ⟨p, ?_⟩
  rw [← hf_from]
  let gFromS2 : GIterS2 →+* GCoord := gFromIter
  have hrhs : gFromIter (sl2OverCD SL2Coord P) =
      ∑ m ∈ P.support, gFromS2 (sl2OverCD SL2Coord
        (MvPolynomial.monomial m (MvPolynomial.coeff m P))) := by
    change gFromS2 (sl2OverCD SL2Coord P) = _
    conv_lhs => rw [P.as_sum]
    rw [map_sum (sl2OverCD SL2Coord), map_sum gFromS2]
  rw [hrhs]
  simp only [p, map_sum, map_mul, map_pow]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hmul : gFromS2 (sl2OverCD SL2Coord
      (MvPolynomial.monomial m (MvPolynomial.coeff m P))) =
      gFromIter (sl2OverCD SL2Coord (MvPolynomial.C (MvPolynomial.coeff m P))) *
        gFromS2 (sl2OverCD SL2Coord (m.prod fun i e => MvPolynomial.X i ^ e)) := by
    rw [MvPolynomial.monomial_eq]
    exact (congrArg gFromS2 (map_mul (sl2OverCD SL2Coord) _ _)).trans (map_mul gFromS2 _ _)
  rw [hmul, ← hqm m]
  congr 1
  · let rhsAlg : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] GCoord :=
      { toRingHom := gFromIter.comp (incSL2.comp (sl2OverCD ℂ).toRingHom)
        commutes' := fun c =>
          (congrArg gFromIter (congrArg incSL2 ((sl2OverCD ℂ).commutes c))).trans
            ((MvPolynomial.eval₂Hom_C gSl2ToG.toRingHom _ _).trans (gSl2ToG.commutes c)) }
    have he : cd4ToG.comp emb12 = rhsAlg :=
      MvPolynomial.algHom_ext fun i => by
        fin_cases i
        · exact (congrArg cd4ToG (MvPolynomial.aeval_X _ 0)).trans
            ((MvPolynomial.aeval_X _ 0).trans
              (((MvPolynomial.eval₂Hom_C gSl2ToG.toRingHom _ _).trans
                (MvPolynomial.aeval_X _ 2)).symm.trans
                (congrArg (fun u => gFromIter (incSL2 u)) (MvPolynomial.aeval_X _ 0).symm)))
        · exact (congrArg cd4ToG (MvPolynomial.aeval_X _ 1)).trans
            ((MvPolynomial.aeval_X _ 1).trans
              (((MvPolynomial.eval₂Hom_C gSl2ToG.toRingHom _ _).trans
                (MvPolynomial.aeval_X _ 3)).symm.trans
                (congrArg (fun u => gFromIter (incSL2 u)) (MvPolynomial.aeval_X _ 1).symm)))
    exact (AlgHom.congr_fun he (qm m)).trans
      (congrArg gFromIter ((sl2OverCD SL2Coord).commutes (sl2OverCD ℂ (qm m))).symm)
  · rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
      show cd4ToG (MvPolynomial.X 2) = gX 6 from MvPolynomial.aeval_X _ 2,
      show cd4ToG (MvPolynomial.X 3) = gX 7 from MvPolynomial.aeval_X _ 3,
      map_mul (sl2OverCD SL2Coord), map_pow (sl2OverCD SL2Coord), map_pow (sl2OverCD SL2Coord),
      map_mul gFromS2, map_pow gFromS2, map_pow gFromS2,
      show gFromS2 (sl2OverCD SL2Coord (MvPolynomial.X 0)) = gX 6 from
        (congrArg gFromIter (MvPolynomial.aeval_X _ 0)).trans
          (MvPolynomial.eval₂Hom_X' gSl2ToG.toRingHom _ 2),
      show gFromS2 (sl2OverCD SL2Coord (MvPolynomial.X 1)) = gX 7 from
        (congrArg gFromIter (MvPolynomial.aeval_X _ 1)).trans
          (MvPolynomial.eval₂Hom_X' gSl2ToG.toRingHom _ 3)]

/-- Canonical isomorphism `MvPolynomial (Fin 4) ℂ ≃ₐ[ℂ] leftInvariants HuSub`. -/
noncomputable def huInvEquiv : MvPolynomial (Fin 4) ℂ ≃ₐ[ℂ] leftInvariants HuSub :=
  AlgEquiv.ofBijective
    (AlgHom.codRestrict cd4ToG (leftInvariants HuSub) cd4ToG_mem_huInv)
    ⟨fun _ _ h => cd4ToG_injective (congrArg Subtype.val h),
     fun ⟨f, hf⟩ => let ⟨p, hp⟩ := (mem_huInv_iff f).mp hf; ⟨p, Subtype.ext hp⟩⟩

/-- The four quadratic generators `w₀ = c₁ c₂, w₁ = c₁ d₂, w₂ = d₁ c₂, w₃ = d₁ d₂` of `ℂ[G]^H`. -/
noncomputable def wVal : Fin 4 → Ggrp.Coord :=
  ![gX 2 * gX 6, gX 2 * gX 7, gX 3 * gX 6, gX 3 * gX 7]

lemma wVal_mem_hInv (i : Fin 4) : wVal i ∈ leftInvariants HSub := by
  have hc1 : leftCoact HSub (gX 2) = hX 1 ⊗ₜ[ℂ] gX 2 := by
    rw [leftCoact_gX]; simp [gComulVec, (show ∀ k, HSub.res.toAlgHom (gX k) = hResVec k from
      hSub_res), hResVec]
  have hd1 : leftCoact HSub (gX 3) = hX 1 ⊗ₜ[ℂ] gX 3 := by
    rw [leftCoact_gX]; simp [gComulVec, (show ∀ k, HSub.res.toAlgHom (gX k) = hResVec k from
      hSub_res), hResVec]
  have hc2 : leftCoact HSub (gX 6) = hX 0 ⊗ₜ[ℂ] gX 6 := by
    rw [leftCoact_gX]; simp [gComulVec, (show ∀ k, HSub.res.toAlgHom (gX k) = hResVec k from
      hSub_res), hResVec]
  have hd2 : leftCoact HSub (gX 7) = hX 0 ⊗ₜ[ℂ] gX 7 := by
    rw [leftCoact_gX]; simp [gComulVec, (show ∀ k, HSub.res.toAlgHom (gX k) = hResVec k from
      hSub_res), hResVec]
  have h10 : hX 1 * hX 0 = 1 := by rw [mul_comm, h_mul]
  change leftCoact HSub (wVal i) = 1 ⊗ₜ[ℂ] wVal i
  fin_cases i <;>
    simp only [Fin.mk_zero, Fin.reduceFinMk, wVal, Matrix.cons_val, map_mul, hc1, hd1, hc2, hd2,
      Algebra.TensorProduct.tmul_mul_tmul, h10]

noncomputable def wInv (i : Fin 4) : leftInvariants HSub := ⟨wVal i, wVal_mem_hInv i⟩

lemma wInv_quadric : wInv 0 * wInv 3 = wInv 1 * wInv 2 :=
  Subtype.ext (by change (gX 2 * gX 6) * (gX 3 * gX 7) = (gX 2 * gX 7) * (gX 3 * gX 6); ring)

lemma wInv_partition :
    gX 0 * gX 4 * (wInv 3).1 - gX 0 * gX 5 * (wInv 2).1 -
      gX 1 * gX 4 * (wInv 1).1 + gX 1 * gX 5 * (wInv 0).1 = 1 := by
  change gX 0 * gX 4 * (gX 3 * gX 7) - gX 0 * gX 5 * (gX 3 * gX 6) -
    gX 1 * gX 4 * (gX 2 * gX 7) + gX 1 * gX 5 * (gX 2 * gX 6) = 1
  linear_combination (gX 0 * gX 3 - gX 1 * gX 2) * g_det2 + g_det1

noncomputable def wGen : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] leftInvariants HSub :=
  MvPolynomial.aeval wInv

lemma balanced_monomial_in_w : ∀ (d : ℕ) (m : Fin 4 →₀ ℕ),
    m 0 + m 1 = d → m 2 + m 3 = d →
    ∃ q : MvPolynomial (Fin 4) ℂ,
      MvPolynomial.aeval
        ![MvPolynomial.X 0 * MvPolynomial.X 2, MvPolynomial.X 0 * MvPolynomial.X 3,
          MvPolynomial.X 1 * MvPolynomial.X 2, MvPolynomial.X 1 * MvPolynomial.X 3] q =
      (MvPolynomial.monomial m (1 : ℂ) : MvPolynomial (Fin 4) ℂ) := by
  intro d
  induction d with
  | zero =>
    intro m h01 h23
    have hm0 : m = 0 := by ext i; fin_cases i <;> (simp; omega)
    exact ⟨1, by rw [hm0, map_one]; rfl⟩
  | succ d ih =>
    intro m h01 h23
    let pick (i j : Fin 4) (idx : Fin 4)
        (hi : 1 ≤ m i) (hj : 1 ≤ m j) (hij : i ≠ j)
        (hidx : (![MvPolynomial.X 0 * MvPolynomial.X 2, MvPolynomial.X 0 * MvPolynomial.X 3,
          MvPolynomial.X 1 * MvPolynomial.X 2, MvPolynomial.X 1 * MvPolynomial.X 3] :
          Fin 4 → MvPolynomial (Fin 4) ℂ) idx = MvPolynomial.X i * MvPolynomial.X j)
        (h1' : ((m - Finsupp.single i 1 - Finsupp.single j 1 : Fin 4 →₀ ℕ) 0) +
               ((m - Finsupp.single i 1 - Finsupp.single j 1 : Fin 4 →₀ ℕ) 1) = d)
        (h2' : ((m - Finsupp.single i 1 - Finsupp.single j 1 : Fin 4 →₀ ℕ) 2) +
               ((m - Finsupp.single i 1 - Finsupp.single j 1 : Fin 4 →₀ ℕ) 3) = d) :
        ∃ q : MvPolynomial (Fin 4) ℂ,
          MvPolynomial.aeval
            (![MvPolynomial.X 0 * MvPolynomial.X 2, MvPolynomial.X 0 * MvPolynomial.X 3,
               MvPolynomial.X 1 * MvPolynomial.X 2, MvPolynomial.X 1 * MvPolynomial.X 3] :
              Fin 4 → MvPolynomial (Fin 4) ℂ) q = MvPolynomial.monomial m (1 : ℂ) := by
      let m' := m - Finsupp.single i 1 - Finsupp.single j 1
      obtain ⟨q', hq'⟩ := ih m' h1' h2'
      refine ⟨q' * MvPolynomial.X idx, ?_⟩
      have hX : ∀ a : Fin 4, (MvPolynomial.X a : MvPolynomial (Fin 4) ℂ) =
          MvPolynomial.monomial (Finsupp.single a 1) 1 := fun _ => rfl
      rw [map_mul, hq', MvPolynomial.aeval_X, hidx, hX i, hX j,
        MvPolynomial.monomial_mul, MvPolynomial.monomial_mul, one_mul, one_mul]
      refine congrArg (fun d => MvPolynomial.monomial d (1 : ℂ)) (Finsupp.ext fun k => ?_)
      simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hki : i = k
      · subst hki; rw [if_pos rfl, if_neg hij.symm]; omega
      · by_cases hkj : j = k
        · subst hkj; rw [if_neg hij, if_pos rfl]; omega
        · rw [if_neg hki, if_neg hkj]; omega
    by_cases hm0 : 1 ≤ m 0
    · by_cases hm2 : 1 ≤ m 2
      · exact pick 0 2 0 hm0 hm2 (by omega) rfl (by simp; omega) (by simp; omega)
      · exact pick 0 3 1 hm0 (by omega) (by omega) rfl (by simp; omega) (by simp; omega)
    · by_cases hm2 : 1 ≤ m 2
      · exact pick 1 2 2 (by omega) hm2 (by omega) rfl (by simp; omega) (by simp; omega)
      · exact pick 1 3 3 (by omega) (by omega) (by omega) rfl (by simp; omega) (by simp; omega)

lemma wGen_surjective : Function.Surjective wGen := by
  rintro ⟨f, hf⟩
  have hfeq : leftCoact HSub f = 1 ⊗ₜ[ℂ] f := hf
  -- Project H → Hu (t=1, t'=1, s₁=u₁, s₂=u₂) to get f ∈ leftInvariants HuSub
  let qu : HGrp.Coord →ₐ[ℂ] HuGrp.Coord :=
    quotLift hIdeal ![1, 1, MvPolynomial.X 0, MvPolynomial.X 1]
      (Ideal.span_le.mpr (by rintro _ rfl; change MvPolynomial.aeval _ _ = 0; simp))
  have hqu_res : qu.comp HSub.res.toAlgHom = HuSub.res.toAlgHom :=
    AlgHom.ext <| quot_algHom_ext gMk Ideal.Quotient.mk_surjective _ _ fun i => by
      have hH : ∀ k, HSub.res (gX k) = hResVec k := hSub_res
      have hHu : ∀ k, HuSub.res (gX k) = huResVec k := huSub_res
      have hqu : ∀ k, qu (hX k) = (![1, 1, MvPolynomial.X 0, MvPolynomial.X 1] : Fin
          4 → HuCoord) k :=
        MvPolynomial.aeval_X _
      change qu (HSub.res (gX i)) = HuSub.res (gX i)
      rw [hH i, hHu i]; fin_cases i <;> simp [hResVec, huResVec, hqu]
  have hf_hu : f ∈ leftInvariants HuSub := by
    change leftCoact HuSub f = 1 ⊗ₜ[ℂ] f
    have h1 : leftCoact HuSub f =
        Algebra.TensorProduct.map qu (AlgHom.id ℂ Ggrp.Coord) (leftCoact HSub f) := by
      have hcomp : (Algebra.TensorProduct.map qu (AlgHom.id ℂ GCoord)).comp
          (Algebra.TensorProduct.map HSub.res.toAlgHom (AlgHom.id ℂ GCoord)) =
          Algebra.TensorProduct.map HuSub.res.toAlgHom (AlgHom.id ℂ GCoord) := by
        rw [← Algebra.TensorProduct.map_comp, hqu_res, AlgHom.id_comp]
      exact (AlgHom.congr_fun hcomp (Coalgebra.comul (R := ℂ) (A := GCoord) f)).symm
    rw [h1, hfeq, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
  obtain ⟨p, rfl⟩ := (mem_huInv_iff f).mp hf_hu
  -- Evaluate H at (t=2, t'=1/2, s₁=0, s₂=0): p(c₁/2, d₁/2, 2 c₂, 2 d₂) = p(c₁, d₁, c₂, d₂)
  let ev2 : HGrp.Coord →ₐ[ℂ] ℂ :=
    quotLift hIdeal ![2, 2⁻¹, 0, 0] (lift_rel_le _ _ (by
      rintro _ rfl; exact aeval_unit_rel (![2, 2⁻¹, 0, 0] : Fin 4 → ℂ) 0 1 (by norm_num)))
  let scale : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] MvPolynomial (Fin 4) ℂ :=
    MvPolynomial.aeval
      ![(2⁻¹ : ℂ) • MvPolynomial.X 0, (2⁻¹ : ℂ) • MvPolynomial.X 1,
        (2 : ℂ) • MvPolynomial.X 2, (2 : ℂ) • MvPolynomial.X 3]
  let evalH : HGrp.Coord ⊗[ℂ] Ggrp.Coord →ₐ[ℂ] Ggrp.Coord :=
    Algebra.TensorProduct.lift ((Algebra.ofId ℂ Ggrp.Coord).comp ev2) (AlgHom.id ℂ Ggrp.Coord)
      (fun _ _ => Commute.all _ _)
  have hsc_comp : (evalH.comp (leftCoact HSub)).comp cd4ToG = cd4ToG.comp scale :=
    MvPolynomial.algHom_ext fun i => by
      have hev : ∀ k, ev2 (hX k) = (![2, 2⁻¹, 0, 0] : Fin 4 → ℂ) k := MvPolynomial.aeval_X _
      have hH : ∀ k, HSub.res.toAlgHom (gX k) = hResVec k := hSub_res
      simp only [AlgHom.comp_apply, cd4ToG, scale, MvPolynomial.aeval_X]
      fin_cases i <;>
        (simp only [Fin.mk_zero, Fin.reduceFinMk, Matrix.cons_val, map_smul]
         try rw [MvPolynomial.aeval_X]
         rw [leftCoact_gX]
         simp only [gComulVec, Matrix.cons_val, evalH, map_add, Algebra.TensorProduct.map_tmul,
           Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply, AlgHom.id_apply,
           hH, hResVec, map_zero, hev, Algebra.ofId_apply, zero_mul, zero_add]
         exact (Algebra.smul_def _ _).symm)
  have hp_scale : scale p = p := cd4ToG_injective <| by
    have := AlgHom.congr_fun hsc_comp p
    simp only [AlgHom.comp_apply, hfeq, evalH, Algebra.TensorProduct.lift_tmul,
      map_one, one_mul, AlgHom.id_apply] at this
    exact this.symm
  have hbal : ∀ m ∈ p.support, m 0 + m 1 = m 2 + m 3 := fun m hm => by
    have hcm : MvPolynomial.coeff m (scale p) =
        ((2⁻¹ : ℂ) ^ (m 0 + m 1) * (2 : ℂ) ^ (m 2 + m 3)) * MvPolynomial.coeff m p := by
      conv_lhs => rw [p.as_sum]
      simp only [map_sum, MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single m]
      · rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_four]
        simp only [scale, map_mul, map_pow, MvPolynomial.aeval_X, Matrix.cons_val,
          Algebra.smul_def, mul_pow]
        have hmon : (MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 *
            MvPolynomial.X 2 ^ m 2 * MvPolynomial.X 3 ^ m 3 : MvPolynomial (Fin 4) ℂ) =
            MvPolynomial.monomial m (1 : ℂ) := by
          rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul,
            Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_four]
        have hrearrange :
            algebraMap ℂ (MvPolynomial (Fin 4) ℂ) (MvPolynomial.coeff m p) * 1 *
              ((algebraMap ℂ _ 2⁻¹ ^ m 0 * MvPolynomial.X 0 ^ m 0) *
               (algebraMap ℂ _ 2⁻¹ ^ m 1 * MvPolynomial.X 1 ^ m 1) *
               (algebraMap ℂ _ 2 ^ m 2 * MvPolynomial.X 2 ^ m 2) *
               (algebraMap ℂ _ 2 ^ m 3 * MvPolynomial.X 3 ^ m 3)) =
            MvPolynomial.C (((2⁻¹ : ℂ) ^ (m 0 + m 1) * (2 : ℂ) ^ (m 2 + m 3)) *
              MvPolynomial.coeff m p) * MvPolynomial.monomial m (1 : ℂ) := by
          rw [← hmon, MvPolynomial.C_eq_algebraMap, map_mul, map_mul, map_pow, map_pow,
            pow_add, pow_add]; ring
        rw [hrearrange, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, if_pos rfl, mul_one]
      · intro m' _ hne
        rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C,
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_four]
        simp only [scale, map_mul, map_pow, MvPolynomial.aeval_X, Matrix.cons_val,
          Algebra.smul_def, mul_pow]
        have hmon : (MvPolynomial.X 0 ^ m' 0 * MvPolynomial.X 1 ^ m' 1 *
            MvPolynomial.X 2 ^ m' 2 * MvPolynomial.X 3 ^ m' 3 : MvPolynomial (Fin 4) ℂ) =
            MvPolynomial.monomial m' (1 : ℂ) := by
          rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul,
            Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_four]
        have hr :
            algebraMap ℂ (MvPolynomial (Fin 4) ℂ) (MvPolynomial.coeff m' p) *
              (((algebraMap ℂ _ 2⁻¹) ^ m' 0 * MvPolynomial.X 0 ^ m' 0) *
               ((algebraMap ℂ _ 2⁻¹) ^ m' 1 * MvPolynomial.X 1 ^ m' 1) *
               ((algebraMap ℂ _ 2) ^ m' 2 * MvPolynomial.X 2 ^ m' 2) *
               ((algebraMap ℂ _ 2) ^ m' 3 * MvPolynomial.X 3 ^ m' 3)) =
            MvPolynomial.C (((2⁻¹ : ℂ) ^ (m' 0 + m' 1) * (2 : ℂ) ^ (m' 2 + m' 3)) *
              MvPolynomial.coeff m' p) * MvPolynomial.monomial m' (1 : ℂ) := by
          rw [← hmon, MvPolynomial.C_eq_algebraMap, map_mul, map_mul, map_pow, map_pow,
            pow_add, pow_add]; ring
        rw [hr, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, if_neg hne, mul_zero]
      · intro h; exact False.elim (h hm)
    rw [hp_scale] at hcm
    have hpow : (2⁻¹ : ℂ) ^ (m 0 + m 1) * (2 : ℂ) ^ (m 2 + m 3) = 1 :=
      mul_right_cancel₀ (MvPolynomial.mem_support_iff.mp hm) (hcm.symm.trans (one_mul _).symm)
    have hpow2 : (2 : ℂ) ^ (m 2 + m 3) = (2 : ℂ) ^ (m 0 + m 1) := by
      have h2ne : (2 : ℂ) ^ (m 0 + m 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      calc (2 : ℂ) ^ (m 2 + m 3)
          = (2 : ℂ) ^ (m 0 + m 1) * ((2⁻¹ : ℂ) ^ (m 0 + m 1) * (2 : ℂ) ^ (m 2 + m 3)) := by
            rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, one_mul]
        _ = (2 : ℂ) ^ (m 0 + m 1) := by rw [hpow, mul_one]
    have hpowR : (2 : ℝ) ^ (m 2 + m 3) = (2 : ℝ) ^ (m 0 + m 1) := by
      exact_mod_cast hpow2
    exact (pow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hpowR).symm
  have hqm : ∀ m : Fin 4 →₀ ℕ, ∃ q : MvPolynomial (Fin 4) ℂ,
      m ∈ p.support →
        MvPolynomial.aeval
          ![MvPolynomial.X 0 * MvPolynomial.X 2, MvPolynomial.X 0 * MvPolynomial.X 3,
            MvPolynomial.X 1 * MvPolynomial.X 2, MvPolynomial.X 1 * MvPolynomial.X 3] q =
        MvPolynomial.monomial m (1 : ℂ) := fun m => by
    by_cases hm : m ∈ p.support
    · obtain ⟨q, hq⟩ := balanced_monomial_in_w (m 0 + m 1) m rfl (hbal m hm).symm
      exact ⟨q, fun _ => hq⟩
    · exact ⟨0, fun h => False.elim (hm h)⟩
  choose qf hqf using hqm
  refine ⟨∑ m ∈ p.support, MvPolynomial.C (MvPolynomial.coeff m p) * qf m, Subtype.ext ?_⟩
  change (wGen _).1 = cd4ToG p
  have hwcomp : (leftInvariants HSub).val.comp wGen =
      cd4ToG.comp (MvPolynomial.aeval
        ![MvPolynomial.X 0 * MvPolynomial.X 2, MvPolynomial.X 0 * MvPolynomial.X 3,
          MvPolynomial.X 1 * MvPolynomial.X 2, MvPolynomial.X 1 * MvPolynomial.X 3]) :=
    MvPolynomial.algHom_ext fun i => by fin_cases i <;> simp [wGen, wInv, wVal, cd4ToG]
  have h1 := AlgHom.congr_fun hwcomp
    (∑ m ∈ p.support, MvPolynomial.C (MvPolynomial.coeff m p) * qf m)
  change (wGen _).1 = _ at h1
  rw [h1]
  conv_rhs => rw [p.as_sum]
  simp only [map_sum, map_mul, AlgHom.comp_apply, MvPolynomial.aeval_C]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [hqf m hm, ← map_mul, ← MvPolynomial.C_eq_algebraMap, MvPolynomial.C_mul_monomial, mul_one]

/-! ### Section 5: `H \ G` is open in its affine closure `Spec(ℂ[G]^H)` -/

abbrev HInv : Type := leftInvariants HSub

private abbrev LocR3 : Type := Localization.Away (wInv 3 : HInv)
private abbrev LocA3 : Type := Localization.Away (wVal 3 : Ggrp.Coord)
private abbrev LocL3 : Type := Localization.Away (Polynomial.X : Polynomial LocR3)
private abbrev LocB3 : Type := MvPolynomial (Fin 2) LocL3

private noncomputable def locF3 : LocR3 →+* LocA3 :=
  IsLocalization.map LocA3 (leftInvariants HSub).val.toRingHom
    (Submonoid.powers_le.mpr (show (wInv 3 : HInv) ∈
      Submonoid.comap (leftInvariants HSub).val.toRingHom (Submonoid.powers (wVal 3))
      from Submonoid.mem_powers (wVal 3)))

private noncomputable def locRB3 : LocR3 →+* LocB3 :=
  MvPolynomial.C.comp ((algebraMap (Polynomial LocR3) LocL3).comp Polynomial.C)

private noncomputable def locGVec3 : Fin 8 → LocB3 :=
  let tB : LocB3 := MvPolynomial.C (algebraMap (Polynomial LocR3) LocL3 Polynomial.X)
  let tiB : LocB3 :=
    MvPolynomial.C (IsLocalization.Away.invSelf (S := LocL3) (Polynomial.X : Polynomial LocR3))
  let w1R : LocR3 := algebraMap HInv LocR3 (wInv 1)
  let w2R : LocR3 := algebraMap HInv LocR3 (wInv 2)
  let w3R : LocR3 := algebraMap HInv LocR3 (wInv 3)
  let w3iR : LocR3 := IsLocalization.Away.invSelf (S := LocR3) (wInv 3)
  ![tB + MvPolynomial.X 0 * locRB3 (w1R * w3iR), MvPolynomial.X 0,
    tiB * locRB3 (w1R * w3iR), tiB,
    tiB * locRB3 w3iR + MvPolynomial.X 1 * locRB3 w2R, MvPolynomial.X 1 * locRB3 w3R,
    tB * locRB3 w2R, tB * locRB3 w3R]

private lemma loc3_tt :
    (MvPolynomial.C (algebraMap (Polynomial LocR3) LocL3 Polynomial.X) : LocB3) *
      MvPolynomial.C (IsLocalization.Away.invSelf (S := LocL3) (Polynomial.X : Polynomial LocR3)) =
      1 := by
  rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one]

private noncomputable def locGToB3 : Ggrp.Coord →+* LocB3 :=
  Ideal.Quotient.lift gIdeal
    (MvPolynomial.eval₂Hom (locRB3.comp ((algebraMap HInv LocR3).comp (algebraMap ℂ HInv)))
      locGVec3) fun r hr =>
    Submodule.span_induction (fun _ h => by
      have hw3R : algebraMap HInv LocR3 (wInv 3) *
          IsLocalization.Away.invSelf (S := LocR3) (wInv 3) = 1 :=
        IsLocalization.Away.mul_invSelf (S := LocR3) (wInv 3)
      rcases Set.mem_insert_iff.mp h with rfl | h2
      · simp only [map_sub, map_mul, map_one, MvPolynomial.eval₂Hom_X', locGVec3, Matrix.cons_val]
        linear_combination loc3_tt
      · rw [Set.mem_singleton_iff.mp h2]
        simp only [map_sub, map_mul, map_one, MvPolynomial.eval₂Hom_X', locGVec3, Matrix.cons_val]
        have hw3B : locRB3 (algebraMap HInv LocR3 (wInv 3)) *
            locRB3 (IsLocalization.Away.invSelf (S := LocR3) (wInv 3)) = 1 := by
          rw [← map_mul, hw3R, map_one]
        linear_combination
          (MvPolynomial.C (algebraMap (Polynomial LocR3) LocL3 Polynomial.X) : LocB3) *
          MvPolynomial.C
            (IsLocalization.Away.invSelf (S := LocL3) (Polynomial.X : Polynomial LocR3)) *
          hw3B + loc3_tt)
      (map_zero _)
      (fun _ _ _ _ h1 h2 => by rw [map_add, h1, h2, add_zero])
      (fun _ _ _ h1 => by rw [smul_eq_mul, map_mul, h1, mul_zero]) hr

private lemma locGToB3_w3 : IsUnit (locGToB3 (wVal 3)) := by
  have hw3R : algebraMap HInv LocR3 (wInv 3) *
      IsLocalization.Away.invSelf (S := LocR3) (wInv 3) = 1 :=
    IsLocalization.Away.mul_invSelf (S := LocR3) (wInv 3)
  have heq : locGToB3 (wVal 3) = locRB3 (algebraMap HInv LocR3 (wInv 3)) := by
    change locGToB3 (gX 3 * gX 7) = _
    rw [map_mul, show locGToB3 (gX 3) = locGVec3 3 from MvPolynomial.eval₂Hom_X' _ locGVec3 3,
      show locGToB3 (gX 7) = locGVec3 7 from MvPolynomial.eval₂Hom_X' _ locGVec3 7]
    dsimp only [locGVec3, Matrix.cons_val]
    linear_combination locRB3 (algebraMap HInv LocR3 (wInv 3)) * loc3_tt
  rw [heq]
  exact ⟨⟨locRB3 (algebraMap HInv LocR3 (wInv 3)),
    locRB3 (IsLocalization.Away.invSelf (S := LocR3) (wInv 3)),
    by rw [← map_mul, hw3R, map_one], by rw [← map_mul, mul_comm, hw3R, map_one]⟩, rfl⟩

private noncomputable def locAToB3 : LocA3 →+* LocB3 :=
  IsLocalization.Away.lift (S := LocA3) (wVal 3) locGToB3_w3

private lemma locAToB3_eq (z : Ggrp.Coord) :
    locAToB3 (algebraMap Ggrp.Coord LocA3 z) = locGToB3 z :=
  IsLocalization.Away.lift_eq (wVal 3) locGToB3_w3 z

private lemma locAToB3_alg : locAToB3.comp locF3 = locRB3 := by
  have httB := loc3_tt
  let w0R : LocR3 := algebraMap HInv LocR3 (wInv 0)
  let w1R : LocR3 := algebraMap HInv LocR3 (wInv 1)
  let w2R : LocR3 := algebraMap HInv LocR3 (wInv 2)
  let w3R : LocR3 := algebraMap HInv LocR3 (wInv 3)
  let w3iR : LocR3 := IsLocalization.Away.invSelf (S := LocR3) (wInv 3)
  have hw3R : w3R * w3iR = 1 := IsLocalization.Away.mul_invSelf (S := LocR3) (wInv 3)
  have hquadR : w0R * w3R = w1R * w2R := by
    simp only [w0R, w1R, w2R, w3R, ← map_mul, wInv_quadric]
  have hgX : ∀ j : Fin 8, locGToB3 (gX j) = locGVec3 j := MvPolynomial.eval₂Hom_X' _ locGVec3
  have hw_match : ∀ k : Fin 4,
      (locAToB3.comp locF3) (algebraMap HInv LocR3 (wInv k)) =
        locRB3 (algebraMap HInv LocR3 (wInv k)) := by
    intro k
    change locAToB3 (locF3 (algebraMap HInv LocR3 (wInv k))) = _
    rw [show locF3 (algebraMap HInv LocR3 (wInv k)) = algebraMap Ggrp.Coord LocA3 (wVal k) from
      IsLocalization.map_eq _ (wInv k), locAToB3_eq]
    fin_cases k
    · change locGToB3 (gX 2 * gX 6) = locRB3 w0R
      rw [map_mul, hgX 2, hgX 6]; dsimp only [locGVec3, Matrix.cons_val]
      have hb0 : locRB3 (w1R * w3iR) * locRB3 w2R = locRB3 w0R := by
        rw [← map_mul]; exact congrArg locRB3 (by linear_combination -w3iR * hquadR + w0R * hw3R)
      linear_combination
        (MvPolynomial.C (algebraMap (Polynomial LocR3) LocL3 Polynomial.X) : LocB3) *
        MvPolynomial.C
          (IsLocalization.Away.invSelf (S := LocL3) (Polynomial.X : Polynomial LocR3)) * hb0 +
        locRB3 w0R * httB
    · change locGToB3 (gX 2 * gX 7) = locRB3 w1R
      rw [map_mul, hgX 2, hgX 7]; dsimp only [locGVec3, Matrix.cons_val]
      have hb1 : locRB3 (w1R * w3iR) * locRB3 w3R = locRB3 w1R := by
        rw [← map_mul]; exact congrArg locRB3 (by linear_combination w1R * hw3R)
      linear_combination
        (MvPolynomial.C (algebraMap (Polynomial LocR3) LocL3 Polynomial.X) : LocB3) *
        MvPolynomial.C
          (IsLocalization.Away.invSelf (S := LocL3) (Polynomial.X : Polynomial LocR3)) * hb1 +
        locRB3 w1R * httB
    · change locGToB3 (gX 3 * gX 6) = locRB3 w2R
      rw [map_mul, hgX 3, hgX 6]; dsimp only [locGVec3, Matrix.cons_val]
      linear_combination locRB3 w2R * httB
    · change locGToB3 (gX 3 * gX 7) = locRB3 w3R
      rw [map_mul, hgX 3, hgX 7]; dsimp only [locGVec3, Matrix.cons_val]
      linear_combination locRB3 w3R * httB
  refine IsLocalization.ringHom_ext (Submonoid.powers (wInv 3)) (RingHom.ext fun x => ?_)
  obtain ⟨p, hp⟩ := wGen_surjective x
  let lhs : HInv →+* LocB3 := (locAToB3.comp locF3).comp (algebraMap HInv LocR3)
  let rhs : HInv →+* LocB3 := locRB3.comp (algebraMap HInv LocR3)
  have hgen : ∀ q : MvPolynomial (Fin 4) ℂ, lhs (wGen q) = rhs (wGen q) := fun q => by
    induction q using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.C_eq_algebraMap, wGen.commutes]
      change locAToB3 (locF3 (algebraMap HInv LocR3 (algebraMap ℂ HInv c))) =
        locRB3 (algebraMap HInv LocR3 (algebraMap ℂ HInv c))
      rw [show locF3 (algebraMap HInv LocR3 (algebraMap ℂ HInv c)) =
        algebraMap Ggrp.Coord LocA3 (algebraMap ℂ Ggrp.Coord c) from
        IsLocalization.map_eq _ (algebraMap ℂ HInv c), locAToB3_eq]
      exact MvPolynomial.eval₂Hom_C _ locGVec3 c
    | add p₁ p₂ h₁ h₂ => rw [map_add, lhs.map_add, rhs.map_add, h₁, h₂]
    | mul_X p₁ k h₁ =>
      rw [map_mul, show wGen (MvPolynomial.X k) = wInv k from MvPolynomial.aeval_X wInv k,
        lhs.map_mul, rhs.map_mul, h₁]
      exact congrArg (rhs (wGen p₁) * ·) (hw_match k)
  rw [← hp]; exact hgen p

private lemma locBToA3_exists :
    ∃ bToA : LocB3 →+* LocA3,
      (∀ r : LocR3, bToA (locRB3 r) = locF3 r) ∧
      bToA.comp locAToB3 = RingHom.id LocA3 ∧
      locAToB3.comp bToA = RingHom.id LocB3 := by
  let gA := algebraMap Ggrp.Coord LocA3
  let w3iA : LocA3 := IsLocalization.Away.invSelf (S := LocA3) (wVal 3)
  have hw3A : gA (gX 3) * gA (gX 7) * w3iA = 1 := by
    rw [← map_mul]; exact IsLocalization.Away.mul_invSelf (S := LocA3) (wVal 3)
  let p1ToA : Polynomial LocR3 →+* LocA3 := Polynomial.eval₂RingHom locF3 (gA (gX 7) * w3iA)
  have hXunit : IsUnit (p1ToA Polynomial.X) :=
    ⟨⟨gA (gX 7) * w3iA, gA (gX 3), by linear_combination hw3A, by linear_combination hw3A⟩,
     (Polynomial.eval₂_X locF3 (gA (gX 7) * w3iA)).symm⟩
  let l1ToA : LocL3 →+* LocA3 := IsLocalization.Away.lift (S := LocL3) Polynomial.X hXunit
  let bToA : LocB3 →+* LocA3 := MvPolynomial.eval₂Hom l1ToA ![gA (gX 1), gA (gX 5) * w3iA]
  have hl1_X : l1ToA (algebraMap (Polynomial LocR3) LocL3 Polynomial.X) = gA (gX 7) * w3iA := by
    rw [IsLocalization.Away.lift_eq]; simp [p1ToA]
  have hl1_Xi :
      l1ToA (IsLocalization.Away.invSelf (S := LocL3) (Polynomial.X : Polynomial LocR3)) =
        gA (gX 3) := by
    have hmul : l1ToA (algebraMap (Polynomial LocR3) LocL3 Polynomial.X) *
        l1ToA (IsLocalization.Away.invSelf (S := LocL3) (Polynomial.X : Polynomial LocR3)) = 1 := by
      rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one]
    rw [hl1_X] at hmul
    linear_combination gA (gX 3) * hmul -
      l1ToA (IsLocalization.Away.invSelf (S := LocL3) (Polynomial.X : Polynomial LocR3)) * hw3A
  have hbToA_r : ∀ r : LocR3, bToA (locRB3 r) = locF3 r := fun r =>
    (MvPolynomial.eval₂_C l1ToA ![gA (gX 1), gA (gX 5) * w3iA]
      (algebraMap (Polynomial LocR3) LocL3 (Polynomial.C r))).trans
      ((IsLocalization.Away.lift_eq (S := LocL3) Polynomial.X hXunit (Polynomial.C r)).trans
        (Polynomial.eval₂_C locF3 (gA (gX 7) * w3iA)))
  have hf_w : ∀ k : Fin 4, locF3 (algebraMap HInv LocR3 (wInv k)) = gA (wVal k) :=
    fun k => IsLocalization.map_eq _ (wInv k)
  have hw3R : algebraMap HInv LocR3 (wInv 3) *
      IsLocalization.Away.invSelf (S := LocR3) (wInv 3) = 1 :=
    IsLocalization.Away.mul_invSelf (S := LocR3) (wInv 3)
  have hf_w3i : locF3 (IsLocalization.Away.invSelf (S := LocR3) (wInv 3)) = w3iA := by
    have h1 : locF3 (algebraMap HInv LocR3 (wInv 3)) *
        locF3 (IsLocalization.Away.invSelf (S := LocR3) (wInv 3)) = 1 := by
      rw [← map_mul, hw3R, map_one]
    rw [hf_w 3, show gA (wVal 3) = gA (gX 3) * gA (gX 7) from map_mul gA _ _] at h1
    linear_combination w3iA * h1 -
      locF3 (IsLocalization.Away.invSelf (S := LocR3) (wInv 3)) * hw3A
  refine ⟨bToA, hbToA_r, ?_, ?_⟩
  · apply IsLocalization.ringHom_ext (Submonoid.powers (wVal 3))
    have hgen : ((bToA.comp locAToB3).comp gA).comp gMk.toRingHom = gA.comp gMk.toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        change bToA (locAToB3 (gA (algebraMap ℂ GCoord c))) = gA (algebraMap ℂ GCoord c)
        rw [locAToB3_eq, show locGToB3 (algebraMap ℂ GCoord c) =
          locRB3 (algebraMap HInv LocR3 (algebraMap ℂ HInv c)) from
          MvPolynomial.eval₂Hom_C _ locGVec3 c, hbToA_r]
        exact IsLocalization.map_eq _ (algebraMap ℂ HInv c)
      · intro i
        change bToA (locAToB3 (gA (gX i))) = gA (gX i)
        rw [locAToB3_eq, show locGToB3 (gX i) = locGVec3 i from
          MvPolynomial.eval₂Hom_X' _ locGVec3 i]
        have hd1A : gA (gX 0) * gA (gX 3) - gA (gX 1) * gA (gX 2) = 1 := by
          rw [← map_mul, ← map_mul, ← map_sub, g_det1, map_one]
        have hd2A : gA (gX 4) * gA (gX 7) - gA (gX 5) * gA (gX 6) = 1 := by
          rw [← map_mul, ← map_mul, ← map_sub, g_det2, map_one]
        fin_cases i
        · dsimp only [Fin.mk_zero, locGVec3, Matrix.cons_val]
          simp only [bToA, MvPolynomial.coe_eval₂Hom, map_add, map_mul, MvPolynomial.eval₂_C,
            MvPolynomial.eval₂_X, Matrix.cons_val_zero, hl1_X]
          rw [show MvPolynomial.eval₂ l1ToA ![gA (gX 1), gA (gX 5) * w3iA]
              (locRB3 (algebraMap HInv LocR3 (wInv 1))) = gA (gX 2) * gA (gX 7) from
              (hbToA_r _).trans ((hf_w 1).trans (map_mul gA _ _)),
            show MvPolynomial.eval₂ l1ToA ![gA (gX 1), gA (gX 5) * w3iA]
              (locRB3 (IsLocalization.Away.invSelf (S := LocR3) (wInv 3))) = w3iA from
              (hbToA_r _).trans hf_w3i]
          linear_combination -gA (gX 7) * w3iA * hd1A + gA (gX 0) * hw3A
        · simp [locGVec3, bToA]
        · dsimp only [Fin.reduceFinMk, locGVec3, Matrix.cons_val]
          simp only [bToA, MvPolynomial.coe_eval₂Hom, map_mul, MvPolynomial.eval₂_C, hl1_Xi]
          rw [show MvPolynomial.eval₂ l1ToA ![gA (gX 1), gA (gX 5) * w3iA]
              (locRB3 (algebraMap HInv LocR3 (wInv 1))) = gA (gX 2) * gA (gX 7) from
              (hbToA_r _).trans ((hf_w 1).trans (map_mul gA _ _)),
            show MvPolynomial.eval₂ l1ToA ![gA (gX 1), gA (gX 5) * w3iA]
              (locRB3 (IsLocalization.Away.invSelf (S := LocR3) (wInv 3))) = w3iA from
              (hbToA_r _).trans hf_w3i]
          linear_combination gA (gX 2) * hw3A
        · simp [locGVec3, bToA, hl1_Xi]
        · dsimp only [Fin.reduceFinMk, locGVec3, Matrix.cons_val]
          simp only [bToA, MvPolynomial.coe_eval₂Hom, map_add, map_mul, MvPolynomial.eval₂_C,
            MvPolynomial.eval₂_X, Matrix.cons_val_one, Matrix.cons_val_zero, hl1_Xi]
          rw [show MvPolynomial.eval₂ l1ToA ![gA (gX 1), gA (gX 5) * w3iA]
              (locRB3 (IsLocalization.Away.invSelf (S := LocR3) (wInv 3))) = w3iA from
              (hbToA_r _).trans hf_w3i,
            show MvPolynomial.eval₂ l1ToA ![gA (gX 1), gA (gX 5) * w3iA]
              (locRB3 (algebraMap HInv LocR3 (wInv 2))) = gA (gX 3) * gA (gX 6) from
              (hbToA_r _).trans ((hf_w 2).trans (map_mul gA _ _))]
          linear_combination -gA (gX 3) * w3iA * hd2A + gA (gX 4) * hw3A
        · dsimp only [Fin.reduceFinMk, locGVec3, Matrix.cons_val]
          simp only [bToA, MvPolynomial.coe_eval₂Hom, map_mul, MvPolynomial.eval₂_X,
            Matrix.cons_val_one, Matrix.cons_val_zero]
          rw [show MvPolynomial.eval₂ l1ToA ![gA (gX 1), gA (gX 5) * w3iA]
              (locRB3 (algebraMap HInv LocR3 (wInv 3))) = gA (gX 3) * gA (gX 7) from
              (hbToA_r _).trans ((hf_w 3).trans (map_mul gA _ _))]
          linear_combination gA (gX 5) * hw3A
        · dsimp only [Fin.reduceFinMk, locGVec3, Matrix.cons_val]
          simp only [bToA, MvPolynomial.coe_eval₂Hom, map_mul, MvPolynomial.eval₂_C, hl1_X]
          rw [show MvPolynomial.eval₂ l1ToA ![gA (gX 1), gA (gX 5) * w3iA]
              (locRB3 (algebraMap HInv LocR3 (wInv 2))) = gA (gX 3) * gA (gX 6) from
              (hbToA_r _).trans ((hf_w 2).trans (map_mul gA _ _))]
          linear_combination gA (gX 6) * hw3A
        · dsimp only [Fin.reduceFinMk, locGVec3, Matrix.cons_val]
          simp only [bToA, MvPolynomial.coe_eval₂Hom, map_mul, MvPolynomial.eval₂_C, hl1_X]
          rw [show MvPolynomial.eval₂ l1ToA ![gA (gX 1), gA (gX 5) * w3iA]
              (locRB3 (algebraMap HInv LocR3 (wInv 3))) = gA (gX 3) * gA (gX 7) from
              (hbToA_r _).trans ((hf_w 3).trans (map_mul gA _ _))]
          linear_combination gA (gX 7) * hw3A
    refine RingHom.ext fun z => ?_
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact RingHom.congr_fun hgen p
  · have haw3v : locAToB3 (gA (wVal 3)) = locRB3 (algebraMap HInv LocR3 (wInv 3)) := by
      rw [locAToB3_eq (wVal 3)]
      change locGToB3 (gX 3 * gX 7) = _
      rw [map_mul, show locGToB3 (gX 3) = locGVec3 3 from MvPolynomial.eval₂Hom_X' _ locGVec3 3,
        show locGToB3 (gX 7) = locGVec3 7 from MvPolynomial.eval₂Hom_X' _ locGVec3 7]
      dsimp only [locGVec3, Matrix.cons_val]
      linear_combination locRB3 (algebraMap HInv LocR3 (wInv 3)) * loc3_tt
    have hmul3 : locRB3 (algebraMap HInv LocR3 (wInv 3)) * locAToB3 w3iA = 1 := by
      rw [← haw3v, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
    apply MvPolynomial.ringHom_ext'
    · apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial LocR3))
      apply Polynomial.ringHom_ext
      · intro r
        change locAToB3 (bToA (locRB3 r)) = locRB3 r
        rw [hbToA_r, ← RingHom.comp_apply, locAToB3_alg]
      · change locAToB3 (bToA (MvPolynomial.C (algebraMap (Polynomial LocR3) LocL3 Polynomial.X))) =
          MvPolynomial.C (algebraMap (Polynomial LocR3) LocL3 Polynomial.X)
        rw [show bToA (MvPolynomial.C (algebraMap (Polynomial LocR3) LocL3 Polynomial.X)) =
            gA (gX 7) * w3iA from (MvPolynomial.eval₂_C _ _ _).trans hl1_X,
          map_mul, locAToB3_eq (gX 7),
          show locGToB3 (gX 7) = locGVec3 7 from MvPolynomial.eval₂Hom_X' _ locGVec3 7]
        dsimp only [locGVec3, Matrix.cons_val]
        rw [mul_assoc, hmul3, mul_one]
    · intro j; fin_cases j
      · change locAToB3 (bToA (MvPolynomial.X 0)) = MvPolynomial.X 0
        rw [show bToA (MvPolynomial.X 0) = gA (gX 1) from MvPolynomial.eval₂_X _ _ 0]
        exact (locAToB3_eq (gX 1)).trans (MvPolynomial.eval₂Hom_X' _ locGVec3 1)
      · change locAToB3 (bToA (MvPolynomial.X 1)) = MvPolynomial.X 1
        rw [show bToA (MvPolynomial.X 1) = gA (gX 5) * w3iA from MvPolynomial.eval₂_X _ _ 1,
          map_mul, locAToB3_eq (gX 5),
          show locGToB3 (gX 5) = locGVec3 5 from MvPolynomial.eval₂Hom_X' _ locGVec3 5]
        dsimp only [locGVec3, Matrix.cons_val]
        rw [mul_assoc, hmul3, mul_one]

/-- Over `D(w_3)`, the localized map `Away (wInv 3) → Away (wVal 3)` is isomorphic to
`R → MvPolynomial (Fin 2) (Away (X : R[X]))`, hence is flat and admits an `R`-algebra section. -/
private lemma flat_of_loc_poly (R : Type) [CommRing R] :
    ((MvPolynomial.C : Localization.Away (Polynomial.X : Polynomial R) →+*
        MvPolynomial (Fin 2) (Localization.Away (Polynomial.X : Polynomial R))).comp
      ((algebraMap (Polynomial R) (Localization.Away (Polynomial.X : Polynomial R))).comp
        Polynomial.C)).Flat := by
  let P1 := Polynomial R
  let L1 := Localization.Away (Polynomial.X : P1)
  have h1 : (Polynomial.C : R →+* P1).Flat :=
    (RingHom.flat_algebraMap_iff (R := R) (S := P1)).mpr inferInstance
  have h2 : (algebraMap P1 L1).Flat :=
    RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat L1 (Submonoid.powers (Polynomial.X : P1)))
  have h3 : (MvPolynomial.C : L1 →+* MvPolynomial (Fin 2) L1).Flat :=
    (RingHom.flat_algebraMap_iff (R := L1) (S := MvPolynomial (Fin 2) L1)).mpr inferInstance
  exact (h1.comp h2).comp h3

private lemma flat_of_ringEquiv {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    (f : R →+* A) (g : R →+* B) (hg : g.Flat)
    (e : A →+* B) (ei : B →+* A) (he : e.comp f = g)
    (h1 : ei.comp e = RingHom.id A) (h2 : e.comp ei = RingHom.id B) : f.Flat := by
  have heq : f = ei.comp g := by
    rw [← he, ← RingHom.comp_assoc, h1, RingHom.id_comp]
  rw [heq]
  have hei : ei.Flat := RingHom.Flat.of_bijective
    ⟨fun x y h => (RingHom.congr_fun h2 x).symm.trans
      ((congrArg e h).trans (RingHom.congr_fun h2 y)),
     fun a => ⟨e a, RingHom.congr_fun h1 a⟩⟩
  exact hg.comp hei

lemma h_local_triv_base :
    locF3.Flat ∧ ∃ s : LocA3 →+* LocR3, s.comp locF3 = RingHom.id LocR3 := by
  obtain ⟨bToA, _, hba, hab⟩ := locBToA3_exists
  have hflatA : locF3.Flat :=
    flat_of_ringEquiv locF3 locRB3 (flat_of_loc_poly LocR3) locAToB3 bToA locAToB3_alg hba hab
  let p1ToR : Polynomial LocR3 →+* LocR3 := Polynomial.eval₂RingHom (RingHom.id LocR3) 1
  have h1u : IsUnit (p1ToR Polynomial.X) := by
    change IsUnit (Polynomial.eval₂ (RingHom.id LocR3) 1 Polynomial.X)
    rw [Polynomial.eval₂_X]; exact isUnit_one
  let l1ToR : LocL3 →+* LocR3 := IsLocalization.Away.lift (S := LocL3) Polynomial.X h1u
  let bToR : LocB3 →+* LocR3 := MvPolynomial.eval₂Hom l1ToR 0
  have hbToR_alg : bToR.comp locRB3 = RingHom.id LocR3 :=
    RingHom.ext fun r =>
      (MvPolynomial.eval₂_C l1ToR 0 (algebraMap (Polynomial LocR3) LocL3 (Polynomial.C r))).trans
        ((IsLocalization.Away.lift_eq (S := LocL3) Polynomial.X h1u (Polynomial.C r)).trans
          (Polynomial.eval₂_C (RingHom.id LocR3) 1))
  refine ⟨hflatA, bToR.comp locAToB3, ?_⟩
  rw [RingHom.comp_assoc, locAToB3_alg, hbToR_alg]

private noncomputable def h_mkAuto (v w : Fin 8 → GCoord)
    (hv : gIdeal ≤ RingHom.ker (MvPolynomial.aeval v).toRingHom)
    (hw : gIdeal ≤ RingHom.ker (MvPolynomial.aeval w).toRingHom)
    (hvw : ∀ k : Fin 8, quotLift gIdeal w hw (v k) = gX k)
    (hwv : ∀ k : Fin 8, quotLift gIdeal v hv (w k) = gX k)
    (hco : ∀ k : Fin 8, leftCoact HSub (v k) =
      Algebra.TensorProduct.map (AlgHom.id ℂ HCoord) (quotLift gIdeal v hv)
        (leftCoact HSub (gX k))) :
    { σ : Ggrp.Coord ≃ₐ[ℂ] Ggrp.Coord //
      (∀ x, x ∈ leftInvariants HSub ↔ σ x ∈ leftInvariants HSub) ∧
      ∀ k, σ (gX k) = v k } := by
  let φ := quotLift gIdeal v hv
  let ψ := quotLift gIdeal w hw
  have hli : Function.LeftInverse ψ φ :=
    quot_algHom_ext gMk Ideal.Quotient.mk_surjective (ψ.comp φ) (AlgHom.id ℂ _)
      fun k => (congrArg ψ (MvPolynomial.aeval_X v k)).trans (hvw k)
  have hri : Function.RightInverse ψ φ :=
    quot_algHom_ext gMk Ideal.Quotient.mk_surjective (φ.comp ψ) (AlgHom.id ℂ _)
      fun k => (congrArg φ (MvPolynomial.aeval_X w k)).trans (hwv k)
  let σ : Ggrp.Coord ≃ₐ[ℂ] Ggrp.Coord := AlgEquiv.ofAlgHom φ ψ
    (AlgHom.ext hri) (AlgHom.ext hli)
  have hco_all : ∀ x, leftCoact HSub (φ x) =
      Algebra.TensorProduct.map (AlgHom.id ℂ HCoord) φ (leftCoact HSub x) :=
    quot_algHom_ext gMk Ideal.Quotient.mk_surjective
      ((leftCoact HSub).comp φ)
      ((Algebra.TensorProduct.map (AlgHom.id ℂ HCoord) φ).comp (leftCoact HSub))
      fun k => (congrArg (leftCoact HSub) (MvPolynomial.aeval_X v k)).trans (hco k)
  refine ⟨σ, fun x => ⟨fun hx => ?_, fun hx => ?_⟩, MvPolynomial.aeval_X v⟩
  · change leftCoact HSub (φ x) = 1 ⊗ₜ[ℂ] φ x
    have hx' : leftCoact HSub x = 1 ⊗ₜ[ℂ] x := hx
    rw [hco_all x, hx', Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  · have hx' : leftCoact HSub (φ x) = 1 ⊗ₜ[ℂ] φ x := hx
    rw [hco_all x] at hx'
    have hinj := congrArg (Algebra.TensorProduct.map (AlgHom.id ℂ HCoord) ψ) hx'
    rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id,
      show ψ.comp φ = AlgHom.id ℂ GCoord from AlgHom.ext hli,
      Algebra.TensorProduct.map_id, AlgHom.id_apply,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, hli x] at hinj
    exact hinj

private lemma h_coact_map2 (φ : GCoord →ₐ[ℂ] GCoord) (u₁ u₂ x₁ x₂ : GCoord) :
    Algebra.TensorProduct.map (AlgHom.id ℂ HCoord) φ
      (Algebra.TensorProduct.map HSub.res.toAlgHom (AlgHom.id ℂ GCoord)
        (u₁ ⊗ₜ[ℂ] x₁ + u₂ ⊗ₜ[ℂ] x₂)) =
      HSub.res u₁ ⊗ₜ[ℂ] φ x₁ + HSub.res u₂ ⊗ₜ[ℂ] φ x₂ := by
  rw [map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
    map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul]; rfl

private lemma h_coact_id2 (u₁ u₂ x₁ x₂ : GCoord) :
    Algebra.TensorProduct.map HSub.res.toAlgHom (AlgHom.id ℂ GCoord)
      (u₁ ⊗ₜ[ℂ] x₁ + u₂ ⊗ₜ[ℂ] x₂) =
      HSub.res u₁ ⊗ₜ[ℂ] x₁ + HSub.res u₂ ⊗ₜ[ℂ] x₂ := by
  rw [map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul]; rfl

private noncomputable def h_local_triv_sym1 :
    { σ : Ggrp.Coord ≃ₐ[ℂ] Ggrp.Coord //
      (∀ x, x ∈ leftInvariants HSub ↔ σ x ∈ leftInvariants HSub) ∧
      σ (gX 3) = gX 2 ∧ σ (gX 7) = gX 7 } := by
  let v1 : Fin 8 → GCoord := ![-gX 1, gX 0, -gX 3, gX 2, gX 4, gX 5, gX 6, gX 7]
  let w1 : Fin 8 → GCoord := ![gX 1, -gX 0, gX 3, -gX 2, gX 4, gX 5, gX 6, gX 7]
  have hv1 : gIdeal ≤ RingHom.ker (MvPolynomial.aeval v1).toRingHom := lift_rel_le _ _ (by
    rintro _ (rfl | rfl)
    · simp only [map_sub, map_mul, map_one, MvPolynomial.aeval_X, v1, Matrix.cons_val]
      linear_combination g_det1
    · simp only [map_sub, map_mul, map_one, MvPolynomial.aeval_X, v1, Matrix.cons_val]
      exact sub_eq_zero.mpr g_det2)
  have hw1 : gIdeal ≤ RingHom.ker (MvPolynomial.aeval w1).toRingHom := lift_rel_le _ _ (by
    rintro _ (rfl | rfl)
    · simp only [map_sub, map_mul, map_one, MvPolynomial.aeval_X, w1, Matrix.cons_val]
      linear_combination g_det1
    · simp only [map_sub, map_mul, map_one, MvPolynomial.aeval_X, w1, Matrix.cons_val]
      exact sub_eq_zero.mpr g_det2)
  have h1 : ∀ j, quotLift gIdeal v1 hv1 (gX j) = v1 j := MvPolynomial.aeval_X v1
  have h2 : ∀ j, quotLift gIdeal w1 hw1 (gX j) = w1 j := MvPolynomial.aeval_X w1
  let ⟨σ, hσ, hσX⟩ := h_mkAuto v1 w1 hv1 hw1
    (fun k => by
      fin_cases k <;>
        (dsimp only [Fin.mk_zero, Fin.reduceFinMk, v1, Matrix.cons_val]
         try rw [map_neg]
         rw [h2]; dsimp only [w1, Matrix.cons_val]; try exact neg_neg _))
    (fun k => by
      fin_cases k <;>
        (dsimp only [Fin.mk_zero, Fin.reduceFinMk, w1, Matrix.cons_val]
         try rw [map_neg]
         rw [h1]; dsimp only [v1, Matrix.cons_val]; try exact neg_neg _))
    (fun k => by
      have hc := leftCoact_gX (K := HSub)
      fin_cases k <;>
        (dsimp only [Fin.mk_zero, Fin.reduceFinMk, v1, Matrix.cons_val]
         try rw [map_neg]
         rw [hc]; try rw [hc]
         dsimp only [gComulVec, Matrix.cons_val]
         rw [h_coact_map2, h_coact_id2, h1, h1]
         dsimp only [v1, Matrix.cons_val]
         try simp only [TensorProduct.tmul_neg]
         try abel))
  exact ⟨σ, hσ, hσX 3, hσX 7⟩

private noncomputable def h_local_triv_sym2 :
    { σ : Ggrp.Coord ≃ₐ[ℂ] Ggrp.Coord //
      (∀ x, x ∈ leftInvariants HSub ↔ σ x ∈ leftInvariants HSub) ∧
      σ (gX 2) = gX 2 ∧ σ (gX 3) = gX 3 ∧ σ (gX 7) = gX 6 } := by
  let v2 : Fin 8 → GCoord := ![gX 0, gX 1, gX 2, gX 3, -gX 5, gX 4, -gX 7, gX 6]
  let w2 : Fin 8 → GCoord := ![gX 0, gX 1, gX 2, gX 3, gX 5, -gX 4, gX 7, -gX 6]
  have hv2 : gIdeal ≤ RingHom.ker (MvPolynomial.aeval v2).toRingHom := lift_rel_le _ _ (by
    rintro _ (rfl | rfl)
    · simp only [map_sub, map_mul, map_one, MvPolynomial.aeval_X, v2, Matrix.cons_val]
      exact sub_eq_zero.mpr g_det1
    · simp only [map_sub, map_mul, map_one, MvPolynomial.aeval_X, v2, Matrix.cons_val]
      linear_combination g_det2)
  have hw2 : gIdeal ≤ RingHom.ker (MvPolynomial.aeval w2).toRingHom := lift_rel_le _ _ (by
    rintro _ (rfl | rfl)
    · simp only [map_sub, map_mul, map_one, MvPolynomial.aeval_X, w2, Matrix.cons_val]
      exact sub_eq_zero.mpr g_det1
    · simp only [map_sub, map_mul, map_one, MvPolynomial.aeval_X, w2, Matrix.cons_val]
      linear_combination g_det2)
  have h1 : ∀ j, quotLift gIdeal v2 hv2 (gX j) = v2 j := MvPolynomial.aeval_X v2
  have h2 : ∀ j, quotLift gIdeal w2 hw2 (gX j) = w2 j := MvPolynomial.aeval_X w2
  let ⟨σ, hσ, hσX⟩ := h_mkAuto v2 w2 hv2 hw2
    (fun k => by
      fin_cases k <;>
        (dsimp only [Fin.mk_zero, Fin.reduceFinMk, v2, Matrix.cons_val]
         try rw [map_neg]
         rw [h2]; dsimp only [w2, Matrix.cons_val]; try exact neg_neg _))
    (fun k => by
      fin_cases k <;>
        (dsimp only [Fin.mk_zero, Fin.reduceFinMk, w2, Matrix.cons_val]
         try rw [map_neg]
         rw [h1]; dsimp only [v2, Matrix.cons_val]; try exact neg_neg _))
    (fun k => by
      have hc := leftCoact_gX (K := HSub)
      fin_cases k <;>
        (dsimp only [Fin.mk_zero, Fin.reduceFinMk, v2, Matrix.cons_val]
         try rw [map_neg]
         rw [hc]; try rw [hc]
         dsimp only [gComulVec, Matrix.cons_val]
         rw [h_coact_map2, h_coact_id2, h1, h1]
         dsimp only [v2, Matrix.cons_val]
         try simp only [TensorProduct.tmul_neg]
         try abel))
  exact ⟨σ, hσ, hσX 2, hσX 3, hσX 7⟩

/-- Right-Weyl symmetry of `G` transports `h_local_triv_base` from `wInv 3` to every `wInv i`. -/
private lemma h_local_triv_sym (i : Fin 4) :
    ∃ σ : Ggrp.Coord ≃ₐ[ℂ] Ggrp.Coord,
      (∀ x : Ggrp.Coord, x ∈ leftInvariants HSub ↔ σ x ∈ leftInvariants HSub) ∧
      σ (wVal 3) = wVal i := by
  obtain ⟨σ₁, hσ₁, h13, h17⟩ := h_local_triv_sym1
  obtain ⟨σ₂, hσ₂, h22, h23, h27⟩ := h_local_triv_sym2
  fin_cases i
  · exact ⟨σ₁.trans σ₂, fun x => (hσ₁ x).trans (hσ₂ (σ₁ x)),
      by change σ₂ (σ₁ (gX 3 * gX 7)) = gX 2 * gX 6; rw [map_mul, h13, h17, map_mul, h22, h27]⟩
  · exact ⟨σ₁, hσ₁, by change σ₁ (gX 3 * gX 7) = gX 2 * gX 7; rw [map_mul, h13, h17]⟩
  · exact ⟨σ₂, hσ₂, by change σ₂ (gX 3 * gX 7) = gX 3 * gX 6; rw [map_mul, h23, h27]⟩
  · exact ⟨AlgEquiv.refl, fun _ => Iff.rfl, rfl⟩

lemma h_local_triv (i : Fin 4) :
    let R := Localization.Away (wInv i : HInv)
    let A := Localization.Away (wVal i : Ggrp.Coord)
    let f : R →+* A := IsLocalization.map A (leftInvariants HSub).val.toRingHom
      (Submonoid.powers_le.mpr ((show (wInv i : HInv) ∈ Submonoid.comap (leftInvariants
        HSub).val.toRingHom (Submonoid.powers (wVal i)) from Submonoid.mem_powers (wVal i))))
    f.Flat ∧ ∃ s : A →+* R, s.comp f = RingHom.id R := by
  obtain ⟨σ, hσ_inv, hσ_w⟩ := h_local_triv_sym i
  obtain ⟨hflat3, s3, hs3⟩ := h_local_triv_base
  let σR : HInv ≃+* HInv :=
    { toFun := fun x => ⟨σ x.1, (hσ_inv x.1).mp x.2⟩
      invFun := fun x => ⟨σ.symm x.1, (hσ_inv (σ.symm x.1)).mpr
        (by rw [σ.apply_symm_apply]; exact x.2)⟩
      left_inv := fun x => Subtype.ext (σ.symm_apply_apply x.1)
      right_inv := fun x => Subtype.ext (σ.apply_symm_apply x.1)
      map_mul' := fun x y => Subtype.ext (map_mul σ x.1 y.1)
      map_add' := fun x y => Subtype.ext (map_add σ x.1 y.1) }
  have hσR_w : σR (wInv 3) = wInv i := Subtype.ext hσ_w
  intro R A f
  have hR1 : Submonoid.powers (wInv 3) ≤
      Submonoid.comap σR.toRingHom (Submonoid.powers (wInv i)) :=
    Submonoid.powers_le.mpr (show σR (wInv 3) ∈ Submonoid.powers (wInv i) from
      hσR_w ▸ Submonoid.mem_powers (wInv i))
  have hR2 : Submonoid.powers (wInv i) ≤
      Submonoid.comap σR.symm.toRingHom (Submonoid.powers (wInv 3)) :=
    Submonoid.powers_le.mpr (show σR.symm (wInv i) ∈ Submonoid.powers (wInv 3) from
      (σR.symm_apply_eq.mpr hσR_w.symm) ▸ Submonoid.mem_powers (wInv 3))
  let fR : Localization.Away (wInv 3) →+* R := IsLocalization.map R σR.toRingHom hR1
  let gR : R →+* Localization.Away (wInv 3) :=
    IsLocalization.map (Localization.Away (wInv 3)) σR.symm.toRingHom hR2
  have hgRfR : gR.comp fR = RingHom.id _ :=
    IsLocalization.ringHom_ext (Submonoid.powers (wInv 3)) (RingHom.ext fun y => by
      simp only [RingHom.comp_apply, RingHom.id_apply, fR, gR, IsLocalization.map_eq]
      exact congrArg (algebraMap HInv _) (σR.symm_apply_apply y))
  have hfRgR : fR.comp gR = RingHom.id _ :=
    IsLocalization.ringHom_ext (Submonoid.powers (wInv i)) (RingHom.ext fun y => by
      simp only [RingHom.comp_apply, RingHom.id_apply, fR, gR, IsLocalization.map_eq]
      exact congrArg (algebraMap HInv _) (σR.apply_symm_apply y))
  let eR : Localization.Away (wInv 3) ≃+* R := RingEquiv.ofRingHom fR gR hfRgR hgRfR
  have hA1 : Submonoid.powers (wVal 3) ≤
      Submonoid.comap σ.toRingHom (Submonoid.powers (wVal i)) :=
    Submonoid.powers_le.mpr (show σ (wVal 3) ∈ Submonoid.powers (wVal i) from
      hσ_w ▸ Submonoid.mem_powers (wVal i))
  have hA2 : Submonoid.powers (wVal i) ≤
      Submonoid.comap σ.symm.toRingHom (Submonoid.powers (wVal 3)) :=
    Submonoid.powers_le.mpr (show σ.symm (wVal i) ∈ Submonoid.powers (wVal 3) from
      (σ.symm_apply_eq.mpr hσ_w.symm) ▸ Submonoid.mem_powers (wVal 3))
  let fA : Localization.Away (wVal 3) →+* A := IsLocalization.map A σ.toRingHom hA1
  let gA : A →+* Localization.Away (wVal 3) :=
    IsLocalization.map (Localization.Away (wVal 3)) σ.symm.toRingHom hA2
  have hgAfA : gA.comp fA = RingHom.id _ :=
    IsLocalization.ringHom_ext (Submonoid.powers (wVal 3)) (RingHom.ext fun y => by
      simp only [RingHom.comp_apply, RingHom.id_apply, fA, gA, IsLocalization.map_eq]
      exact congrArg (algebraMap GCoord _) (σ.symm_apply_apply y))
  have hfAgA : fA.comp gA = RingHom.id _ :=
    IsLocalization.ringHom_ext (Submonoid.powers (wVal i)) (RingHom.ext fun y => by
      simp only [RingHom.comp_apply, RingHom.id_apply, fA, gA, IsLocalization.map_eq]
      exact congrArg (algebraMap GCoord _) (σ.apply_symm_apply y))
  let eA : Localization.Away (wVal 3) ≃+* A := RingEquiv.ofRingHom fA gA hfAgA hgAfA
  let f3 : Localization.Away (wInv 3) →+* Localization.Away (wVal 3) :=
    IsLocalization.map (Localization.Away (wVal 3)) (leftInvariants HSub).val.toRingHom
      (Submonoid.powers_le.mpr (show (wInv 3 : HInv) ∈
        Submonoid.comap (leftInvariants HSub).val.toRingHom (Submonoid.powers (wVal 3))
        from Submonoid.mem_powers (wVal 3)))
  have hsq : f = (eA.toRingHom.comp f3).comp eR.symm.toRingHom :=
    IsLocalization.ringHom_ext (Submonoid.powers (wInv i)) (RingHom.ext fun y => by
      have h1 : f (algebraMap HInv R y) = algebraMap GCoord A y.1 := IsLocalization.map_eq _ y
      have h2 : eR.symm.toRingHom (algebraMap HInv R y) =
          algebraMap HInv (Localization.Away (wInv 3)) (σR.symm y) := IsLocalization.map_eq hR2 y
      have h3 : f3 (algebraMap HInv (Localization.Away (wInv 3)) (σR.symm y)) =
          algebraMap GCoord (Localization.Away (wVal 3)) (σ.symm y.1) :=
        IsLocalization.map_eq _ (σR.symm y)
      have h4 : eA.toRingHom (algebraMap GCoord (Localization.Away (wVal 3)) (σ.symm y.1)) =
          algebraMap GCoord A (σ (σ.symm y.1)) := IsLocalization.map_eq hA1 (σ.symm y.1)
      simp only [RingHom.comp_apply, h1, h2, h3, h4, σ.apply_symm_apply])
  refine ⟨?_, (eR.toRingHom.comp s3).comp eA.symm.toRingHom, ?_⟩
  · rw [hsq]
    have hf1 : eR.symm.toRingHom.Flat := RingHom.Flat.of_bijective eR.symm.bijective
    have hf2 : eA.toRingHom.Flat := RingHom.Flat.of_bijective eA.bijective
    exact RingHom.Flat.comp hf1 (RingHom.Flat.comp hflat3 hf2)
  · ext r
    simp only [hsq, RingHom.comp_apply, RingHom.id_apply]
    have h1 : eA.symm.toRingHom (eA.toRingHom (f3 (eR.symm.toRingHom r))) =
        f3 (eR.symm.toRingHom r) := eA.symm_apply_apply _
    rw [h1]
    have h2 : s3 (f3 (eR.symm.toRingHom r)) = eR.symm.toRingHom r := RingHom.congr_fun hs3 _
    rw [h2]
    exact eR.apply_symm_apply r

lemma h_isQuotientOpen : IsQuotientOpenInAffineClosure HSub := by
  let X : Scheme.{0} := (affineClosureOver HSub).left
  let Uopen : X.Opens := ⨆ i : Fin 4, PrimeSpectrum.basicOpen (wInv i)
  let jLeft : (Uopen : Scheme.{0}) ⟶ X := Uopen.ι
  let U : Over specC := Over.mk (jLeft ≫ (affineClosureOver HSub).hom)
  let j : U ⟶ affineClosureOver HSub := Over.homMk jLeft rfl
  let π : Ggrp.over ⟶ affineClosureOver HSub := toAffineClosureOver HSub
  have hrange : Set.range π.left.base ⊆ Set.range jLeft.base := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    change π.left.base x ∈ Uopen
    by_contra hnot
    have hall : ∀ i : Fin 4, wVal i ∈ x.asIdeal := fun i => by
      by_contra hni
      apply hnot
      refine TopologicalSpace.Opens.mem_iSup.mpr ⟨i, ?_⟩
      change wInv i ∉ (π.left.base x).asIdeal
      exact hni
    have h1 : (1 : GCoord) ∈ x.asIdeal := by
      rw [← wInv_partition]
      exact x.asIdeal.add_mem
        (x.asIdeal.sub_mem
          (x.asIdeal.sub_mem (x.asIdeal.mul_mem_left _ (hall 3))
            (x.asIdeal.mul_mem_left _ (hall 2)))
          (x.asIdeal.mul_mem_left _ (hall 1)))
        (x.asIdeal.mul_mem_left _ (hall 0))
    exact x.isPrime.ne_top ((Ideal.eq_top_of_isUnit_mem x.asIdeal h1 isUnit_one))
  let qLeft : Ggrp.scheme ⟶ (Uopen : Scheme.{0}) := IsOpenImmersion.lift jLeft π.left hrange
  have hqj_left : qLeft ≫ jLeft = π.left := IsOpenImmersion.lift_fac jLeft π.left hrange
  let q : Ggrp.over ⟶ U := Over.homMk qLeft (by
    change qLeft ≫ jLeft ≫ (affineClosureOver HSub).hom = Ggrp.over.hom
    rw [← Category.assoc, hqj_left]; exact Over.w π)
  have hqj : q ≫ j = π := Over.OverMorphism.ext hqj_left
  -- 1. Flat π.left, hence Flat qLeft (since jLeft is an open immersion, stalk maps are isos!)
  have hπ_flat : Flat π.left := by
    refine Flat.of_stalkMap π.left fun x => ?_
    -- Find i : Fin 4 with wVal i ∉ x.asIdeal
    have hex : ∃ i : Fin 4, wVal i ∉ x.asIdeal := by
      by_contra hall; push Not at hall
      have h1 : (1 : GCoord) ∈ x.asIdeal := by
        rw [← wInv_partition]
        exact x.asIdeal.add_mem
          (x.asIdeal.sub_mem
            (x.asIdeal.sub_mem (x.asIdeal.mul_mem_left _ (hall 3))
              (x.asIdeal.mul_mem_left _ (hall 2)))
            (x.asIdeal.mul_mem_left _ (hall 1)))
          (x.asIdeal.mul_mem_left _ (hall 0))
      exact x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem x.asIdeal h1 isUnit_one)
    obtain ⟨i, hi⟩ := hex
    let fi : Localization.Away (wInv i) →+* Localization.Away (wVal i) :=
      IsLocalization.map (Localization.Away (wVal i)) (leftInvariants HSub).val.toRingHom
        (Submonoid.powers_le.mpr ((show (wInv i : HInv) ∈ Submonoid.comap (leftInvariants
          HSub).val.toRingHom (Submonoid.powers (wVal i)) from Submonoid.mem_powers (wVal i))))
    have hfi_flat : Flat (Spec.map (CommRingCat.ofHom fi)) :=
      (HasRingHomProperty.Spec_iff (P := @Flat)).mpr (h_local_triv i).1
    let pA : Spec (CommRingCat.of (Localization.Away (wVal i))) :=
      ⟨Ideal.map (algebraMap GCoord _) x.asIdeal,
        IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers (wVal i)) _ x.asIdeal
          x.isPrime (Set.disjoint_left.mpr fun _ ⟨n, hn⟩ hp => hi (x.isPrime.mem_of_pow_mem n
            (by dsimp only at hn; rwa [hn])))⟩
    let ιA : Spec (CommRingCat.of (Localization.Away (wVal i))) ⟶ Ggrp.scheme :=
      Spec.map (CommRingCat.ofHom (algebraMap GCoord (Localization.Away (wVal i))))
    let ιR : Spec (CommRingCat.of (Localization.Away (wInv i))) ⟶ X :=
      Spec.map (CommRingCat.ofHom (algebraMap HInv (Localization.Away (wInv i))))
    have : IsOpenImmersion ιA := IsOpenImmersion.of_isLocalization (wVal i)
    have : IsOpenImmersion ιR := IsOpenImmersion.of_isLocalization (wInv i)
    have hpA : ιA.base pA = x := PrimeSpectrum.ext
      (IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers (wVal i)) _ x.isPrime
        (Set.disjoint_left.mpr fun _ ⟨n, hn⟩ hp => hi (x.isPrime.mem_of_pow_mem n
          (by dsimp only at hn; rwa [hn]))))
    have hcomm : ιA ≫ π.left = Spec.map (CommRingCat.ofHom fi) ≫ ιR := by
      have hsubi : Submonoid.powers (wInv i) ≤
          Submonoid.comap (leftInvariants HSub).val.toRingHom (Submonoid.powers (wVal i)) :=
        Submonoid.powers_le.mpr (show (wInv i : HInv) ∈
          Submonoid.comap (leftInvariants HSub).val.toRingHom (Submonoid.powers (wVal i))
          from Submonoid.mem_powers (wVal i))
      have hpt : ∀ y : HInv,
          algebraMap GCoord (Localization.Away (wVal i)) ((leftInvariants HSub).val.toRingHom y) =
            fi (algebraMap HInv (Localization.Away (wInv i)) y) :=
        fun y => (IsLocalization.map_eq hsubi y).symm
      have hrf : (algebraMap GCoord (Localization.Away (wVal i))).comp
          (leftInvariants HSub).val.toRingHom =
          fi.comp (algebraMap HInv (Localization.Away (wInv i))) :=
        RingHom.ext hpt
      have h1 : ιA ≫ π.left =
          Spec.map (CommRingCat.ofHom ((algebraMap GCoord (Localization.Away (wVal i))).comp
            (leftInvariants HSub).val.toRingHom)) := by
        rw [CommRingCat.ofHom_comp, Spec.map_comp]; rfl
      have h2 : Spec.map (CommRingCat.ofHom fi) ≫ ιR =
          Spec.map (CommRingCat.ofHom (fi.comp (algebraMap HInv (Localization.Away (wInv i))))) :=
            by
        rw [CommRingCat.ofHom_comp, Spec.map_comp]; rfl
      rw [h1, h2, hrf]
    have hstalk_comp := Scheme.Hom.stalkMap_comp ιA π.left pA
    have hfi_st : ((Spec.map (CommRingCat.ofHom fi)).stalkMap pA).hom.Flat :=
      Flat.stalkMap (Spec.map (CommRingCat.ofHom fi)) pA
    have hιA_iso : IsIso (ιA.stalkMap pA) := inferInstance
    have hιR_iso : IsIso (ιR.stalkMap ((Spec.map (CommRingCat.ofHom fi)).base pA)) := inferInstance
    have h1 : (ιR.stalkMap _ ≫ (Spec.map (CommRingCat.ofHom fi)).stalkMap pA).hom.Flat :=
      RingHom.Flat.comp (RingHom.Flat.of_bijective
        ((ConcreteCategory.isIso_iff_bijective _).mp hιR_iso)) hfi_st
    have h2 : ((ιA ≫ π.left).stalkMap pA).hom.Flat := by
      rw [Scheme.Hom.stalkMap_congr_hom _ _ hcomm pA, Scheme.Hom.stalkMap_comp]
      exact RingHom.Flat.comp (RingHom.Flat.of_bijective
        ((ConcreteCategory.isIso_iff_bijective _).mp inferInstance)) h1
    have h3 : (π.left.stalkMap (ιA.base pA)).hom.Flat := by
      let u1 := π.left.stalkMap (ιA.base pA)
      let u2 := ιA.stalkMap pA
      have heq : u1 = (ιA ≫ π.left).stalkMap pA ≫ inv u2 :=
        ((Category.comp_id u1).symm.trans
          ((congrArg (u1 ≫ ·) (IsIso.hom_inv_id u2).symm).trans
            (Category.assoc u1 u2 (inv u2)).symm)).trans
          (congrArg (· ≫ inv u2) hstalk_comp.symm)
      have hu2i : IsIso (inv u2) := inferInstance
      have hfl : ((ιA ≫ π.left).stalkMap pA ≫ inv u2).hom.Flat :=
        RingHom.Flat.comp h2 (RingHom.Flat.of_bijective
          ((ConcreteCategory.isIso_iff_bijective _).mp hu2i))
      exact Eq.ndrec (motive := fun g => g.hom.Flat) hfl heq.symm
    generalize ιA.base pA = q at hpA h3
    subst hpA; exact h3
  have hq_flat : Flat qLeft := by
    refine Flat.of_stalkMap qLeft fun x => ?_
    have hst := Scheme.Hom.stalkMap_comp qLeft jLeft x
    have hj_iso : IsIso (jLeft.stalkMap (qLeft.base x)) := inferInstance
    have hπx : ((qLeft ≫ jLeft).stalkMap x).hom.Flat := by
      rw [Scheme.Hom.stalkMap_congr_hom _ _ hqj_left x]
      exact RingHom.Flat.comp (RingHom.Flat.of_bijective
        ((ConcreteCategory.isIso_iff_bijective _).mp inferInstance)) (Flat.stalkMap π.left x)
    have heq : qLeft.stalkMap x =
        inv (jLeft.stalkMap (qLeft.base x)) ≫ (qLeft ≫ jLeft).stalkMap x := by
      rw [hst, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
    rw [heq]
    exact RingHom.Flat.comp (RingHom.Flat.of_bijective
      ((ConcreteCategory.isIso_iff_bijective _).mp inferInstance)) hπx
  -- 2. LocallyOfFinitePresentation qLeft
  have hq_lfp : LocallyOfFinitePresentation qLeft := by
    have : IsNoetherianRing HInv :=
      isNoetherianRing_of_surjective _ _ wGen.toRingHom wGen_surjective
    have : Algebra.FiniteType ℂ GCoord := Ggrp.finiteType
    have : Algebra.FiniteType HInv GCoord :=
        Algebra.FiniteType.of_restrictScalars_finiteType ℂ HInv GCoord
    have hfp : Algebra.FinitePresentation HInv GCoord :=
      Algebra.FinitePresentation.of_finiteType.mp inferInstance
    have hπ_lfp : LocallyOfFinitePresentation π.left :=
      (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mpr hfp
    have : LocallyOfFinitePresentation π.left := hπ_lfp
    let pb : Ggrp.scheme ⟶ Limits.pullback π.left jLeft :=
      Limits.pullback.lift (𝟙 Ggrp.scheme) qLeft ((Category.id_comp π.left).trans hqj_left.symm)
    have hfst : pb ≫ Limits.pullback.fst π.left jLeft = 𝟙 Ggrp.scheme :=
      Limits.pullback.lift_fst _ _ _
    have hsnd : pb ≫ Limits.pullback.snd π.left jLeft = qLeft :=
      Limits.pullback.lift_snd _ _ _
    have hmono : Mono (Limits.pullback.fst π.left jLeft) := Limits.pullback.fst_of_mono
    have : IsIso pb :=
      ⟨⟨Limits.pullback.fst π.left jLeft, hfst,
        (cancel_mono (Limits.pullback.fst π.left jLeft)).mp
          ((Category.assoc (Limits.pullback.fst π.left jLeft) pb
            (Limits.pullback.fst π.left jLeft)).trans
            ((congrArg (Limits.pullback.fst π.left jLeft ≫ ·) hfst).trans
              ((Category.comp_id _).trans (Category.id_comp _).symm)))⟩⟩
    have hlfp_snd : LocallyOfFinitePresentation (Limits.pullback.snd π.left jLeft) := inferInstance
    rw [← hsnd]
    exact MorphismProperty.comp_mem _ pb (Limits.pullback.snd π.left jLeft) inferInstance hlfp_snd
  -- 3. Surjective qLeft
  have hq_surj : Surjective qLeft := ⟨fun y => by
    have hy : jLeft.base y ∈ Uopen := y.2
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
    have hwi : wInv i ∉ (jLeft.base y).asIdeal := hi
    obtain ⟨_, si, hsi⟩ := h_local_triv i
    let pR : Ideal (Localization.Away (wInv i)) :=
      Ideal.map (algebraMap HInv _) (jLeft.base y).asIdeal
    have hpR : pR.IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers (wInv i)) _ _
        (jLeft.base y).isPrime
        (Set.disjoint_left.mpr fun _ ⟨n, hn⟩ hp => hwi ((jLeft.base y).isPrime.mem_of_pow_mem n
          (by dsimp only at hn; rwa [hn])))
    let x : Ggrp.scheme :=
      ⟨Ideal.comap (si.comp (algebraMap GCoord (Localization.Away (wVal i)))) pR,
        Ideal.IsPrime.comap _⟩
    refine ⟨x, jLeft.isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, hqj_left]
    apply PrimeSpectrum.ext
    ext z
    change si (algebraMap GCoord (Localization.Away (wVal i)) z.1) ∈ pR ↔
      z ∈ (jLeft.base y).asIdeal
    have hsz : si (algebraMap GCoord (Localization.Away (wVal i)) z.1) =
        algebraMap HInv (Localization.Away (wInv i)) z := by
      have hsub : Submonoid.powers (wInv i) ≤
          Submonoid.comap (leftInvariants HSub).val.toRingHom (Submonoid.powers (wVal i)) :=
        Submonoid.powers_le.mpr (show (wInv i : HInv) ∈
          Submonoid.comap (leftInvariants HSub).val.toRingHom (Submonoid.powers (wVal i))
          from Submonoid.mem_powers (wVal i))
      have hf : IsLocalization.map (Localization.Away (wVal i))
          (leftInvariants HSub).val.toRingHom hsub
          (algebraMap HInv (Localization.Away (wInv i)) z) =
          algebraMap GCoord (Localization.Away (wVal i)) z.1 :=
        IsLocalization.map_eq hsub z
      rw [← hf]; exact RingHom.congr_fun hsi (algebraMap HInv (Localization.Away (wInv i)) z)
    rw [hsz]
    have hcm := IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers (wInv i))
      (Localization.Away (wInv i)) (jLeft.base y).isPrime
      (Set.disjoint_left.mpr fun _ ⟨n, hn⟩ hp => hwi ((jLeft.base y).isPrime.mem_of_pow_mem n
        (by dsimp only at hn; rwa [hn])))
    exact Ideal.ext_iff.mp hcm z⟩
  -- 4. H-invariance and shear bijectivity of q
  let β := mkLeftMulAction HSub
  have hj_mono : ∀ {S : Over specC} (a b : S ⟶ U), a ≫ j = b ≫ j → a = b := fun a b h =>
    Over.OverMorphism.ext ((cancel_mono jLeft).mp (congrArg Over.Hom.left h))
  have hinv : ∀ (S : Over specC) (k : HGrp.Point (overAlg S)) (x : S ⟶ Ggrp.over),
      β.act S k x ≫ q = x ≫ q := fun S k x => by
    apply hj_mono
    rw [Category.assoc, Category.assoc, hqj]
    apply overSpecToAlgHom_injective
    have hcm1 := overSpecToAlgHom_comp_map (leftInvariants HSub).val (β.act S k x)
    have hcm2 := overSpecToAlgHom_comp_map (leftInvariants HSub).val x
    refine hcm1.trans (Eq.trans ?_ hcm2.symm)
    rw [isLeftMulAction_mk]
    ext ⟨a, ha⟩
    have ha' : leftCoact HSub a = 1 ⊗ₜ[ℂ] a := ha
    change Algebra.TensorProduct.lift (k.comp HSub.res.toAlgHom) (overSpecToAlgHom x)
      (fun _ _ => Commute.all _ _) (Coalgebra.comul (R := ℂ) a) = overSpecToAlgHom x a
    have hl : Algebra.TensorProduct.lift (k.comp HSub.res.toAlgHom) (overSpecToAlgHom x)
        (fun _ _ => Commute.all _ _) (Coalgebra.comul (R := ℂ) a) =
        Algebra.TensorProduct.lift k (overSpecToAlgHom x)
          (fun _ _ => Commute.all _ _) (leftCoact HSub a) := by
      unfold leftCoact
      have hgen : ∀ z : GCoord ⊗[ℂ] GCoord,
          Algebra.TensorProduct.lift (k.comp HSub.res.toAlgHom) (overSpecToAlgHom x)
            (fun _ _ => Commute.all _ _) z =
          Algebra.TensorProduct.lift k (overSpecToAlgHom x) (fun _ _ => Commute.all _ _)
            (Algebra.TensorProduct.map HSub.res.toAlgHom (AlgHom.id ℂ GCoord) z) := fun z => by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul u v => rfl
        | add u v hu hv => simp only [map_add, hu, hv]
      exact hgen (Coalgebra.comul (R := ℂ) a)
    rw [hl, ha', Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  have hshear : ∀ S : Over specC,
      Function.Bijective (fun kx : HGrp.Point (overAlg S) × (S ⟶ Ggrp.over) =>
        (⟨(β.act S kx.1 kx.2, kx.2), hinv S kx.1 kx.2⟩ :
          {xx : (S ⟶ Ggrp.over) × (S ⟶ Ggrp.over) // xx.1 ≫ q = xx.2 ≫ q})) := fun S => by
    have hinc_inj : Function.Injective (HSub.incl (overAlg S)) := fun k₁ k₂ h =>
      AlgHom.ext fun a => by
        obtain ⟨b, rfl⟩ := HSub.res_surjective a; exact AlgHom.congr_fun h b
    constructor
    · rintro ⟨k₁, x₁⟩ ⟨k₂, x₂⟩ heq
      have hx : x₁ = x₂ := congrArg (fun z => z.1.2) heq
      subst hx
      have hact : Ggrp.mulPoint (HSub.incl (overAlg S) k₁) (overSpecToAlgHom x₁) =
          Ggrp.mulPoint (HSub.incl (overAlg S) k₂) (overSpecToAlgHom x₁) := by
        have := congrArg (fun z => overSpecToAlgHom z.1.1) heq
        simpa [β, mkLeftMulAction, overSpecToAlgHom_algHomToOverSpec] using this
      have hk : HSub.incl (overAlg S) k₁ = HSub.incl (overAlg S) k₂ := by
        have := congrArg (fun p => Ggrp.mulPoint p (invPoint Ggrp (overSpecToAlgHom x₁))) hact
        simpa [mulPoint_assoc, mulPoint_invPoint, mulPoint_onePoint] using this
      exact Prod.ext (hinc_inj hk) rfl
    · rintro ⟨⟨x', x⟩, hxx⟩
      let g' := overSpecToAlgHom x'
      let g := overSpecToAlgHom x
      have hπeq : x' ≫ π = x ≫ π := by
        rw [← hqj, ← Category.assoc, ← Category.assoc, hxx]
      have hweq : ∀ i : Fin 4, g' (wVal i) = g (wVal i) := fun i => by
        have := AlgHom.congr_fun (congrArg overSpecToAlgHom hπeq) (wInv i)
        have hcm1 :=
            AlgHom.congr_fun (overSpecToAlgHom_comp_map (leftInvariants HSub).val x') (wInv i)
        have hcm2 :=
            AlgHom.congr_fun (overSpecToAlgHom_comp_map (leftInvariants HSub).val x) (wInv i)
        exact hcm1.symm.trans (this.trans hcm2)
      have hw0 : g' (gX 2) * g' (gX 6) = g (gX 2) * g (gX 6) := by
        simpa [wVal, map_mul] using hweq 0
      have hw1 : g' (gX 2) * g' (gX 7) = g (gX 2) * g (gX 7) := by
        simpa [wVal, map_mul] using hweq 1
      have hw2 : g' (gX 3) * g' (gX 6) = g (gX 3) * g (gX 6) := by
        simpa [wVal, map_mul] using hweq 2
      have hw3 : g' (gX 3) * g' (gX 7) = g (gX 3) * g (gX 7) := by
        simpa [wVal, map_mul] using hweq 3
      have hd1 : g (gX 0) * g (gX 3) - g (gX 1) * g (gX 2) = 1 := by
        rw [← map_mul, ← map_mul, ← map_sub, g_det1, map_one]
      have hd2 : g (gX 4) * g (gX 7) - g (gX 5) * g (gX 6) = 1 := by
        rw [← map_mul, ← map_mul, ← map_sub, g_det2, map_one]
      have hd1' : g' (gX 0) * g' (gX 3) - g' (gX 1) * g' (gX 2) = 1 := by
        rw [← map_mul, ← map_mul, ← map_sub, g_det1, map_one]
      have hd2' : g' (gX 4) * g' (gX 7) - g' (gX 5) * g' (gX 6) = 1 := by
        rw [← map_mul, ← map_mul, ← map_sub, g_det2, map_one]
      -- Compute h = g' * g⁻¹ explicitly
      let t := g' (gX 0) * g (gX 3) - g' (gX 1) * g (gX 2)
      let ti := g' (gX 3) * g (gX 0) - g' (gX 2) * g (gX 1)
      let s1 := g' (gX 1) * g (gX 0) - g' (gX 0) * g (gX 1)
      let s2 := g' (gX 5) * g (gX 4) - g' (gX 4) * g (gX 5)
      have hc1_h : g' (gX 2) * g (gX 3) - g' (gX 3) * g (gX 2) = 0 := by
        linear_combination -(g' (gX 2) * g (gX 3) - g' (gX 3) * g (gX 2)) * hd2' +
          g' (gX 4) * g (gX 3) * hw1 - g' (gX 4) * g (gX 2) * hw3 -
          g' (gX 5) * g (gX 3) * hw0 + g' (gX 5) * g (gX 2) * hw2
      have hc2_h : g' (gX 6) * g (gX 7) - g' (gX 7) * g (gX 6) = 0 := by
        linear_combination -(g' (gX 6) * g (gX 7) - g' (gX 7) * g (gX 6)) * hd1' +
          g' (gX 0) * g (gX 7) * hw2 - g' (gX 0) * g (gX 6) * hw3 -
          g' (gX 1) * g (gX 7) * hw0 + g' (gX 1) * g (gX 6) * hw1
      have htt : t * ti = 1 := by
        linear_combination (g' (gX 0) * g' (gX 3) - g' (gX 1) * g' (gX 2)) * hd1 + hd1' +
          s1 * hc1_h
      let ti2 := g' (gX 7) * g (gX 4) - g' (gX 6) * g (gX 5)
      let t2 := g' (gX 4) * g (gX 7) - g' (gX 5) * g (gX 6)
      have hti_prod : ti * ti2 = 1 := by
        linear_combination g (gX 0) * g (gX 4) * hw3 - g (gX 0) * g (gX 5) * hw2 -
          g (gX 1) * g (gX 4) * hw1 + g (gX 1) * g (gX 5) * hw0 +
          (g (gX 0) * g (gX 3) - g (gX 1) * g (gX 2)) * hd2 + hd1
      have hti2_eq : t = ti2 := by
        linear_combination -t * hti_prod + ti2 * htt
      have ht2_ti2 : t2 * ti2 = 1 := by
        linear_combination (g' (gX 4) * g' (gX 7) - g' (gX 5) * g' (gX 6)) * hd2 + hd2' +
          s2 * hc2_h
      have ht2_eq : ti = t2 := by
        linear_combination -ti * ht2_ti2 + t2 * hti_prod
      let k : HGrp.Point (overAlg S) :=
        quotLift hIdeal ![t, ti, s1, s2] (lift_rel_le _ _ (by
          rintro _ rfl; exact aeval_unit_rel ![t, ti, s1, s2] 0 1 htt))
      refine ⟨(k, x), Subtype.ext (Prod.ext ?_ rfl)⟩
      apply overSpecToAlgHom_injective
      change overSpecToAlgHom (algHomToOverSpec _) = g'
      rw [overSpecToAlgHom_algHomToOverSpec]
      have hk_val : ∀ j : Fin 4, k (hX j) = (![t, ti, s1, s2] : Fin 4 → overAlg S) j :=
        MvPolynomial.aeval_X _
      have hHinc : ∀ j : Fin 8, HSub.incl (overAlg S) k (gX j) = k (hResVec j) :=
        fun j => congrArg k (hSub_res j)
      refine AlgHom.ext <| quot_algHom_ext gMk Ideal.Quotient.mk_surjective _ _ fun i => ?_
      change Ggrp.mulPoint (HSub.incl (overAlg S) k) g (gX i) = g' (gX i)
      rw [mulPoint_apply, g_comul i]
      fin_cases i <;> simp only [Fin.mk_zero, Fin.reduceFinMk, gComulVec, Matrix.cons_val,
        map_add, Algebra.TensorProduct.lift_tmul, hHinc, hResVec, map_zero, hk_val]
      · linear_combination g' (gX 0) * hd1
      · linear_combination g' (gX 1) * hd1
      · linear_combination g' (gX 2) * hd1 - g (gX 0) * hc1_h
      · linear_combination g' (gX 3) * hd1 - g (gX 1) * hc1_h
      · rw [ht2_eq]; linear_combination g' (gX 4) * hd2
      · rw [ht2_eq]; linear_combination g' (gX 5) * hd2
      · rw [hti2_eq]; linear_combination g' (gX 6) * hd2 - g (gX 4) * hc2_h
      · rw [hti2_eq]; linear_combination g' (gX 7) * hd2 - g (gX 5) * hc2_h
  exact Exists.intro U (Exists.intro j (Exists.intro q (Exists.intro β
    (And.intro (show IsOpenImmersion jLeft from inferInstance)
      (And.intro (isLeftMulAction_mk HSub)
        (And.intro hqj (IsFppfTorsor.mk hq_flat hq_lfp hq_surj hinv hshear)))))))

/-! ### Section 6: Induced `H_r`-action on `Spec(ℂ[G]^{H_u})` and non-representability -/

/-- Explicit `H_r`-coaction on `MvPolynomial (Fin 4) ℂ ≅ ℂ[G]^{H_u}` with weights `(-1,-1,1,1)`. -/
noncomputable def hrPolyCoact :
    MvPolynomial (Fin 4) ℂ →ₐ[ℂ] HrGrp.Coord ⊗[ℂ] MvPolynomial (Fin 4) ℂ :=
  MvPolynomial.aeval
    (![(hrX 1 : HrCoord) ⊗ₜ[ℂ] (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℂ),
       (hrX 1 : HrCoord) ⊗ₜ[ℂ] (MvPolynomial.X 1 : MvPolynomial (Fin 4) ℂ),
       (hrX 0 : HrCoord) ⊗ₜ[ℂ] (MvPolynomial.X 2 : MvPolynomial (Fin 4) ℂ),
       (hrX 0 : HrCoord) ⊗ₜ[ℂ] (MvPolynomial.X 3 : MvPolynomial (Fin 4) ℂ)] :
      Fin 4 → HrCoord ⊗[ℂ] MvPolynomial (Fin 4) ℂ)

noncomputable def hrActPoint {R : Type} [CommRing R] [Algebra ℂ R]
    (k : HrGrp.Point R) (y : (leftInvariants HuSub) →ₐ[ℂ] R) : (leftInvariants HuSub) →ₐ[ℂ] R :=
  ((Algebra.TensorProduct.lift k (y.comp huInvEquiv.toAlgHom)
    (fun _ _ => Commute.all _ _)).comp hrPolyCoact).comp huInvEquiv.symm.toAlgHom

lemma hrActPoint_equivariant (i : Fin 4) {R : Type} [CommRing R] [Algebra ℂ R]
    (k : HrGrp.Point R) (y : (leftInvariants HuSub) →ₐ[ℂ] R) :
    hrActPoint k y (huInvEquiv (MvPolynomial.X i)) =
      (if i.val < 2 then k (hrX 1) else k (hrX 0)) * y (huInvEquiv (MvPolynomial.X i)) := by
  have hs : huInvEquiv.symm (huInvEquiv (MvPolynomial.X i)) = MvPolynomial.X i :=
    huInvEquiv.symm_apply_apply _
  fin_cases i <;>
    (change Algebra.TensorProduct.lift k (y.comp huInvEquiv.toAlgHom) (fun _ _ => Commute.all _ _)
       (hrPolyCoact (huInvEquiv.symm (huInvEquiv (MvPolynomial.X _)))) = _
     rw [hs]; simp [hrPolyCoact])

lemma hrActPoint_ext {R : Type} [CommRing R] [Algebra ℂ R]
    (y₁ y₂ : (leftInvariants HuSub) →ₐ[ℂ] R)
    (h : ∀ i : Fin 4, y₁ (huInvEquiv (MvPolynomial.X i)) = y₂ (huInvEquiv (MvPolynomial.X i))) :
    y₁ = y₂ := by
  have heq : y₁.comp huInvEquiv.toAlgHom = y₂.comp huInvEquiv.toAlgHom := MvPolynomial.algHom_ext h
  ext z
  have := AlgHom.congr_fun heq (huInvEquiv.symm z)
  simpa using this

noncomputable def inducedHrAction : SchemeLeftAction HrGrp (affineClosureOver HuSub) where
  act _ k x := algHomToOverSpec (hrActPoint k (overSpecToAlgHom x))
  one_act S x := by
    apply overSpecToAlgHom_injective
    rw [overSpecToAlgHom_algHomToOverSpec]
    refine hrActPoint_ext _ _ fun i => ?_
    rw [hrActPoint_equivariant]
    have h0 : HrGrp.onePoint (overAlg S) (hrX 0) = 1 := by
      rw [onePoint_apply, hr_counit 0, map_one]
    have h1 : HrGrp.onePoint (overAlg S) (hrX 1) = 1 := by
      rw [onePoint_apply, hr_counit 1, map_one]
    split_ifs <;> simp [h0, h1]
  mul_act S k₁ k₂ x := by
    apply overSpecToAlgHom_injective
    rw [overSpecToAlgHom_algHomToOverSpec, overSpecToAlgHom_algHomToOverSpec,
      overSpecToAlgHom_algHomToOverSpec]
    refine hrActPoint_ext _ _ fun i => ?_
    rw [hrActPoint_equivariant, hrActPoint_equivariant, hrActPoint_equivariant]
    have hm0 : HrGrp.mulPoint k₁ k₂ (hrX 0) = k₁ (hrX 0) * k₂ (hrX 0) := by
      rw [mulPoint_apply, hr_comul 0]; rfl
    have hm1 : HrGrp.mulPoint k₁ k₂ (hrX 1) = k₁ (hrX 1) * k₂ (hrX 1) := by
      rw [mulPoint_apply, hr_comul 1]; rfl
    fin_cases i <;> simp [hm0, hm1, mul_assoc]
  natural u k x := by
    apply overSpecToAlgHom_injective
    have hux := overSpecToAlgHom_comp_left u x
    refine (overSpecToAlgHom_comp_left u _).trans
      ((congrArg (overAlgMap u).comp (overSpecToAlgHom_algHomToOverSpec _)).trans
        (Eq.trans ?_ ((overSpecToAlgHom_algHomToOverSpec _).trans
          (congrArg (hrActPoint ((overAlgMap u).comp k)) hux)).symm))
    refine hrActPoint_ext _ _ fun i => ?_
    change overAlgMap u (hrActPoint k (overSpecToAlgHom x) _) = _
    rw [hrActPoint_equivariant, hrActPoint_equivariant, map_mul]
    split_ifs <;> rfl

lemma isInduced_inducedHrAction : IsInducedLeftAction HrSub HuSub inducedHrAction := by
  refine ⟨mkLeftMulAction HrSub, isLeftMulAction_mk HrSub, fun S k x => ?_⟩
  apply overSpecToAlgHom_injective
  refine (overSpecToAlgHom_comp_map (leftInvariants HuSub).val _).trans
    ((congrArg (fun q => q.comp (leftInvariants HuSub).val)
      (overSpecToAlgHom_algHomToOverSpec _)).trans
      (Eq.trans ?_ ((overSpecToAlgHom_algHomToOverSpec _).trans
        (congrArg (hrActPoint k) (overSpecToAlgHom_comp_map (leftInvariants HuSub).val x))).symm))
  have hHrinc : ∀ j : Fin 8, HrSub.incl (overAlg S) k (gX j) = k (hrResVec j) :=
    fun j => congrArg k (hrSub_res j)
  have hcd : ∀ j : Fin 4, (huInvEquiv (MvPolynomial.X j) : GCoord) =
      (![gX 2, gX 3, gX 6, gX 7] : Fin 4 → GCoord) j := MvPolynomial.aeval_X _
  refine hrActPoint_ext _ _ fun i => ?_
  refine Eq.trans ?_
    (hrActPoint_equivariant i (R := overAlg S) k
      ((overSpecToAlgHom x).comp (leftInvariants HuSub).val)).symm
  change Ggrp.mulPoint (HrSub.incl (overAlg S) k) (overSpecToAlgHom x)
      ((huInvEquiv (MvPolynomial.X i) : GCoord)) =
    (if i.val < 2 then k (hrX 1) else k (hrX 0)) *
      overSpecToAlgHom x ((huInvEquiv (MvPolynomial.X i) : GCoord))
  rw [hcd i]
  fin_cases i <;>
    (simp only [Fin.mk_zero, Fin.reduceFinMk, Matrix.cons_val]
     rw [mulPoint_apply, g_comul]
     simp [gComulVec, hHrinc, hrResVec])

lemma not_isQuotientStackAffine :
    ¬ IsQuotientStackAffine HrGrp (affineClosureOver HuSub) inducedHrAction := by
  rintro ⟨Y, _, e, _⟩
  let T₀ : Over specC := Over.mk (𝟙 specC)
  let selfSub : ClosedSubgroup HrGrp :=
    { grp := HrGrp, res := BialgHom.id ℂ HrGrp.Coord, res_surjective := Function.surjective_id }
  let actP : SchemeLeftAction HrGrp HrGrp.over := mkLeftMulAction selfSub
  let p : HrGrp.over ⟶ T₀ := Over.homMk HrGrp.over.hom (Category.comp_id _)
  -- Verify `p : HrGrp.over ⟶ Spec ℂ` is an fppf `HrGrp`-torsor
  have hp_flat : Flat p.left := by
    change Flat (Spec.map (CommRingCat.ofHom (algebraMap ℂ HrCoord)))
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    change (algebraMap ℂ HrCoord).Flat
    have ha : (algebraMap ℂ HrCoord).toAlgebra = (inferInstance : Algebra ℂ HrCoord) :=
      Algebra.algebra_ext _ _ fun _ => rfl
    unfold RingHom.Flat; rw [ha]; infer_instance
  have hp_lfp : LocallyOfFinitePresentation p.left := by
    change LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom (algebraMap ℂ HrCoord)))
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)]
    exact RingHom.finitePresentation_algebraMap.mpr
      (Algebra.FinitePresentation.of_finiteType.mp inferInstance)
  have hp_surj : Surjective p.left := ⟨fun z => by
    let sec : specC ⟶ HrGrp.scheme :=
      Spec.map (CommRingCat.ofHom (Bialgebra.counitAlgHom ℂ HrGrp.Coord).toRingHom)
    have hsec : sec ≫ p.left = 𝟙 specC := by
      change Spec.map _ ≫ Spec.map _ = 𝟙 specC
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      have : (Bialgebra.counitAlgHom ℂ HrGrp.Coord).toRingHom.comp (algebraMap ℂ HrCoord) =
          RingHom.id ℂ := RingHom.ext fun c => (Bialgebra.counitAlgHom ℂ HrGrp.Coord).commutes c
      rw [this, CommRingCat.ofHom_id, Spec.map_id]; rfl
    exact ⟨sec.base z, by change (sec ≫ p.left).base z = z; rw [hsec]; rfl⟩⟩
  have hp_inv : ∀ (S : Over specC) (k : HrGrp.Point (overAlg S)) (x : S ⟶ HrGrp.over),
      actP.act S k x ≫ p = x ≫ p := fun S k x =>
    Over.OverMorphism.ext ((Over.w (actP.act S k x)).trans (Over.w x).symm)
  have hp_shear : ∀ S : Over specC,
      Function.Bijective (fun kx : HrGrp.Point (overAlg S) × (S ⟶ HrGrp.over) =>
        (⟨(actP.act S kx.1 kx.2, kx.2), hp_inv S kx.1 kx.2⟩ :
          {xx : (S ⟶ HrGrp.over) × (S ⟶ HrGrp.over) // xx.1 ≫ p = xx.2 ≫ p})) := fun S => by
    constructor
    · rintro ⟨k₁, x₁⟩ ⟨k₂, x₂⟩ heq
      have hx : x₁ = x₂ := congrArg (fun z => z.1.2) heq
      subst hx
      have hm : HrGrp.mulPoint k₁ (overSpecToAlgHom x₁) =
          HrGrp.mulPoint k₂ (overSpecToAlgHom x₁) := by
        have := congrArg (fun z => overSpecToAlgHom z.1.1) heq
        have h1 : overSpecToAlgHom (actP.act S k₁ x₁) = HrGrp.mulPoint k₁ (overSpecToAlgHom x₁) :=
          overSpecToAlgHom_algHomToOverSpec _
        have h2 : overSpecToAlgHom (actP.act S k₂ x₁) = HrGrp.mulPoint k₂ (overSpecToAlgHom x₁) :=
          overSpecToAlgHom_algHomToOverSpec _
        exact h1.symm.trans (this.trans h2)
      have hk := congrArg (fun g => HrGrp.mulPoint g (invPoint HrGrp (overSpecToAlgHom x₁))) hm
      simp only [mulPoint_assoc, mulPoint_invPoint, mulPoint_onePoint] at hk
      exact Prod.ext hk rfl
    · rintro ⟨⟨x₁, x₂⟩, _⟩
      let k := HrGrp.mulPoint (overSpecToAlgHom x₁) (invPoint HrGrp (overSpecToAlgHom x₂))
      refine ⟨(k, x₂), Subtype.ext (Prod.ext ?_ rfl)⟩
      apply overSpecToAlgHom_injective
      rw [show overSpecToAlgHom (actP.act S k x₂) = HrGrp.mulPoint k (overSpecToAlgHom x₂) from
        overSpecToAlgHom_algHomToOverSpec _]
      simp only [k, mulPoint_assoc, invPoint_mulPoint, mulPoint_onePoint]
  -- Constant morphism `f : HrGrp.over ⟶ Spec(ℂ[G]^{H_u})` to the fixed origin `0 ∈ 𝔸⁴(ℂ)`
  let zeroHom : (leftInvariants HuSub) →ₐ[ℂ] HrGrp.Coord :=
    (MvPolynomial.aeval (0 : Fin 4 → HrGrp.Coord)).comp huInvEquiv.symm.toAlgHom
  let f : HrGrp.over ⟶ affineClosureOver HuSub := overSpecMap zeroHom
  have hf_eq : IsEquivariant actP inducedHrAction f := fun S k x => by
    apply overSpecToAlgHom_injective
    have hcm1 := overSpecToAlgHom_comp_map zeroHom (actP.act S k x)
    have hcm2 := overSpecToAlgHom_comp_map zeroHom x
    refine hcm1.trans (Eq.trans ?_
      ((overSpecToAlgHom_algHomToOverSpec _).trans (congrArg (hrActPoint k) hcm2)).symm)
    refine hrActPoint_ext _ _ fun i => ?_
    rw [hrActPoint_equivariant]
    have hz : zeroHom (huInvEquiv (MvPolynomial.X i)) = 0 := by
      simp [zeroHom]
    simp [hz]
  let E₀ : QuotientStackFiber HrGrp (affineClosureOver HuSub) inducedHrAction T₀ :=
    { P := HrGrp.over
      actP := actP
      p := p
      torsor := ⟨hp_flat, hp_lfp, hp_surj, hp_inv, hp_shear⟩
      f := f
      equivariant := hf_eq }
  -- Nontrivial involutive automorphism `φ : E₀ ⟶ E₀` induced by `t ↦ -t, t' ↦ -t'`
  let negAlg : HrGrp.Coord →ₐ[ℂ] HrGrp.Coord :=
    quotLift hrIdeal ![-hrX 0, -hrX 1] (lift_rel_le _ _ (by
      rintro _ rfl; exact aeval_unit_rel ![-hrX 0, -hrX 1] 0 1 (by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        exact (neg_mul_neg (hrX 0) (hrX 1)).trans hr_mul)))
  have hneg_inv : negAlg.comp negAlg = AlgHom.id ℂ HrGrp.Coord :=
    AlgHom.ext <| quot_algHom_ext hrMk Ideal.Quotient.mk_surjective _ _ fun i => by
      fin_cases i
      · have hn0 : negAlg (hrX 0) = -hrX 0 := MvPolynomial.aeval_X _ 0
        change negAlg (negAlg (hrX 0)) = hrX 0; rw [hn0, map_neg, hn0, neg_neg]
      · have hn1 : negAlg (hrX 1) = -hrX 1 := MvPolynomial.aeval_X _ 1
        change negAlg (negAlg (hrX 1)) = hrX 1; rw [hn1, map_neg, hn1, neg_neg]
  let φHom : HrGrp.over ⟶ HrGrp.over := overSpecMap negAlg
  have hφ_sq : φHom ≫ φHom = 𝟙 HrGrp.over := by
    apply Over.OverMorphism.ext
    change Spec.map _ ≫ Spec.map _ = 𝟙 HrGrp.scheme
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have : negAlg.toRingHom.comp negAlg.toRingHom = RingHom.id HrCoord :=
      RingHom.ext fun q => AlgHom.congr_fun hneg_inv q
    rw [this, CommRingCat.ofHom_id, Spec.map_id]; rfl
  have hφ_iso : IsIso φHom := ⟨⟨φHom, hφ_sq, hφ_sq⟩⟩
  have hφ_p : φHom ≫ p = p := Over.OverMorphism.ext (Over.w φHom)
  have hφ_eq : IsEquivariant actP actP φHom := fun S k x => by
    apply overSpecToAlgHom_injective
    have hact : overSpecToAlgHom (actP.act S k x) = HrGrp.mulPoint k (overSpecToAlgHom x) :=
      overSpecToAlgHom_algHomToOverSpec _
    have hcm1 := overSpecToAlgHom_comp_map negAlg (actP.act S k x)
    have hcm2 := overSpecToAlgHom_comp_map negAlg x
    refine hcm1.trans ((congrArg (fun q => q.comp negAlg) hact).trans (Eq.trans ?_
      ((overSpecToAlgHom_algHomToOverSpec _).trans
        (congrArg (HrGrp.mulPoint (selfSub.incl (overAlg S) k)) hcm2)).symm))
    have hn0 : negAlg (hrX 0) = -hrX 0 := MvPolynomial.aeval_X _ 0
    have hn1 : negAlg (hrX 1) = -hrX 1 := MvPolynomial.aeval_X _ 1
    have hm : ∀ (q : HrGrp.Point (overAlg S)) (j : Fin 2),
        HrGrp.mulPoint k q (hrX j) = k (hrX j) * q (hrX j) := fun q j => by
      rw [mulPoint_apply, hr_comul j]; fin_cases j <;> rfl
    refine AlgHom.ext <| quot_algHom_ext hrMk Ideal.Quotient.mk_surjective _ _ fun i => ?_
    have hgen : ∀ (q : HrGrp.Point (overAlg S)) (j : Fin 2),
        HrGrp.mulPoint k q (negAlg (hrX j)) = HrGrp.mulPoint k (q.comp negAlg) (hrX j) :=
      fun q j => by
        fin_cases j
        · change HrGrp.mulPoint k q (negAlg (hrX 0)) = HrGrp.mulPoint k (q.comp negAlg) (hrX 0)
          rw [hn0, map_neg, hm, hm, AlgHom.comp_apply, hn0, map_neg, mul_neg]
        · change HrGrp.mulPoint k q (negAlg (hrX 1)) = HrGrp.mulPoint k (q.comp negAlg) (hrX 1)
          rw [hn1, map_neg, hm, hm, AlgHom.comp_apply, hn1, map_neg, mul_neg]
    exact hgen (overSpecToAlgHom x) i
  have hφ_f : φHom ≫ f = f := by
    apply Over.OverMorphism.ext
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2; ext z
    change negAlg (zeroHom z) = zeroHom z
    have hcomp : negAlg.comp (MvPolynomial.aeval (0 : Fin 4 → HrGrp.Coord)) =
        MvPolynomial.aeval (0 : Fin 4 → HrGrp.Coord) :=
      MvPolynomial.algHom_ext fun _ => by simp
    exact AlgHom.congr_fun hcomp (huInvEquiv.symm z)
  let φ : E₀ ⟶ E₀ := ⟨φHom, hφ_iso, hφ_p, hφ_eq, hφ_f⟩
  have hφ_ne : φ ≠ 𝟙 E₀ := fun heq => by
    have hhom : φHom = 𝟙 HrGrp.over := congrArg Subtype.val heq
    have halg := congrArg (fun u : HrGrp.over ⟶ HrGrp.over =>
      overSpecToAlgHom u (hrX 0)) hhom
    have hlhs : overSpecToAlgHom φHom (hrX 0) =
        (Scheme.ΓSpecIso (CommRingCat.of HrCoord)).inv (-hrX 0) := by
      have hcm := AlgHom.congr_fun (overSpecToAlgHom_comp_map negAlg (𝟙 (overSpec HrCoord))) (hrX 0)
      have hid : φHom = 𝟙 (overSpec HrCoord) ≫ overSpecMap negAlg := (Category.id_comp _).symm
      exact (congrArg (fun u => overSpecToAlgHom u (hrX 0)) hid).trans
        (hcm.trans (congrArg (overSpecToAlgHom (𝟙 HrGrp.over))
          (MvPolynomial.aeval_X ![-hrX 0, -hrX 1] 0 : negAlg (hrX 0) = -hrX 0)))
    have hrhs : overSpecToAlgHom (𝟙 HrGrp.over) (hrX 0) =
        (Scheme.ΓSpecIso (CommRingCat.of HrCoord)).inv (hrX 0) := rfl
    rw [hlhs, hrhs] at halg
    have hhr : -hrX 0 = hrX 0 :=
      ((ConcreteCategory.isIso_iff_bijective
        (Scheme.ΓSpecIso (CommRingCat.of HrCoord)).inv).mp inferInstance).1 halg
    have hc := congrArg (Bialgebra.counitAlgHom ℂ HrGrp.Coord) hhr
    rw [map_neg] at hc
    have hc1 : Bialgebra.counitAlgHom ℂ HrGrp.Coord (hrX 0) = 1 := hr_counit 0
    rw [hc1] at hc
    norm_num at hc
  have hsub : (e T₀).functor.map φ = (e T₀).functor.map (𝟙 E₀) := Subsingleton.elim _ _
  exact hφ_ne ((e T₀).functor.map_injective hsub)

end MO442763Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_442763.main) := fun h =>
  MO442763Proof.not_isQuotientStackAffine
    (h MO442763Proof.Ggrp MO442763Proof.HSub MO442763Proof.HrSub MO442763Proof.HuSub
      MO442763Proof.inducedHrAction
      MO442763Proof.g_isReductive
      MO442763Proof.hr_isReductive
      MO442763Proof.hu_isUnipotent
      MO442763Proof.h_isSemidirect
      MO442763Proof.h_isQuotientOpen
      MO442763Proof.h_isSpherical
      MO442763Proof.isInduced_inducedHrAction)
