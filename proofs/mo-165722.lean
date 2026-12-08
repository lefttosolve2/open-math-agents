import OMAStatements.S_mo_165722
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.CategoryTheory.Yoneda
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.MvPolynomial.Homogeneous

namespace MO165722Disproof

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open OMA.S_mo_165722

universe u

/-! ### Part 1: General categorical and sheaf-of-modules lemmas -/

lemma isFpInjective_of_injective {X : Scheme.{u}} (E : Qcoh X) (hE : Injective E) :
    IsFpInjective E := by
  intro B C f g hses
  refine ⟨hses, ?_⟩
  rcases hses with ⟨hfg, hse⟩
  have hmf : Mono f.hom := hse.mono_f
  have : Epi g.hom := hse.epi_g
  have hmf' : Mono f := (ObjectProperty.ι _).mono_of_mono_map hmf
  let r : B ⟶ E := @Injective.factorThru _ _ E E B hE (𝟙 E) f hmf'
  have hfr : f ≫ r = 𝟙 E := @Injective.comp_factorThru _ _ E E B hE (𝟙 E) f hmf'
  have hfr' : f.hom ≫ r.hom = 𝟙 E.obj := congrArg InducedCategory.Hom.hom hfr
  have hkill : f.hom ≫ (𝟙 B.obj - r.hom ≫ f.hom) = 0 := by
    rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hfr', Category.id_comp, sub_self]
  let s0 : C.obj ⟶ B.obj := hse.gIsCokernel.desc (CokernelCofork.ofπ _ hkill)
  have hgs0 : g.hom ≫ s0 = 𝟙 B.obj - r.hom ≫ f.hom :=
    hse.gIsCokernel.fac (CokernelCofork.ofπ _ hkill) WalkingParallelPair.one
  have hs0g : s0 ≫ g.hom = 𝟙 C.obj := by
    rw [← cancel_epi g.hom, ← Category.assoc, hgs0, Preadditive.sub_comp, Category.id_comp,
      Category.assoc, hfg, comp_zero, sub_zero, Category.comp_id]
  let s : C ⟶ B := ObjectProperty.homMk s0
  have hsg : s ≫ g = 𝟙 C := ObjectProperty.hom_ext _ hs0g
  intro P _
  refine ⟨?_, ?_, ?_⟩
  · intro α₁ α₂ hα
    have := congrArg (· ≫ r) hα
    simpa [Category.assoc, hfr] using this
  · intro β
    constructor
    · intro hβ
      let α0 : P.obj ⟶ E.obj :=
        hse.fIsKernel.lift (KernelFork.ofι β.hom (congrArg InducedCategory.Hom.hom hβ))
      have hα0 : α0 ≫ f.hom = β.hom :=
        hse.fIsKernel.fac (KernelFork.ofι β.hom (congrArg InducedCategory.Hom.hom hβ))
          WalkingParallelPair.zero
      exact ⟨ObjectProperty.homMk α0, ObjectProperty.hom_ext _ hα0⟩
    · rintro ⟨α, rfl⟩
      exact ObjectProperty.hom_ext _ (by simp [hfg])
  · intro γ
    exact ⟨γ ≫ s, (Category.assoc γ s g).trans ((congrArg (γ ≫ ·) hsg).trans (Category.comp_id γ))⟩

lemma unit_isFinitePresentation (X : Scheme.{u}) :
    (SheafOfModules.unit X.ringCatSheaf).IsFinitePresentation := by
  let g : SheafOfModules.free (R := X.ringCatSheaf) PUnit.{u + 1} ⟶
      SheafOfModules.unit X.ringCatSheaf :=
    (SheafOfModules.unit X.ringCatSheaf).freeHomEquiv.symm (fun _ =>
      (SheafOfModules.unit X.ringCatSheaf).unitHomEquiv (𝟙 (SheafOfModules.unit X.ringCatSheaf)))
  let ginv : SheafOfModules.unit X.ringCatSheaf ⟶
      SheafOfModules.free (R := X.ringCatSheaf) PUnit.{u + 1} :=
    SheafOfModules.ιFree PUnit.unit
  have h1 : ginv ≫ g = 𝟙 _ := by
    apply (SheafOfModules.unit X.ringCatSheaf).unitHomEquiv.injective
    simpa [g, ginv] using
      (SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply
        (M := SheafOfModules.unit X.ringCatSheaf) (f := g) PUnit.unit).symm
  have h2 : g ≫ ginv = 𝟙 _ := by
    apply (SheafOfModules.free (R := X.ringCatSheaf) PUnit.{u + 1}).freeHomEquiv.injective
    funext u
    cases u
    apply (SheafOfModules.free (R := X.ringCatSheaf) PUnit.{u + 1}).unitHomEquiv.symm.injective
    have hl : (SheafOfModules.free (R := X.ringCatSheaf) PUnit.{u + 1}).unitHomEquiv.symm
        ((SheafOfModules.free (R := X.ringCatSheaf) PUnit.{u + 1}).freeHomEquiv
          (g ≫ ginv) PUnit.unit) = ginv ≫ g ≫ ginv :=
      SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply
        (M := SheafOfModules.free (R := X.ringCatSheaf) PUnit.{u + 1})
        (f := g ≫ ginv) PUnit.unit
    have hr : (SheafOfModules.free (R := X.ringCatSheaf) PUnit.{u + 1}).unitHomEquiv.symm
        ((SheafOfModules.free (R := X.ringCatSheaf) PUnit.{u + 1}).freeHomEquiv
          (𝟙 _) PUnit.unit) = ginv ≫ 𝟙 _ :=
      SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply
        (M := SheafOfModules.free (R := X.ringCatSheaf) PUnit.{u + 1})
        (f := 𝟙 _) PUnit.unit
    rw [hl, hr, ← Category.assoc, h1, Category.id_comp, Category.comp_id]
  let f : SheafOfModules.free (R := X.ringCatSheaf) PEmpty.{u + 1} ⟶
      SheafOfModules.free (R := X.ringCatSheaf) PUnit.{u + 1} := 0
  have hcolim : IsColimit (CokernelCofork.ofπ g (zero_comp : f ≫ g = 0)) :=
    Cofork.IsColimit.mk _ (fun s => ginv ≫ s.π)
      (fun s => (Category.assoc g ginv s.π).symm.trans
        ((congrArg (· ≫ s.π) h2).trans (Category.id_comp s.π)))
      (fun s m hm => by
        rw [← hm]
        exact ((Category.assoc ginv g m).symm.trans
          ((congrArg (· ≫ m) h1).trans (Category.id_comp m))).symm)
  let pres : (SheafOfModules.unit X.ringCatSheaf).Presentation :=
    SheafOfModules.presentationOfIsCokernelFree f g zero_comp hcolim
  have : pres.IsFinite :=
    { isFiniteType_generators := ⟨show Finite PUnit.{u + 1} from inferInstance⟩
      isFiniteType_relations := ⟨show Finite PEmpty.{u + 1} from inferInstance⟩ }
  exact { exists_quasicoherentData :=
    ⟨pres.quasicoherentData,
      { isFinite_presentation := fun _ =>
          { isFiniteType_generators := ⟨show Finite PUnit.{u + 1} from inferInstance⟩
            isFiniteType_relations := ⟨show Finite PEmpty.{u + 1} from inferInstance⟩ } }⟩ }

noncomputable def unitQcoh (X : Scheme.{u}) : Qcoh X :=
  have := unit_isFinitePresentation X
  ⟨SheafOfModules.unit X.ringCatSheaf, inferInstance⟩

lemma unitQcoh_isInternalHom (X : Scheme.{u}) (E : Qcoh X) :
    IsInternalHomQcoh (unitQcoh X) E E := by
  let R₀ : (Opens X)ᵒᵖ ⥤ RingCat.{u} := X.presheaf ⋙ forget₂ CommRingCat RingCat
  let shAdj := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)
  let tr : PresheafOfModules.{u} R₀ ⥤ PresheafOfModules.{u} R₀ :=
    MonoidalCategory.tensorRight (C := PresheafOfModules.{u} R₀) (unitQcoh X).obj.val
  let ru (G : Qcoh X) : tr.obj G.obj.val ≅ G.obj.val :=
    MonoidalCategory.rightUnitor (C := PresheafOfModules.{u} R₀) G.obj.val
  let eqv (G : Qcoh X) : (G ⟶ E) ≃
      ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj (tr.obj G.obj.val) ⟶
        E.obj) :=
    { toFun := fun φ =>
        (shAdj.homEquiv (tr.obj G.obj.val) E.obj).symm ((ru G).hom ≫ φ.hom.val)
      invFun := fun ψ =>
        ObjectProperty.homMk ((SheafOfModules.fullyFaithfulForget X.ringCatSheaf).preimage
          ((ru G).inv ≫ (shAdj.homEquiv (tr.obj G.obj.val) E.obj) ψ))
      left_inv := fun φ => by
        apply ObjectProperty.hom_ext
        apply (SheafOfModules.forget X.ringCatSheaf).map_injective
        change (ru G).inv ≫
          (shAdj.homEquiv (tr.obj G.obj.val) E.obj)
            ((shAdj.homEquiv (tr.obj G.obj.val) E.obj).symm ((ru G).hom ≫ φ.hom.val)) = φ.hom.val
        exact (congrArg ((ru G).inv ≫ ·) ((shAdj.homEquiv _ _).apply_symm_apply _)).trans
          ((ru G).inv_hom_id_assoc φ.hom.val)
      right_inv := fun ψ => by
        apply (shAdj.homEquiv (tr.obj G.obj.val) E.obj).injective
        rw [Equiv.apply_symm_apply]
        exact (ru G).hom_inv_id_assoc ((shAdj.homEquiv (tr.obj G.obj.val) E.obj) ψ) }
  refine ⟨NatIso.ofComponents (fun G => Equiv.toIso (eqv G.unop)) ?_⟩
  intro G₁ G₂ θ
  ext φ
  dsimp [eqv, tensorRightQcoh]
  apply (shAdj.homEquiv (tr.obj G₂.unop.obj.val) E.obj).injective
  have hl : (shAdj.homEquiv (tr.obj G₂.unop.obj.val) E.obj)
      ((shAdj.homEquiv (tr.obj G₂.unop.obj.val) E.obj).symm
        ((ru G₂.unop).hom ≫ (θ.unop ≫ φ).hom.val)) =
      (ru G₂.unop).hom ≫ θ.unop.hom.val ≫ φ.hom.val :=
    (shAdj.homEquiv (tr.obj G₂.unop.obj.val) E.obj).apply_symm_apply _
  have hr : (shAdj.homEquiv (tr.obj G₂.unop.obj.val) E.obj)
      ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map (tr.map θ.unop.hom.val) ≫
        (shAdj.homEquiv (tr.obj G₁.unop.obj.val) E.obj).symm ((ru G₁.unop).hom ≫ φ.hom.val)) =
      tr.map θ.unop.hom.val ≫ (ru G₁.unop).hom ≫ φ.hom.val := by
    have hn := shAdj.homEquiv_naturality_left (tr.map θ.unop.hom.val)
      ((shAdj.homEquiv (tr.obj G₁.unop.obj.val) E.obj).symm ((ru G₁.unop).hom ≫ φ.hom.val))
    exact hn.trans (congrArg (tr.map θ.unop.hom.val ≫ ·)
      ((shAdj.homEquiv (tr.obj G₁.unop.obj.val) E.obj).apply_symm_apply _))
  refine hl.trans (Eq.trans ?_ hr.symm)
  let a : tr.obj G₂.unop.obj.val ⟶ G₂.unop.obj.val := (ru G₂.unop).hom
  let b : G₂.unop.obj.val ⟶ G₁.unop.obj.val := θ.unop.hom.val
  let c : G₁.unop.obj.val ⟶ E.obj.val := φ.hom.val
  have hru : tr.map b ≫ (ru G₁.unop).hom = a ≫ b :=
    MonoidalCategory.rightUnitor_naturality (C := PresheafOfModules.{u} R₀) b
  exact (Category.assoc a b c).symm.trans ((congrArg (· ≫ c) hru.symm).trans
    (Category.assoc (tr.map b) (ru G₁.unop).hom c))

/-! ### Part 2: Coinduced injective cogenerator over an algebra over a field -/

section Coind

variable (K : Type u) [Field K] (R : Type u) [CommRing R] [Algebra K R]

structure CoindCarrier : Type u where
  fn : R →ₗ[K] K

lemma CoindCarrier.ext {a b : CoindCarrier K R} (h : ∀ x, a.fn x = b.fn x) : a = b := by
  cases a; cases b; exact congrArg CoindCarrier.mk (LinearMap.ext h)

noncomputable instance coindAddCommGroup : AddCommGroup (CoindCarrier K R) where
  zero := ⟨0⟩
  add a b := ⟨a.fn + b.fn⟩
  neg a := ⟨-a.fn⟩
  sub a b := ⟨a.fn - b.fn⟩
  nsmul n a := ⟨n • a.fn⟩
  zsmul n a := ⟨n • a.fn⟩
  add_assoc _ _ _ := CoindCarrier.ext K R fun _ => add_assoc _ _ _
  zero_add _ := CoindCarrier.ext K R fun _ => zero_add _
  add_zero _ := CoindCarrier.ext K R fun _ => add_zero _
  add_comm _ _ := CoindCarrier.ext K R fun _ => add_comm _ _
  neg_add_cancel _ := CoindCarrier.ext K R fun _ => neg_add_cancel _
  sub_eq_add_neg _ _ := CoindCarrier.ext K R fun _ => sub_eq_add_neg _ _
  nsmul_zero _ := CoindCarrier.ext K R fun _ => zero_nsmul _
  nsmul_succ n _ := CoindCarrier.ext K R fun _ => succ_nsmul _ n
  zsmul_zero' _ := CoindCarrier.ext K R fun _ => zero_zsmul _
  zsmul_succ' n _ := CoindCarrier.ext K R fun _ => SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n _ := CoindCarrier.ext K R fun _ => SubNegMonoid.zsmul_neg' n _

noncomputable instance coindModule : Module R (CoindCarrier K R) where
  smul r φ := ⟨{
    toFun := fun x => φ.fn (r * x)
    map_add' := fun x y => by rw [mul_add, map_add]
    map_smul' := fun c x => by rw [mul_smul_comm, φ.fn.map_smul]; rfl }⟩
  one_smul _ := CoindCarrier.ext K R fun x => congrArg _ (one_mul x)
  mul_smul r s φ := CoindCarrier.ext K R fun x => by
    change φ.fn ((r * s) * x) = φ.fn (s * (r * x))
    rw [mul_comm r s, mul_assoc]
  smul_zero _ := CoindCarrier.ext K R fun _ => rfl
  smul_add _ _ _ := CoindCarrier.ext K R fun _ => rfl
  add_smul r s φ := CoindCarrier.ext K R fun x => by
    change φ.fn ((r + s) * x) = φ.fn (r * x) + φ.fn (s * x)
    rw [add_mul, map_add]
  zero_smul φ := CoindCarrier.ext K R fun x => by
    change φ.fn (0 * x) = 0
    rw [zero_mul, map_zero]

noncomputable def coindMod : ModuleCat.{u} (CommRingCat.of R) :=
  ModuleCat.of (CommRingCat.of R) (CoindCarrier K R)

noncomputable def mkCoindHom {M : Type u} [AddCommGroup M] [Module R M]
    (lam : M →+ K) (hlam : ∀ (c : K) (m : M), lam (algebraMap K R c • m) = c • lam m) :
    M →ₗ[R] CoindCarrier K R where
  toFun m := ⟨{
    toFun := fun r => lam (r • m)
    map_add' := fun r₁ r₂ => by rw [add_smul, map_add]
    map_smul' := fun c r => by
      change lam ((c • r) • m) = c • lam (r • m)
      rw [Algebra.smul_def, mul_smul, hlam] }⟩
  map_add' m₁ m₂ := CoindCarrier.ext K R fun r => by
    change lam (r • (m₁ + m₂)) = lam (r • m₁) + lam (r • m₂)
    rw [smul_add, map_add]
  map_smul' s m := CoindCarrier.ext K R fun r => by
    change lam (r • (s • m)) = lam ((s * r) • m)
    rw [mul_comm, mul_smul]

lemma coindMod_injective : Injective (coindMod K R) := by
  refine ⟨fun {M N} g f hf => ?_⟩
  have hfinj : Function.Injective f.hom := (ModuleCat.mono_iff_injective f).mp hf
  let _ : Module K M := Module.compHom M (algebraMap K R)
  let _ : Module K N := Module.compHom N (algebraMap K R)
  let fK : M →ₗ[K] N :=
    { toFun := f.hom
      map_add' := map_add f.hom
      map_smul' := fun c m => f.hom.map_smul (algebraMap K R c) m }
  obtain ⟨ret, hret⟩ := fK.exists_leftInverse_of_injective
    (by rw [LinearMap.ker_eq_bot]; exact hfinj)
  let gK : M →ₗ[K] K :=
    { toFun := fun m => (g.hom m).fn 1
      map_add' := fun m₁ m₂ => by rw [map_add]; rfl
      map_smul' := fun c m => by
        change (g.hom (algebraMap K R c • m)).fn 1 = c • (g.hom m).fn 1
        rw [g.hom.map_smul]
        change (g.hom m).fn (algebraMap K R c * 1) = _
        rw [mul_one, Algebra.algebraMap_eq_smul_one, map_smul] }
  let lam : N →ₗ[K] K := gK.comp ret
  refine ⟨ModuleCat.ofHom (mkCoindHom K R lam.toAddMonoidHom (fun c n => lam.map_smul c n)), ?_⟩
  ext m
  refine CoindCarrier.ext K R fun r => ?_
  change gK (ret (r • f.hom m)) = (g.hom m).fn r
  rw [← f.hom.map_smul]
  exact (congrArg gK (LinearMap.congr_fun hret (r • m))).trans (by
    change (g.hom (r • m)).fn 1 = (g.hom m).fn r
    rw [g.hom.map_smul]
    change (g.hom m).fn (r * 1) = (g.hom m).fn r
    rw [mul_one])

lemma coindMod_cogenerates (M : ModuleCat.{u} (CommRingCat.of R)) (hM : ¬ IsZero M) :
    ∃ ψ : M ⟶ coindMod K R, ψ ≠ 0 := by
  have hne : ∃ m : M, m ≠ 0 := by
    by_contra hall
    apply hM
    rw [IsZero.iff_id_eq_zero]
    ext m
    exact not_not.mp fun hm => hall ⟨m, hm⟩
  rcases hne with ⟨m₀, hm₀⟩
  let _ : Module K M := Module.compHom M (algebraMap K R)
  let lineMap0 : K →ₗ[K] M :=
    { toFun := fun c => algebraMap K R c • m₀
      map_add' := fun c₁ c₂ => by rw [map_add, add_smul]
      map_smul' := fun c₁ c₂ => by
        change algebraMap K R (c₁ * c₂) • m₀ = algebraMap K R c₁ • algebraMap K R c₂ • m₀
        rw [map_mul, mul_smul] }
  have hlinj : Function.Injective lineMap0 := fun c₁ c₂ hc => by
    have hsub : algebraMap K R (c₁ - c₂) • m₀ = 0 := by
      rw [map_sub, sub_smul]; exact sub_eq_zero.mpr hc
    by_contra hne'
    have hinv := congrArg (algebraMap K R (c₁ - c₂)⁻¹ • ·) hsub
    rw [smul_zero, ← mul_smul, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hne'),
      map_one, one_smul] at hinv
    exact hm₀ hinv
  obtain ⟨lam, hlam0⟩ := lineMap0.exists_leftInverse_of_injective
    (by rw [LinearMap.ker_eq_bot]; exact hlinj)
  have hlam1 : lam m₀ = 1 := by
    have h := LinearMap.congr_fun hlam0 (1 : K)
    change lam (algebraMap K R 1 • m₀) = 1 at h
    rwa [map_one, one_smul] at h
  refine ⟨ModuleCat.ofHom (mkCoindHom K R lam.toAddMonoidHom (fun c m => lam.map_smul c m)),
    fun h0 => ?_⟩
  have hz : ((ModuleCat.ofHom (mkCoindHom K R lam.toAddMonoidHom
      (fun c m => lam.map_smul c m))).hom m₀).fn 1 = 0 := by rw [h0]; rfl
  change lam ((1 : R) • m₀) = 0 at hz
  rw [one_smul, hlam1] at hz
  exact one_ne_zero hz

end Coind

/-! ### Part 3: Exactness and kernels for `tilde` on affine schemes -/

section AffineTilde

lemma isLocalizedModule_exact {R : Type u} [CommRing R] (S : Submonoid R)
    {M₁ M₂ M₃ : Type u} [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃]
    [Module R M₁] [Module R M₂] [Module R M₃]
    {N₁ N₂ N₃ : Type u} [AddCommGroup N₁] [AddCommGroup N₂] [AddCommGroup N₃]
    [Module R N₁] [Module R N₂] [Module R N₃]
    (l₁ : M₁ →ₗ[R] N₁) (l₂ : M₂ →ₗ[R] N₂) (l₃ : M₃ →ₗ[R] N₃)
    [IsLocalizedModule S l₁] [IsLocalizedModule S l₂] [IsLocalizedModule S l₃]
    (f : M₁ →ₗ[R] M₂) (g : M₂ →ₗ[R] M₃)
    (F : N₁ →+ N₂) (G : N₂ →+ N₃)
    (hF : ∀ x, F (l₁ x) = l₂ (f x)) (hG : ∀ y, G (l₂ y) = l₃ (g y))
    (hFs : ∀ (s : S) (x : N₁), F (s.1 • x) = s.1 • F x)
    (hGs : ∀ (s : S) (y : N₂), G (s.1 • y) = s.1 • G y)
    (hex : Function.Exact f g) : Function.Exact F G := by
  intro y
  obtain ⟨⟨m, s⟩, hms⟩ := IsLocalizedModule.surj S l₂ y
  dsimp at hms
  have hms' : s.1 • y = l₂ m := hms
  constructor
  · intro hy
    have h1 : l₃ (g m) = 0 := by
      rw [← hG m, ← hms', hGs s y, hy, smul_zero]
    obtain ⟨t, ht⟩ := (IsLocalizedModule.eq_zero_iff S l₃).mp h1
    have ht' : g (t.1 • m) = 0 := (g.map_smul t.1 m).trans ht
    obtain ⟨a, ha⟩ := (hex (t.1 • m)).mp ht'
    obtain ⟨x₀, hx₀⟩ := ((Module.End.isUnit_iff _).mp
      (IsLocalizedModule.map_units l₁ (t * s))).2 (l₁ a)
    refine ⟨x₀, ?_⟩
    apply ((Module.End.isUnit_iff _).mp (IsLocalizedModule.map_units l₂ (t * s))).1
    change (t * s).1 • F x₀ = (t * s).1 • y
    have hx₀' : (t * s).1 • x₀ = l₁ a := hx₀
    rw [← hFs (t * s), hx₀', hF a, ha, l₂.map_smul, Submonoid.coe_mul, mul_smul, hms']
  · rintro ⟨x, rfl⟩
    obtain ⟨⟨a, t⟩, hat⟩ := IsLocalizedModule.surj S l₁ x
    have hat' : t.1 • x = l₁ a := hat
    apply ((Module.End.isUnit_iff _).mp (IsLocalizedModule.map_units l₃ t)).1
    change t.1 • G (F x) = t.1 • 0
    rw [← hGs t, ← hFs t, hat', hF a, hG (f a), hex.apply_apply_eq_zero, map_zero, smul_zero]

lemma isLocalizedModule_injective {R : Type u} [CommRing R] (S : Submonoid R)
    {M₁ M₂ : Type u} [AddCommGroup M₁] [AddCommGroup M₂] [Module R M₁] [Module R M₂]
    {N₁ N₂ : Type u} [AddCommGroup N₁] [AddCommGroup N₂] [Module R N₁] [Module R N₂]
    (l₁ : M₁ →ₗ[R] N₁) (l₂ : M₂ →ₗ[R] N₂)
    [IsLocalizedModule S l₁] [IsLocalizedModule S l₂]
    (f : M₁ →ₗ[R] M₂) (F : N₁ →+ N₂)
    (hF : ∀ x, F (l₁ x) = l₂ (f x))
    (hFs : ∀ (s : S) (x : N₁), F (s.1 • x) = s.1 • F x)
    (hinj : Function.Injective f) : Function.Injective F := by
  rw [← AddMonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro x hx
  change F x = 0 at hx
  obtain ⟨⟨a, s⟩, has⟩ := IsLocalizedModule.surj S l₁ x
  have has' : s.1 • x = l₁ a := has
  have h1 : l₂ (f a) = 0 := by rw [← hF a, ← has', hFs s x, hx, smul_zero]
  obtain ⟨t, ht⟩ := (IsLocalizedModule.eq_zero_iff S l₂).mp h1
  have ht' : f (t.1 • a) = 0 := (f.map_smul t.1 a).trans ht
  have hta : t.1 • a = 0 := hinj (ht'.trans (map_zero f).symm)
  have h2 : l₁ a = 0 := (IsLocalizedModule.eq_zero_iff S l₁).mpr ⟨t, hta⟩
  apply ((Module.End.isUnit_iff _).mp (IsLocalizedModule.map_units l₁ s)).1
  change s.1 • x = s.1 • 0
  rw [has', h2, smul_zero]

lemma tilde_stalk_comm {R : CommRingCat.{u}} {M N : ModuleCat.{u} R}
    (f : M ⟶ N) (x : PrimeSpectrum.Top R) (m : M) :
    ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      ((tilde.map f).mapPresheaf)).hom ((tilde.toStalk M x).hom m) =
      (tilde.toStalk N x).hom (f.hom m) := by
  have hg := TopCat.Presheaf.stalkFunctor_map_germ_apply (⊤ : Opens (PrimeSpectrum.Top R)) x
    trivial (tilde.map f).mapPresheaf ((tilde.toOpen M ⊤).hom m)
  have h : ((tilde.map f).app ⊤) ((tilde.toOpen M ⊤).hom m) = (tilde.toOpen N ⊤).hom (f.hom m) :=
    ConcreteCategory.congr_hom (tilde.toOpen_map_app f ⊤) m
  exact hg.trans (congrArg ((tilde N).presheaf.germ ⊤ x trivial) h)

lemma tilde_stalk_smul {R : CommRingCat.{u}} {M N : ModuleCat.{u} R}
    (f : M ⟶ N) (x : PrimeSpectrum.Top R) (r : R)
    (z : (tilde M).presheaf.stalk x) :
    ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      ((tilde.map f).mapPresheaf)).hom (r • z) =
      @HSMul.hSMul R ((tilde N).presheaf.stalk x) ((tilde N).presheaf.stalk x) instHSMul r
        (((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
          ((tilde.map f).mapPresheaf)).hom z) := by
  obtain ⟨U, hxU, s, rfl⟩ := (tilde M).presheaf.exists_germ_eq z
  let rTop : Γ(Spec R, ⊤) := algebraMap R Γ(Spec R, ⊤) r
  let rU : Γ(Spec R, U) := ((Spec R).presheaf.map U.leTop.op).hom rTop
  let Psh := (sheafToPresheaf (Opens.grothendieckTopology ↥(Spec R)) CommRingCat).obj
    (Spec R).sheaf
  have hrst : (TopCat.Presheaf.germ Psh U x hxU).hom rU =
      (TopCat.Presheaf.germ Psh ⊤ x trivial).hom rTop :=
    TopCat.Presheaf.germ_res_apply Psh U.leTop x hxU rTop
  have hsmul : ∀ (P : ModuleCat.{u} R) (t : Γ(tilde P, U)),
      @HSMul.hSMul R ((tilde P).presheaf.stalk x) ((tilde P).presheaf.stalk x) instHSMul r
        (((tilde P).presheaf.germ U x hxU) t) =
        ((tilde P).presheaf.germ U x hxU) (rU • t) := fun P t => by
    have hgs := (tilde P).val.germ_smul x U hxU rU t
    rw [hrst] at hgs
    exact hgs.symm
  have hg1 := TopCat.Presheaf.stalkFunctor_map_germ_apply U x hxU (tilde.map f).mapPresheaf (rU • s)
  have hg2 := TopCat.Presheaf.stalkFunctor_map_germ_apply U x hxU (tilde.map f).mapPresheaf s
  have happ : ((tilde.map f).app U) (rU • s) = rU • ((tilde.map f).app U) s :=
    (tilde.map f).app_smul rU s
  exact (congrArg _ (hsmul M s)).trans
    (hg1.trans ((congrArg _ happ).trans ((hsmul N _).symm.trans (congrArg _ hg2.symm))))

lemma tilde_map_zero {R : CommRingCat.{u}} (M N : ModuleCat.{u} R) :
    tilde.map (0 : M ⟶ N) = 0 :=
  (tilde.functor R).map_zero (X := M) (Y := N)

lemma isIso_of_stalk_iso {X : Scheme.{u}} {A B : X.Modules} (φ : A ⟶ B)
    (h : ∀ x : X, IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      ((Scheme.Modules.toPresheaf X).map φ))) : IsIso φ := by
  let shA : TopCat.Sheaf AddCommGrpCat.{u} X := ⟨A.presheaf, A.isSheaf⟩
  let shB : TopCat.Sheaf AddCommGrpCat.{u} X := ⟨B.presheaf, B.isSheaf⟩
  let shHom : shA ⟶ shB := ⟨(Scheme.Modules.toPresheaf X).map φ⟩
  have : IsIso shHom := (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso shHom).mpr h
  have : IsIso ((Scheme.Modules.toPresheaf X).map φ) :=
    (TopCat.Sheaf.forget AddCommGrpCat.{u} X).map_isIso shHom
  exact isIso_of_reflects_iso φ (Scheme.Modules.toPresheaf X)

lemma section_eq_zero_of_germ_zero {X : Scheme.{u}} (M : Scheme.Modules.{u} X)
    (U : X.Opens) (s : Γ(M, U))
    (h : ∀ x (hx : x ∈ U), (M.presheaf.germ U x hx) s = 0) : s = 0 := by
  refine TopCat.Presheaf.IsSheaf.section_ext M.isSheaf fun x hx => ?_
  have hg : (M.presheaf.germ U x hx) s = (M.presheaf.germ U x hx) 0 :=
    (h x hx).trans (map_zero (M.presheaf.germ U x hx).hom).symm
  obtain ⟨V, hxV, i₁, i₂, hres⟩ := M.presheaf.germ_eq x hx hx s 0 hg
  have hi : i₁ = homOfLE i₁.le := rfl
  have hi2 : i₂ = homOfLE i₁.le := Subsingleton.elim _ _
  rw [hi, hi2] at hres
  exact ⟨V, i₁.le, hxV, hres⟩

lemma kernel_stalk_injective {X : Scheme.{u}} {A B : Scheme.Modules.{u} X} (g : A ⟶ B) (x : X) :
    Function.Injective (((Scheme.Modules.toPresheaf X ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (kernel.ι g)).hom) := by
  let F := Scheme.Modules.toPresheaf X ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x
  intro z₁ z₂ hz
  suffices h0 : ∀ z : (kernel g).presheaf.stalk x, (F.map (kernel.ι g)).hom z = 0 → z = 0 by
    exact sub_eq_zero.mp (h0 (z₁ - z₂) (by rw [map_sub, hz, sub_self]))
  intro z hz0
  obtain ⟨U, hxU, s, rfl⟩ := (kernel g).presheaf.exists_germ_eq z
  have hg : A.presheaf.germ U x hxU (((kernel.ι g).app U) s) = 0 := by
    have hc := TopCat.Presheaf.stalkFunctor_map_germ_apply U x hxU
      ((Scheme.Modules.toPresheaf X).map (kernel.ι g)) s
    exact hc.symm.trans hz0
  have hg' : A.presheaf.germ U x hxU (((kernel.ι g).app U) s) = A.presheaf.germ U x hxU 0 := by
    rw [hg, map_zero]
  obtain ⟨V, hxV, iVU, iVU', hres⟩ := A.presheaf.germ_eq x hxU hxU _ 0 hg'
  have hres0 : (A.presheaf.map iVU.op) (((kernel.ι g).app U) s) = 0 :=
    hres.trans (map_zero (A.presheaf.map iVU'.op).hom)
  have hnat : ((kernel.ι g).app V) (((kernel g).presheaf.map iVU.op) s) = 0 := by
    have hn : ((kernel.ι g).app V).hom (((kernel g).presheaf.map iVU.op).hom s) =
        (A.presheaf.map iVU.op).hom (((kernel.ι g).app U).hom s) :=
      ConcreteCategory.congr_hom
        (((Scheme.Modules.toPresheaf X).map (kernel.ι g)).naturality iVU.op) s
    exact hn.trans hres0
  have hzero_s : (kernel g).presheaf.map iVU.op s = 0 := by
    have hl1 := isLimitOfPreserves (Scheme.Modules.toPresheaf X) (kernelIsKernel g)
    have hl2 := isLimitOfPreserves ((evaluation X.Opensᵒᵖ AddCommGrpCat.{u}).obj (op V)) hl1
    let u0 : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ (kernel g).presheaf.obj (op V) :=
      AddCommGrpCat.ofHom
        { toFun := fun n => n.down • (kernel g).presheaf.map iVU.op s
          map_zero' := zero_zsmul _
          map_add' := fun a b => add_zsmul _ a.down b.down }
    have u1 : u0 ≫ (kernel.ι g).app V = 0 := by
      ext n
      change ((kernel.ι g).app V) (n.down • (kernel g).presheaf.map iVU.op s) = 0
      rw [map_zsmul, hnat, smul_zero]
    have huniq : u0 = 0 := hl2.hom_ext fun j => by
      cases j
      · change u0 ≫ (kernel.ι g).app V = 0 ≫ (kernel.ι g).app V; rw [u1, zero_comp]
      · dsimp; rw [← Category.assoc, u1, zero_comp, zero_comp]
    have h1 := ConcreteCategory.congr_hom huniq ⟨1⟩
    change (1 : ℤ) • (kernel g).presheaf.map iVU.op s = 0 at h1
    rwa [one_zsmul] at h1
  calc (kernel g).presheaf.germ U x hxU s
      = (kernel g).presheaf.germ V x hxV ((kernel g).presheaf.map iVU.op s) :=
        ((kernel g).presheaf.germ_res_apply iVU x hxV s).symm
    _ = (kernel g).presheaf.germ V x hxV 0 := by rw [hzero_s]
    _ = 0 := map_zero _

lemma stalk_map_zero {X : Scheme.{u}} {A B : Scheme.Modules.{u} X} (x : X) :
    (Scheme.Modules.toPresheaf X ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      (0 : A ⟶ B) = 0 := by
  ext z
  obtain ⟨U, hxU, s, rfl⟩ := A.presheaf.exists_germ_eq z
  have hc := TopCat.Presheaf.stalkFunctor_map_germ_apply U x hxU
    ((Scheme.Modules.toPresheaf X).map (0 : A ⟶ B)) s
  exact hc.trans (B.presheaf.germ U x hxU).hom.map_zero

lemma isIso_tilde_kernelComparison {R : CommRingCat.{u}} {M N : ModuleCat.{u} R}
    (f : M ⟶ N) :
    IsIso (kernel.lift (tilde.map f) (tilde.map (kernel.ι f))
      (by rw [← tilde.map_comp, kernel.condition, tilde_map_zero])) := by
  set cmp := kernel.lift (tilde.map f) (tilde.map (kernel.ι f))
    (by rw [← tilde.map_comp, kernel.condition, tilde_map_zero])
  refine isIso_of_stalk_iso cmp fun (x : PrimeSpectrum.Top R) => ?_
  let K : ModuleCat.{u} R := kernel f
  have : x.asIdeal.IsPrime := x.2
  let F : Scheme.Modules.{u} (Spec R) ⥤ AddCommGrpCat.{u} :=
    Scheme.Modules.toPresheaf (Spec R) ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x
  have hinj : Function.Injective (F.map (tilde.map (kernel.ι f))).hom :=
    isLocalizedModule_injective x.asIdeal.primeCompl
      (N₁ := (tilde (kernel f)).presheaf.stalk x) (N₂ := (tilde M).presheaf.stalk x)
      (tilde.toStalk K x).hom (tilde.toStalk M x).hom (kernel.ι f).hom
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        (tilde.map (kernel.ι f)).mapPresheaf).hom
      (tilde_stalk_comm (kernel.ι f) x) (fun s => tilde_stalk_smul (kernel.ι f) x s.1)
      ((ModuleCat.mono_iff_injective (kernel.ι f)).mp inferInstance)
  have hex_mod : Function.Exact (kernel.ι f).hom f.hom := by
    intro m
    constructor
    · intro hm
      let g : ModuleCat.of R (R : Type u) ⟶ M :=
        ModuleCat.ofHom (LinearMap.toSpanSingleton (R : Type u) (M : Type u) m)
      have hg0 : g ≫ f = 0 := by ext; simp [g, hm]
      refine ⟨(kernel.lift f g hg0).hom (1 : R), ?_⟩
      have := ConcreteCategory.congr_hom (kernel.lift_ι f g hg0) (1 : R)
      change (kernel.ι f).hom ((kernel.lift f g hg0).hom 1) = (1 : R) • m at this
      rwa [one_smul] at this
    · rintro ⟨a, rfl⟩
      exact ConcreteCategory.congr_hom (kernel.condition f) a
  have hex : Function.Exact (F.map (tilde.map (kernel.ι f))).hom (F.map (tilde.map f)).hom :=
    isLocalizedModule_exact x.asIdeal.primeCompl
      (N₁ := (tilde (kernel f)).presheaf.stalk x) (N₂ := (tilde M).presheaf.stalk x)
      (N₃ := (tilde N).presheaf.stalk x)
      (tilde.toStalk K x).hom (tilde.toStalk M x).hom (tilde.toStalk N x).hom (kernel.ι f).hom f.hom
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        (tilde.map (kernel.ι f)).mapPresheaf).hom
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (tilde.map f).mapPresheaf).hom
      (tilde_stalk_comm (kernel.ι f) x) (tilde_stalk_comm f x)
      (fun s => tilde_stalk_smul (kernel.ι f) x s.1) (fun s => tilde_stalk_smul f x s.1) hex_mod
  have hcomp : ∀ a, (F.map (kernel.ι (tilde.map f))).hom ((F.map cmp).hom a) =
      (F.map (tilde.map (kernel.ι f))).hom a := fun a => by
    change (F.map cmp ≫ F.map (kernel.ι (tilde.map f))).hom a = _
    rw [← F.map_comp, kernel.lift_ι]
  have hki : Function.Injective (F.map (kernel.ι (tilde.map f))).hom :=
    kernel_stalk_injective (tilde.map f) x
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · intro a b hab
    exact hinj ((hcomp a).symm.trans ((congrArg (F.map (kernel.ι (tilde.map f))).hom hab).trans
      (hcomp b)))
  · intro z
    have hz : (F.map (tilde.map f)).hom ((F.map (kernel.ι (tilde.map f))).hom z) = 0 := by
      change (F.map (kernel.ι (tilde.map f)) ≫ F.map (tilde.map f)).hom z = 0
      rw [← F.map_comp, kernel.condition, stalk_map_zero (X := Spec R) x]; rfl
    obtain ⟨a, ha⟩ := (hex _).mp hz
    exact ⟨a, hki ((hcomp a).trans ha)⟩

noncomputable def fromTildeΓIso {R : CommRingCat.{u}} (M : Scheme.Modules.{u} (Spec R))
    [h : M.IsQuasicoherent] :
    tilde ((moduleSpecΓFunctor (R := R)).obj M) ≅ M :=
  @asIso _ _ _ _ M.fromTildeΓ ((isQuasicoherent_iff_isIso_fromTildeΓ M).mp h)

lemma qcoh_of_iso {X : Scheme.{u}} {M N : Scheme.Modules.{u} X} (e : M ≅ N)
    (h : M.IsQuasicoherent) : N.IsQuasicoherent :=
  ObjectProperty.prop_of_iso (SheafOfModules.isQuasicoherent X.ringCatSheaf)
    (show (M : SheafOfModules.{u} X.ringCatSheaf) ≅ (N : SheafOfModules.{u} X.ringCatSheaf) from e)
    h

noncomputable def mapBiprodIso {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Additive]
    (A B : C) [HasBinaryBiproduct A B] [HasBinaryBiproduct (F.obj A) (F.obj B)] :
    F.obj (A ⊞ B) ≅ F.obj A ⊞ F.obj B where
  hom := biprod.lift (F.map biprod.fst) (F.map biprod.snd)
  inv := biprod.desc (F.map biprod.inl) (F.map biprod.inr)
  hom_inv_id := by
    simp only [biprod.lift_desc, ← F.map_comp, ← F.map_add, biprod.total, F.map_id]
  inv_hom_id := by
    ext <;> simp [← F.map_comp, F.map_zero]

lemma isQuasicoherent_kernel_spec {R : CommRingCat.{u}}
    {M N : Scheme.Modules.{u} (Spec R)}
    (φ : M ⟶ N) [M.IsQuasicoherent] [N.IsQuasicoherent] :
    (kernel φ).IsQuasicoherent := by
  let u := (moduleSpecΓFunctor (R := R)).map φ
  have hsq : tilde.map u ≫ N.fromTildeΓ = M.fromTildeΓ ≫ φ :=
    Scheme.Modules.fromTildeΓNatTrans.naturality φ
  let e : kernel (tilde.map u) ≅ kernel φ :=
    kernel.mapIso (tilde.map u) φ (fromTildeΓIso M) (fromTildeΓIso N) hsq
  let e0 : tilde (kernel u) ≅ kernel (tilde.map u) :=
    @asIso _ _ _ _ _ (isIso_tilde_kernelComparison u)
  have hq : (tilde (kernel u)).IsQuasicoherent := inferInstance
  exact qcoh_of_iso (e0 ≪≫ e) hq

lemma isQuasicoherent_biprod_spec {R : CommRingCat.{u}}
    (M N : Scheme.Modules.{u} (Spec R))
    [M.IsQuasicoherent] [N.IsQuasicoherent] :
    (M ⊞ N).IsQuasicoherent := by
  let A : ModuleCat.{u} R := (moduleSpecΓFunctor (R := R)).obj M
  let B : ModuleCat.{u} R := (moduleSpecΓFunctor (R := R)).obj N
  let e1 : tilde (A ⊞ B) ≅ tilde A ⊞ tilde B :=
    mapBiprodIso (tilde.functor (R := R)) A B
  let e2 : tilde A ⊞ tilde B ≅ M ⊞ N :=
    biprod.mapIso (fromTildeΓIso M) (fromTildeΓIso N)
  have hq : (tilde (A ⊞ B)).IsQuasicoherent := inferInstance
  exact qcoh_of_iso (e1 ≪≫ e2) hq

lemma isQuasicoherent_pushforward_specMap {R S : CommRingCat.{u}} (φ : R ⟶ S)
    (M : (Spec S).Modules) [M.IsQuasicoherent] :
    ((Scheme.Modules.pushforward.{u} (Spec.map φ)).obj M).IsQuasicoherent := by
  rw [isQuasicoherent_iff_isIso_fromTildeΓ]
  exact isIso_fromTildeΓ_pushforward φ M

lemma shortExact_of_stalks {X : Scheme.{u}} {A B C : X.Modules}
    (f : A ⟶ B) (g : B ⟶ C) (hfg : f ≫ g = 0)
    (hstalk : ∀ x : X,
      let F := Scheme.Modules.toPresheaf X ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x
      Function.Injective (F.map f).hom ∧
      Function.Exact (F.map f).hom (F.map g).hom ∧
      Function.Surjective (F.map g).hom) :
    (ShortComplex.mk f g hfg).ShortExact := by
  let S := ShortComplex.mk f g hfg
  have hmono : Mono f := by
    refine Preadditive.mono_of_cancel_zero f fun {Z} h hh => ?_
    refine Scheme.Modules.hom_ext h 0 fun U => ?_
    ext s
    change (h.app U) s = 0
    refine section_eq_zero_of_germ_zero A U ((h.app U) s) fun x hxU => ?_
    let F := Scheme.Modules.toPresheaf X ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x
    have h1 : (F.map f).hom ((A.presheaf.germ U x hxU) ((h.app U) s)) =
        (F.map (h ≫ f)).hom ((Z.presheaf.germ U x hxU) s) := by
      rw [F.map_comp]
      exact congrArg (F.map f).hom (TopCat.Presheaf.stalkFunctor_map_germ_apply U x hxU
        ((Scheme.Modules.toPresheaf X).map h) s).symm
    have h0 : (F.map (h ≫ f)).hom ((Z.presheaf.germ U x hxU) s) = 0 := by
      rw [hh, stalk_map_zero]; rfl
    exact (hstalk x).1 ((h1.trans h0).trans (map_zero (F.map f).hom).symm)
  have hepi : Epi g := by
    refine Preadditive.epi_of_cancel_zero g fun {Z} h hh => ?_
    refine Scheme.Modules.hom_ext h 0 fun U => ?_
    ext s
    change (h.app U) s = 0
    refine section_eq_zero_of_germ_zero Z U ((h.app U) s) fun x hxU => ?_
    let F := Scheme.Modules.toPresheaf X ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x
    obtain ⟨b, hb⟩ := (hstalk x).2.2 (C.presheaf.germ U x hxU s)
    have h1 : (Z.presheaf.germ U x hxU) ((h.app U) s) =
        (F.map h).hom ((C.presheaf.germ U x hxU) s) :=
      (TopCat.Presheaf.stalkFunctor_map_germ_apply U x hxU
        ((Scheme.Modules.toPresheaf X).map h) s).symm
    have h0 : (F.map h).hom ((F.map g).hom b) = 0 := by
      change (F.map g ≫ F.map h).hom b = 0
      rw [← F.map_comp, hh, stalk_map_zero]; rfl
    exact h1.trans ((congrArg (F.map h).hom hb.symm).trans h0)
  have hexact : S.Exact := by
    let cmp : A ⟶ kernel g := kernel.lift g f hfg
    suffices hiso : IsIso cmp from
      S.exact_of_f_is_kernel
        (IsLimit.ofIsoLimit (kernelIsKernel g)
          (Fork.ext (asIso cmp).symm (by simp [S, cmp])))
    refine isIso_of_stalk_iso cmp fun x => ?_
    let F := Scheme.Modules.toPresheaf X ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x
    have hcomp : ∀ a, (F.map (kernel.ι g)).hom ((F.map cmp).hom a) = (F.map f).hom a := fun a => by
      change (F.map cmp ≫ F.map (kernel.ι g)).hom a = (F.map f).hom a
      rw [← F.map_comp, kernel.lift_ι]
    have hki : Function.Injective (F.map (kernel.ι g)).hom := kernel_stalk_injective g x
    rw [ConcreteCategory.isIso_iff_bijective]
    refine ⟨fun a b hab => (hstalk x).1
      ((hcomp a).symm.trans ((congrArg (F.map (kernel.ι g)).hom hab).trans (hcomp b))),
      fun z => ?_⟩
    have hz : (F.map g).hom ((F.map (kernel.ι g)).hom z) = 0 := by
      change (F.map (kernel.ι g) ≫ F.map g).hom z = 0
      rw [← F.map_comp, kernel.condition, stalk_map_zero]; rfl
    obtain ⟨a, ha⟩ := ((hstalk x).2.1 _).mp hz
    exact ⟨a, hki ((hcomp a).trans ha)⟩
  exact { exact := hexact, mono_f := hmono, epi_g := hepi }

end AffineTilde

/-! ### Part 4: The projective line `ℙ¹` over `ULift ℚ` and its standard affine cover -/

abbrev BaseField : Type u := ULift.{u} ℚ
abbrev Poly2 : Type u := MvPolynomial (Fin 2) BaseField

noncomputable abbrev Grading2 : ℕ → Submodule BaseField Poly2 :=
  MvPolynomial.homogeneousSubmodule (Fin 2) BaseField

noncomputable instance grading2GradedAlgebra : GradedAlgebra Grading2 :=
  MvPolynomial.gradedAlgebra

noncomputable abbrev x0 : Poly2 := MvPolynomial.X (0 : Fin 2)
noncomputable abbrev x1 : Poly2 := MvPolynomial.X (1 : Fin 2)

lemma hx0 : x0 ∈ Grading2 1 :=
  (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
    (MvPolynomial.isHomogeneous_X BaseField (0 : Fin 2))

lemma hx1 : x1 ∈ Grading2 1 :=
  (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
    (MvPolynomial.isHomogeneous_X BaseField (1 : Fin 2))

lemma hx01 : x0 * x1 ∈ Grading2 2 := SetLike.mul_mem_graded hx0 hx1

lemma hx10 : x0 * x1 = x1 * x0 := mul_comm x0 x1

noncomputable abbrev P1 : Scheme.{u} := Proj Grading2

noncomputable abbrev R0 : Type u := HomogeneousLocalization.Away Grading2 x0
noncomputable abbrev R1 : Type u := HomogeneousLocalization.Away Grading2 x1
noncomputable abbrev R01 : Type u := HomogeneousLocalization.Away Grading2 (x0 * x1)

noncomputable abbrev U0 : P1.Opens := ProjectiveSpectrum.basicOpen Grading2 x0
noncomputable abbrev U1 : P1.Opens := ProjectiveSpectrum.basicOpen Grading2 x1

noncomputable abbrev j0 : Spec (CommRingCat.of R0.{u}) ⟶ P1 :=
  Proj.awayι Grading2 x0 hx0 Nat.one_pos

noncomputable abbrev j1 : Spec (CommRingCat.of R1.{u}) ⟶ P1 :=
  Proj.awayι Grading2 x1 hx1 Nat.one_pos

noncomputable abbrev j01 : Spec (CommRingCat.of R01.{u}) ⟶ P1 :=
  Proj.awayι Grading2 (x0 * x1) hx01 (Nat.succ_pos 1)

noncomputable abbrev ι0Hom : R0 →+* R01 :=
  HomogeneousLocalization.awayMap Grading2 hx1 rfl

noncomputable abbrev ι1Hom : R1 →+* R01 :=
  HomogeneousLocalization.awayMap Grading2 hx0 hx10

noncomputable abbrev p0 : Spec (CommRingCat.of R01.{u}) ⟶ Spec (CommRingCat.of R0.{u}) :=
  Spec.map (CommRingCat.ofHom ι0Hom)

noncomputable abbrev p1 : Spec (CommRingCat.of R01.{u}) ⟶ Spec (CommRingCat.of R1.{u}) :=
  Spec.map (CommRingCat.ofHom ι1Hom)

lemma p0_comp_j0 : p0 ≫ j0 = j01 :=
  Proj.SpecMap_awayMap_awayι Grading2 hx0 Nat.one_pos hx1 rfl

lemma p1_comp_j1 : p1.{u} ≫ j1.{u} = j01.{u} :=
  (Proj.SpecMap_awayMap_awayι Grading2 (m := 1) (m' := 1) hx1 Nat.one_pos hx0 hx10).trans
    (congrArg₂ (Proj.awayι Grading2 (x0 * x1)) (Subsingleton.elim _ _) (Subsingleton.elim _ _))

lemma p1_cover : U0 ⊔ U1 = ⊤ := by
  rw [eq_top_iff]
  intro y _
  by_contra hy
  have hy' : ¬ (y ∈ U0 ∨ y ∈ U1) := hy
  rw [not_or] at hy'
  have hy0 : x0 ∈ y.asHomogeneousIdeal :=
    Classical.not_not.mp fun h => hy'.1 h
  have hy1 : x1 ∈ y.asHomogeneousIdeal :=
    Classical.not_not.mp fun h => hy'.2 h
  apply y.not_irrelevant_le
  intro p hp
  have hmem : ∀ n : ℕ, 0 < n → ∀ q : Poly2, q ∈ Grading2 n →
      q ∈ y.asHomogeneousIdeal.toIdeal := by
    intro n hn q hq
    rw [MvPolynomial.mem_homogeneousSubmodule] at hq
    rw [q.as_sum]
    refine y.asHomogeneousIdeal.toIdeal.sum_mem fun d hd => ?_
    have hcd : q.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    have hdeg : d 0 + d 1 = n := by
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using hq hcd
    have hpos : d 0 ≠ 0 ∨ d 1 ≠ 0 := by omega
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_two]
    rcases hpos with h0 | h1
    · rcases dvd_pow_self x0 h0 with ⟨r, hr⟩
      rw [show MvPolynomial.X (0 : Fin 2) ^ d 0 = x0 * r from hr]
      have : MvPolynomial.C (q.coeff d) * (x0 * r * MvPolynomial.X 1 ^ d 1) =
          x0 * (MvPolynomial.C (q.coeff d) * r * MvPolynomial.X 1 ^ d 1) := by ring
      rw [this]; exact y.asHomogeneousIdeal.toIdeal.mul_mem_right _ hy0
    · rcases dvd_pow_self x1 h1 with ⟨r, hr⟩
      rw [show MvPolynomial.X (1 : Fin 2) ^ d 1 = x1 * r from hr]
      have : MvPolynomial.C (q.coeff d) * (MvPolynomial.X 0 ^ d 0 * (x1 * r)) =
          x1 * (MvPolynomial.C (q.coeff d) * MvPolynomial.X 0 ^ d 0 * r) := by ring
      rw [this]; exact y.asHomogeneousIdeal.toIdeal.mul_mem_right _ hy1
  have hp0 : (DirectSum.decompose Grading2 p 0 : Poly2) = 0 :=
    (HomogeneousIdeal.mem_irrelevant_iff Grading2 p).mp hp
  rw [← DirectSum.sum_support_decompose Grading2 p]
  refine y.asHomogeneousIdeal.toIdeal.sum_mem fun n _ => ?_
  by_cases hn : n = 0
  · subst hn; rw [hp0]; exact y.asHomogeneousIdeal.toIdeal.zero_mem
  · exact hmem n (Nat.pos_of_ne_zero hn) _ (DirectSum.decompose Grading2 p n).2

lemma p1_compactSpace : CompactSpace P1 := by
  rw [← isCompact_univ_iff]
  have hu : (Set.univ : Set P1) = (U0 : Set P1) ∪ (U1 : Set P1) := by
    rw [← Opens.coe_sup, p1_cover]; rfl
  rw [hu]
  exact (Proj.isAffineOpen_basicOpen Grading2 x0 hx0 Nat.one_pos).isCompact.union
    (Proj.isAffineOpen_basicOpen Grading2 x1 hx1 Nat.one_pos).isCompact

lemma p1_isSemiSeparated : IsSemiSeparated P1 := by
  have : IsClosedImmersion (pullback.diagonal (terminal.from P1)) :=
    IsSeparated.isClosedImmersion_diagonal (f := terminal.from P1)
  intro U V hU hV
  exact hU.inf hV

lemma x0_ne_zero : x0 ≠ 0 := MvPolynomial.X_ne_zero (0 : Fin 2)
lemma x1_ne_zero : x1 ≠ 0 := MvPolynomial.X_ne_zero (1 : Fin 2)
lemma x01_ne_zero : x0 * x1 ≠ 0 := mul_ne_zero x0_ne_zero x1_ne_zero

noncomputable def tElem : R0 :=
  HomogeneousLocalization.Away.mk Grading2 hx0 1 x1 (by simpa using hx1)

noncomputable def sElem : R1 :=
  HomogeneousLocalization.Away.mk Grading2 hx1 1 x0 (by simpa using hx0)

noncomputable def t01 : R01 := ι0Hom tElem
noncomputable def s01 : R01 := ι1Hom sElem

lemma awayMap_mk_left {m : ℕ} (P : Poly2) (hP : P ∈ Grading2 (m • 1)) :
    (ι0Hom (HomogeneousLocalization.Away.mk Grading2 hx0 m P hP)).val =
      Localization.mk (P * x1 ^ m) (⟨(x0 * x1) ^ m, m, rfl⟩ : Submonoid.powers (x0 * x1)) := by
  let den : Submonoid.powers (x0 * x1) := ⟨(x0 * x1) ^ m, m, rfl⟩
  let den0 : Submonoid.powers x0 := ⟨x0 ^ m, m, rfl⟩
  rw [ι0Hom, HomogeneousLocalization.val_awayMap, HomogeneousLocalization.Away.val_mk]
  set u := isUnit_of_dvd_unit (map_dvd (algebraMap Poly2 (Localization.Away (x0 * x1))) ⟨x1, rfl⟩)
    (IsLocalization.Away.algebraMap_isUnit (x0 * x1))
  have hlift : (IsLocalization.Away.lift x0 u) (Localization.mk P den0) *
      (algebraMap Poly2 (Localization.Away (x0 * x1)) x0) ^ m =
      algebraMap Poly2 (Localization.Away (x0 * x1)) P := by
    have hmk : (IsLocalization.Away.lift x0 u) (Localization.mk P den0) *
        (IsLocalization.Away.lift x0 u) (algebraMap Poly2 (Localization.Away x0) (x0 ^ m)) =
        (IsLocalization.Away.lift x0 u) (algebraMap Poly2 (Localization.Away x0) P) := by
      rw [← map_mul, Localization.mk_eq_mk', IsLocalization.mk'_spec]
    simpa [IsLocalization.Away.lift_eq, map_pow] using hmk
  have hrhs : (Localization.mk (P * x1 ^ m) den : Localization.Away (x0 * x1)) *
      (algebraMap Poly2 (Localization.Away (x0 * x1)) x0) ^ m =
      algebraMap Poly2 (Localization.Away (x0 * x1)) P := by
    rw [← map_pow, ← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
      Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨⟨1, 0, pow_zero _⟩, by
      dsimp [den]
      generalize (x0 : Poly2) = a, (x1 : Poly2) = b
      ring⟩
  have hu : IsUnit ((algebraMap Poly2 (Localization.Away (x0 * x1)) x0) ^ m) := u.pow m
  exact hu.mul_right_cancel (hlift.trans hrhs.symm)

lemma awayMap_mk_right {n : ℕ} (Q : Poly2) (hQ : Q ∈ Grading2 (n • 1)) :
    (ι1Hom (HomogeneousLocalization.Away.mk Grading2 hx1 n Q hQ)).val =
      Localization.mk (Q * x0 ^ n) (⟨(x0 * x1) ^ n, n, rfl⟩ : Submonoid.powers (x0 * x1)) := by
  let den : Submonoid.powers (x0 * x1) := ⟨(x0 * x1) ^ n, n, rfl⟩
  let den1 : Submonoid.powers x1 := ⟨x1 ^ n, n, rfl⟩
  rw [ι1Hom, HomogeneousLocalization.val_awayMap, HomogeneousLocalization.Away.val_mk]
  set u := isUnit_of_dvd_unit (map_dvd (algebraMap Poly2 (Localization.Away (x0 * x1))) ⟨x0, hx10⟩)
    (IsLocalization.Away.algebraMap_isUnit (x0 * x1))
  have hlift : (IsLocalization.Away.lift x1 u) (Localization.mk Q den1) *
      (algebraMap Poly2 (Localization.Away (x0 * x1)) x1) ^ n =
      algebraMap Poly2 (Localization.Away (x0 * x1)) Q := by
    have hmk : (IsLocalization.Away.lift x1 u) (Localization.mk Q den1) *
        (IsLocalization.Away.lift x1 u) (algebraMap Poly2 (Localization.Away x1) (x1 ^ n)) =
        (IsLocalization.Away.lift x1 u) (algebraMap Poly2 (Localization.Away x1) Q) := by
      rw [← map_mul, Localization.mk_eq_mk', IsLocalization.mk'_spec]
    simpa [IsLocalization.Away.lift_eq, map_pow] using hmk
  have hrhs : (Localization.mk (Q * x0 ^ n) den : Localization.Away (x0 * x1)) *
      (algebraMap Poly2 (Localization.Away (x0 * x1)) x1) ^ n =
      algebraMap Poly2 (Localization.Away (x0 * x1)) Q := by
    rw [← map_pow, ← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
      Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨⟨1, 0, pow_zero _⟩, by
      dsimp [den]
      generalize (x0 : Poly2) = a, (x1 : Poly2) = b
      ring⟩
  have hu : IsUnit ((algebraMap Poly2 (Localization.Away (x0 * x1)) x1) ^ n) := u.pow n
  exact hu.mul_right_cancel (hlift.trans hrhs.symm)

lemma t01_mul_s01 : t01 * s01 = 1 := by
  rw [HomogeneousLocalization.ext_iff_val, HomogeneousLocalization.val_mul,
    HomogeneousLocalization.val_one, t01, s01, tElem, sElem,
    awayMap_mk_left, awayMap_mk_right, Localization.mk_mul,
    ← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨⟨1, 0, pow_zero _⟩, by
    dsimp; generalize (x0 : Poly2) = a, (x1 : Poly2) = b; ring⟩

lemma s01_mul_t01 : s01 * t01 = 1 := (mul_comm s01 t01).trans t01_mul_s01

lemma t01_pow_mul_s01_pow (m : ℕ) : t01.{u} ^ m * s01.{u} ^ m = 1 := by
  have h : ∀ (A : Type u) [CommRing A] (a b : A), a * b = 1 → a ^ m * b ^ m = 1 := by
    intro A _ a b hab; rw [← mul_pow, hab, one_pow]
  exact h R01.{u} t01.{u} s01.{u} t01_mul_s01

lemma nontrivial_R0 : Nontrivial R0 := by
  refine ⟨⟨1, 0, fun h => ?_⟩⟩
  rw [HomogeneousLocalization.ext_iff_val, HomogeneousLocalization.val_one,
    HomogeneousLocalization.val_zero, ← Localization.mk_one, ← Localization.mk_zero 1,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists] at h
  rcases h with ⟨⟨_, k, rfl⟩, hc⟩
  simp only [Submonoid.coe_one, mul_one, mul_zero] at hc
  exact pow_ne_zero k x0_ne_zero hc

lemma loc_mk_mul_eq {A : Type u} [CommRing A] [IsDomain A] {r : A} (hr : r ≠ 0)
    {a₁ a₂ a₃ : A} {d₁ d₂ d₃ : Submonoid.powers r}
    (h : (Localization.mk a₁ d₁ * Localization.mk a₂ d₂ : Localization.Away r) =
      Localization.mk a₃ d₃) :
    (d₃ : A) * (a₁ * a₂) = (d₁ : A) * (d₂ : A) * a₃ := by
  rw [Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists] at h
  rcases h with ⟨⟨c, k, rfl⟩, hc⟩
  have hc' := mul_left_cancel₀ (pow_ne_zero k hr) hc
  rwa [Submonoid.coe_mul] at hc'

lemma no_global_O_neg1 (a : R0.{u}) (b : R1.{u}) (h : t01 * ι0Hom a = ι1Hom b) :
    a = 0 ∧ b = 0 := by
  obtain ⟨m, P, hP, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (𝒜 := Grading2) hx0 a
  obtain ⟨n, Q, hQ, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (𝒜 := Grading2) hx1 b
  have hval := congrArg HomogeneousLocalization.val h
  rw [HomogeneousLocalization.val_mul, t01, tElem, awayMap_mk_left, awayMap_mk_left,
    awayMap_mk_right] at hval
  have heq : P * x1 ^ (n + 1) = Q * x0 ^ (m + 1) := by
    have hc := loc_mk_mul_eq x01_ne_zero hval
    have alg : ∀ (A : Type u) [CommRing A] [IsDomain A] (u v p q : A),
        u ≠ 0 → v ≠ 0 →
        (u * v) ^ n * (v * v ^ 1 * (p * v ^ m)) = (u * v) ^ 1 * (u * v) ^ m * (q * u ^ n) →
        p * v ^ (n + 1) = q * u ^ (m + 1) := by
      intro A _ _ u v p q hu hv h0
      apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (m + 1) hv) (pow_ne_zero n hu))
      calc v ^ (m + 1) * u ^ n * (p * v ^ (n + 1))
          = (u * v) ^ n * (v * v ^ 1 * (p * v ^ m)) := by ring
        _ = (u * v) ^ 1 * (u * v) ^ m * (q * u ^ n) := h0
        _ = v ^ (m + 1) * u ^ n * (q * u ^ (m + 1)) := by ring
    exact alg Poly2 x0 x1 P Q x0_ne_zero x1_ne_zero hc
  simp only [smul_eq_mul, mul_one] at hP hQ
  have hP0 : P = 0 := by
    rw [MvPolynomial.mem_homogeneousSubmodule] at hP
    ext d
    rw [MvPolynomial.coeff_zero]
    by_contra hcd
    have hc_mul : ∀ (A : Poly2) (i : Fin 2) (k : ℕ) (e : Fin 2 →₀ ℕ),
        MvPolynomial.coeff (e + Finsupp.single i k) (A * MvPolynomial.X i ^ k) =
          MvPolynomial.coeff e A := by
      intro A i k
      induction k with
      | zero => intro e; simp
      | succ k ih =>
        intro e
        rw [pow_succ, ← mul_assoc, Finsupp.single_add, ← add_assoc, MvPolynomial.coeff_mul_X, ih]
    have hc_le : ∀ (A : Poly2) (i : Fin 2) (k : ℕ) (e : Fin 2 →₀ ℕ),
        MvPolynomial.coeff e (A * MvPolynomial.X i ^ k) ≠ 0 → k ≤ e i := by
      intro A i k
      induction k with
      | zero => intro e _; exact Nat.zero_le _
      | succ k ih =>
        intro e hne
        rw [pow_succ, ← mul_assoc, MvPolynomial.coeff_mul_X'] at hne
        split_ifs at hne with hmem
        · have hk := ih (e - Finsupp.single i 1) hne
          have h1 : 1 ≤ e i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
          have hsub : (e - Finsupp.single i 1 : Fin 2 →₀ ℕ) i = e i - 1 := by
            rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
          omega
        · exact False.elim (hne rfl)
    have hcd' : MvPolynomial.coeff d P ≠ 0 := fun h0 => hcd (congrArg ULift.down h0)
    have hdsum : d 0 + d 1 = m := by
      have hw := hP hcd'
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using hw
    let d' : Fin 2 →₀ ℕ := d + Finsupp.single (1 : Fin 2) (n + 1)
    have hlhs : MvPolynomial.coeff d' (P * x1 ^ (n + 1)) = MvPolynomial.coeff d P :=
      hc_mul P 1 (n + 1) d
    have hrhs : MvPolynomial.coeff d' (Q * x0 ^ (m + 1)) ≠ 0 := by
      rw [← heq, hlhs]; exact hcd'
    have hle : m + 1 ≤ d' 0 := hc_le Q 0 (m + 1) d' hrhs
    have hd'0 : d' 0 = d 0 := by simp [d']
    omega
  have hQ0 : Q = 0 := by
    rw [hP0, zero_mul] at heq
    exact (mul_eq_zero.mp heq.symm).resolve_right (pow_ne_zero _ x0_ne_zero)
  constructor
  · subst hP0; exact HomogeneousLocalization.mk_eq_zero_of_num _ rfl
  · subst hQ0; exact HomogeneousLocalization.mk_eq_zero_of_num _ rfl

noncomputable def baseToZero : BaseField →+* Grading2 0 where
  toFun c := ⟨MvPolynomial.C c,
    (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_C (Fin 2) c)⟩
  map_one' := Subtype.ext MvPolynomial.C_1
  map_mul' a b := Subtype.ext (map_mul MvPolynomial.C a b)
  map_zero' := Subtype.ext MvPolynomial.C_0
  map_add' a b := Subtype.ext (map_add MvPolynomial.C a b)

noncomputable instance algebraBaseR0 : Algebra BaseField R0 :=
  ((HomogeneousLocalization.fromZeroRingHom Grading2 (.powers x0)).comp baseToZero).toAlgebra

noncomputable instance algebraBaseR1 : Algebra BaseField R1 :=
  ((HomogeneousLocalization.fromZeroRingHom Grading2 (.powers x1)).comp baseToZero).toAlgebra

/-! ### Part 5: Base change and quasi-coherence on `ℙ¹` -/

lemma cover_bool_coversTop :
    (Opens.grothendieckTopology P1.{u}).CoversTop
      (fun b : ULift.{u} Bool => cond b.down U1.{u} U0.{u}) := by
  rw [Opens.coversTop_iff]
  refine top_unique fun y hy => ?_
  have hcov : y ∈ U0.{u} ⊔ U1.{u} := by rw [p1_cover]; exact hy
  rcases hcov with h0 | h1
  · exact Opens.mem_iSup.mpr ⟨⟨false⟩, h0⟩
  · exact Opens.mem_iSup.mpr ⟨⟨true⟩, h1⟩

lemma isQuasicoherent_over_of_spec {X : Scheme.{u}} (M : Scheme.Modules.{u} X) (U : X.Opens)
    {R : CommRingCat.{u}} (e1 : U.toScheme ≅ Spec R) (j : Spec R ⟶ X) [IsOpenImmersion j]
    (he1 : e1.inv ≫ U.ι = j) (hj : (M.restrict j).IsQuasicoherent) :
    (M.over U).IsQuasicoherent := by
  have : (M.restrict j).IsQuasicoherent := hj
  have : IsIso (M.restrict j).fromTildeΓ :=
    (isQuasicoherent_iff_isIso_fromTildeΓ (M.restrict j)).mp hj
  let N : ModuleCat.{u} R := (moduleSpecΓFunctor (R := R)).obj (M.restrict j)
  have hpres_tilde : Nonempty (SheafOfModules.Presentation (tilde N)) := by
    let freeLin (P : ModuleCat.{u} R) : ModuleCat.of R ((P : Type u) →₀ (R : Type u)) ⟶ P :=
      ModuleCat.ofHom
        (@Finsupp.linearCombination (P : Type u) (P : Type u) (R : Type u)
          (inferInstance : CommRing R).toSemiring P.isAddCommGroup.toAddCommMonoid P.isModule id)
    let F0 : ModuleCat.{u} R := ModuleCat.of R ((N : Type u) →₀ (R : Type u))
    let q0 : F0 ⟶ N := freeLin N
    have : Epi q0 := (ModuleCat.epi_iff_surjective q0).mpr fun n =>
      ⟨Finsupp.single n 1, by
        exact (@Finsupp.linearCombination_single (N : Type u) (N : Type u) (R : Type u)
          (inferInstance : CommRing R).toSemiring N.isAddCommGroup.toAddCommMonoid N.isModule
          id (1 : R) n).trans (@one_smul (R : Type u) (N : Type u) _ N.isModule.toMulAction n)⟩
    let K : ModuleCat.{u} R := kernel q0
    let F1 : ModuleCat.{u} R := ModuleCat.of R ((K : Type u) →₀ (R : Type u))
    let q10 : F1 ⟶ K := freeLin K
    have : Epi q10 := (ModuleCat.epi_iff_surjective q10).mpr fun k =>
      ⟨Finsupp.single k 1, by
        exact (@Finsupp.linearCombination_single (K : Type u) (K : Type u) (R : Type u)
          (inferInstance : CommRing R).toSemiring K.isAddCommGroup.toAddCommMonoid K.isModule
          id (1 : R) k).trans (@one_smul (R : Type u) (K : Type u) _ K.isModule.toMulAction k)⟩
    let q1 : F1 ⟶ F0 := q10 ≫ kernel.ι q0
    have hcomp0 : q1 ≫ q0 = 0 := by simp [q1]
    have hcok0 : IsColimit (CokernelCofork.ofπ q0 (kernel.condition q0)) :=
      Abelian.epiIsCokernelOfKernel (s := KernelFork.ofι (kernel.ι q0) (kernel.condition q0))
        (kernelIsKernel q0)
    have hcol : IsColimit (CokernelCofork.ofπ q0 hcomp0) :=
      Cofork.IsColimit.mk _
        (fun s => hcok0.desc (CokernelCofork.ofπ s.π (by
          rw [← cancel_epi q10, comp_zero]
          exact (Category.assoc q10 (kernel.ι q0) s.π).symm.trans (s.condition.trans zero_comp))))
        (fun s => hcok0.fac _ WalkingParallelPair.one)
        (fun s m hm => by
          let cs : CokernelCofork (kernel.ι q0) := CokernelCofork.ofπ s.π (by
            rw [← cancel_epi q10, comp_zero]
            exact (Category.assoc q10 (kernel.ι q0) s.π).symm.trans (s.condition.trans zero_comp))
          change q0 ≫ m = s.π at hm
          have hf0 : q0 ≫ hcok0.desc cs = s.π := hcok0.fac cs WalkingParallelPair.one
          exact (cancel_epi q0).mp (hm.trans hf0.symm))
    let shI {A B : Scheme.Modules.{u} (Spec R)} (e : A ≅ B) :
        (A : SheafOfModules.{u} (Spec R).ringCatSheaf) ≅
          (B : SheafOfModules.{u} (Spec R).ringCatSheaf) :=
      { hom := e.hom, inv := e.inv, hom_inv_id := e.hom_inv_id, inv_hom_id := e.inv_hom_id }
    let shH {A B : Scheme.Modules.{u} (Spec R)} (u : A ⟶ B) :
        (A : SheafOfModules.{u} (Spec R).ringCatSheaf) ⟶
          (B : SheafOfModules.{u} (Spec R).ringCatSheaf) := u
    let f00 := tildeFinsupp (R := R) (N : Type u)
    let f10 := tildeFinsupp (R := R) (K : Type u)
    let f0 := shI f00
    let f1 := shI f10
    let tq0 := shH (tilde.map q0)
    let tq1 := shH (tilde.map q1)
    have ht0 : tq1 ≫ tq0 = 0 := by
      change tilde.map q1 ≫ tilde.map q0 = 0
      rw [← tilde.map_comp, hcomp0, tilde_map_zero]
    let gf : SheafOfModules.free.{u} (R := (Spec R).ringCatSheaf) (N : Type u) ⟶
        (tilde N : SheafOfModules.{u} (Spec R).ringCatSheaf) := f0.inv ≫ tq0
    let ff : SheafOfModules.free.{u} (R := (Spec R).ringCatSheaf) (K : Type u) ⟶
        SheafOfModules.free.{u} (R := (Spec R).ringCatSheaf) (N : Type u) :=
      f1.inv ≫ tq1 ≫ f0.hom
    have hfg : ff ≫ gf = @Zero.zero _
        (@Limits.HasZeroMorphisms.zero (SheafOfModules.{u} (Spec R).ringCatSheaf) _
          (@Preadditive.preadditiveHasZeroMorphisms _ _ inferInstance) _ _) :=
      (Category.assoc f1.inv (tq1 ≫ f0.hom) (f0.inv ≫ tq0)).trans
        ((congrArg (f1.inv ≫ ·)
          ((Category.assoc tq1 f0.hom (f0.inv ≫ tq0)).trans
            ((congrArg (tq1 ≫ ·) (f0.hom_inv_id_assoc tq0)).trans ht0))).trans
          (Limits.comp_zero (f := f10.inv)))
    have hcolT0 := CokernelCofork.mapIsColimit _ hcol (tilde.functor (R := R))
    have mkCond : ∀ (s : CokernelCofork tq1), tilde.map q1 ≫ (s.π : tilde F0 ⟶ s.pt) = 0 :=
      fun s => s.condition
    have hcolT : IsColimit (CokernelCofork.ofπ tq0 ht0) :=
      Cofork.IsColimit.mk _
        (fun s => hcolT0.desc (CokernelCofork.ofπ (f := tilde.map q1) s.π (mkCond s)))
        (fun s => hcolT0.fac (CokernelCofork.ofπ (f := tilde.map q1) s.π (mkCond s))
          WalkingParallelPair.one)
        (fun s m hm => by
          have : Epi (tilde.map q0) := (tilde.functor (R := R)).map_epi q0
          exact (cancel_epi (tilde.map q0)).mp (hm.trans
            (hcolT0.fac (CokernelCofork.ofπ (f := tilde.map q1) s.π (mkCond s))
              WalkingParallelPair.one).symm))
    have hcolF : IsColimit (CokernelCofork.ofπ gf hfg) :=
      IsCokernel.ofIso _ hcolT (CokernelCofork.ofπ gf hfg) f1 f0 (Iso.refl _)
        (f1.hom_inv_id_assoc (tq1 ≫ f0.hom))
        ((f0.hom_inv_id_assoc tq0).trans (Category.comp_id _).symm)
    exact ⟨SheafOfModules.presentationOfIsCokernelFree ff gf hfg hcolF⟩
  let shIso {Y : Scheme.{u}} {A B : Scheme.Modules.{u} Y} (e : A ≅ B) :
      (A : SheafOfModules.{u} Y.ringCatSheaf) ≅ (B : SheafOfModules.{u} Y.ringCatSheaf) :=
    { hom := e.hom, inv := e.inv, hom_inv_id := e.hom_inv_id, inv_hom_id := e.inv_hom_id }
  let trPres {Y : Scheme.{u}} {A B : SheafOfModules.{u} Y.ringCatSheaf}
      (e : A ≅ B) (pr : A.Presentation) : B.Presentation := pr.ofIsIso e.hom
  obtain ⟨prT⟩ := hpres_tilde
  let eJ : (tilde N : SheafOfModules.{u} (Spec R).ringCatSheaf) ≅
      (M.restrict j : SheafOfModules.{u} (Spec R).ringCatSheaf) :=
    shIso (fromTildeΓIso (M.restrict j))
  let prJ : (M.restrict j).Presentation :=
    trPres eJ prT
  have : IsOpenImmersion (e1.inv ≫ U.ι) := inferInstance
  let isoJE : M.restrict j ≅ (M.restrict U.ι).restrict e1.inv :=
    ((Scheme.Modules.restrictFunctorCongr he1.symm) ≪≫
      (Scheme.Modules.restrictFunctorComp e1.inv U.ι)).app M
  let eJE : (M.restrict j : SheafOfModules.{u} (Spec R).ringCatSheaf) ≅
      ((M.restrict U.ι).restrict e1.inv : SheafOfModules.{u} (Spec R).ringCatSheaf) := shIso isoJE
  let prE : ((M.restrict U.ι).restrict e1.inv).Presentation :=
    trPres eJE prJ
  let Fh : SheafOfModules.{u} (Spec R).ringCatSheaf ⥤ SheafOfModules.{u} U.toScheme.ringCatSheaf :=
    Scheme.Modules.restrictFunctor.{u} e1.hom
  have : PreservesColimitsOfSize.{u, u} Fh :=
    (Scheme.Modules.restrictAdjunction e1.hom).leftAdjoint_preservesColimits
  let unitFh : SheafOfModules.unit U.toScheme.ringCatSheaf ≅
      Fh.obj (SheafOfModules.unit (Spec R).ringCatSheaf) :=
    shIso (Scheme.Modules.restrictUnitIso e1.hom).symm
  let prU0 := prE.map Fh unitFh
  let isoU : ((M.restrict U.ι).restrict e1.inv).restrict e1.hom ≅ M.restrict U.ι :=
    ((Scheme.Modules.restrictFunctorComp e1.hom e1.inv).symm ≪≫
      Scheme.Modules.restrictFunctorCongr e1.hom_inv_id ≪≫
      Scheme.Modules.restrictFunctorId).app (M.restrict U.ι)
  let eU : (((M.restrict U.ι).restrict e1.inv).restrict e1.hom :
      SheafOfModules.{u} U.toScheme.ringCatSheaf) ≅
      (M.restrict U.ι : SheafOfModules.{u} U.toScheme.ringCatSheaf) := shIso isoU
  let prU : (M.restrict U.ι).Presentation :=
    trPres eU prU0
  let ov := Scheme.Modules.overEquiv U
  let Gv : SheafOfModules.{u} U.toScheme.ringCatSheaf ⥤
      SheafOfModules.{u} (X.ringCatSheaf.over U) := ov.inverse
  have : PreservesColimitsOfSize.{u, u} Gv :=
    ov.symm.toAdjunction.leftAdjoint_preservesColimits
  let unitX : Scheme.Modules.{u} X := SheafOfModules.unit X.ringCatSheaf
  let unitOv : SheafOfModules.unit (X.ringCatSheaf.over U) ≅
      Gv.obj (SheafOfModules.unit U.toScheme.ringCatSheaf) :=
    (ov.unitIso.app (SheafOfModules.unit (X.ringCatSheaf.over U))) ≪≫
      ov.inverse.mapIso (((Scheme.Modules.overFunctorEquiv U).app unitX) ≪≫
        Scheme.Modules.restrictUnitIso U.ι)
  let prOv0 := prU.map Gv unitOv
  let isoOv : Gv.obj (M.restrict U.ι) ≅ M.over U :=
    ov.inverse.mapIso ((Scheme.Modules.overFunctorEquiv U).symm.app M) ≪≫
      (ov.unitIso.app (M.over U)).symm
  exact (prOv0.ofIsIso isoOv.hom).isQuasicoherent

lemma isQuasicoherent_of_restrict_j0_j1 (M : Scheme.Modules.{u} P1.{u})
    (h0 : (M.restrict j0.{u}).IsQuasicoherent) (h1 : (M.restrict j1.{u}).IsQuasicoherent) :
    M.IsQuasicoherent := by
  have : ∀ b : ULift.{u} Bool, (M.over (cond b.down U1.{u} U0.{u})).IsQuasicoherent := by
    rintro ⟨false | true⟩
    · exact isQuasicoherent_over_of_spec M U0.{u}
        (Proj.basicOpenIsoSpec Grading2 x0 hx0 Nat.one_pos) j0.{u}
        (Proj.basicOpenIsoSpec_inv_ι Grading2 x0 hx0 Nat.one_pos) h0
    · exact isQuasicoherent_over_of_spec M U1.{u}
        (Proj.basicOpenIsoSpec Grading2 x1 hx1 Nat.one_pos) j1.{u}
        (Proj.basicOpenIsoSpec_inv_ι Grading2 x1 hx1 Nat.one_pos) h1
  exact SheafOfModules.IsQuasicoherent.of_coversTop M
    (fun b : ULift.{u} Bool => cond b.down U1.{u} U0.{u}) cover_bool_coversTop.{u}

noncomputable instance preservesFiniteLimits_restrictFunctor {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] : PreservesFiniteLimits (Scheme.Modules.restrictFunctor.{u} f) := by
  constructor
  intro J _ _
  constructor
  intro K
  constructor
  intro c hc
  refine ⟨isLimitOfReflects (Scheme.Modules.toPresheaf X) ?_⟩
  refine evaluationJointlyReflectsLimits _ fun U => ?_
  have h1 : IsLimit ((Scheme.Modules.toPresheaf Y).mapCone c) :=
    isLimitOfPreserves (Scheme.Modules.toPresheaf Y) hc
  exact isLimitOfPreserves ((evaluation Y.Opensᵒᵖ AddCommGrpCat.{u}).obj (op (f ''ᵁ U.unop))) h1

lemma isQuasicoherent_kernel_p1 {M N : Scheme.Modules.{u} P1.{u}} (φ : M ⟶ N)
    [M.IsQuasicoherent] [N.IsQuasicoherent] :
    (kernel φ).IsQuasicoherent := by
  refine isQuasicoherent_of_restrict_j0_j1 (kernel φ) ?_ ?_
  · let e : (kernel φ).restrict j0 ≅ kernel ((Scheme.Modules.restrictFunctor.{u} j0.{u}).map φ) :=
      PreservesKernel.iso (Scheme.Modules.restrictFunctor.{u} j0.{u}) φ
    have hk := isQuasicoherent_kernel_spec ((Scheme.Modules.restrictFunctor.{u} j0.{u}).map φ)
    exact qcoh_of_iso e.symm hk
  · let e : (kernel φ).restrict j1 ≅ kernel ((Scheme.Modules.restrictFunctor.{u} j1.{u}).map φ) :=
      PreservesKernel.iso (Scheme.Modules.restrictFunctor.{u} j1.{u}) φ
    have hk := isQuasicoherent_kernel_spec ((Scheme.Modules.restrictFunctor.{u} j1.{u}).map φ)
    exact qcoh_of_iso e.symm hk

noncomputable instance additive_restrictFunctor {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] : (Scheme.Modules.restrictFunctor.{u} f).Additive :=
  Functor.additive_of_preserves_binary_products _

lemma isQuasicoherent_biprod_p1 (M N : Scheme.Modules.{u} P1.{u})
    [M.IsQuasicoherent] [N.IsQuasicoherent] :
    (M ⊞ N).IsQuasicoherent := by
  refine isQuasicoherent_of_restrict_j0_j1 (M ⊞ N) ?_ ?_
  · let e : (M ⊞ N).restrict j0 ≅ M.restrict j0 ⊞ N.restrict j0 :=
      (mapBiprodIso (Scheme.Modules.restrictFunctor.{u} j0.{u}) M N)
    have hb := isQuasicoherent_biprod_spec (M.restrict j0) (N.restrict j0)
    exact qcoh_of_iso e.symm hb
  · let e : (M ⊞ N).restrict j1 ≅ M.restrict j1 ⊞ N.restrict j1 :=
      (mapBiprodIso (Scheme.Modules.restrictFunctor.{u} j1.{u}) M N)
    have hb := isQuasicoherent_biprod_spec (M.restrict j1) (N.restrict j1)
    exact qcoh_of_iso e.symm hb

instance isOpenImmersion_p0 : IsOpenImmersion p0.{u} := by
  have : IsOpenImmersion (p0 ≫ j0) := p0_comp_j0.symm ▸ inferInstance
  exact IsOpenImmersion.of_comp p0 j0

instance isOpenImmersion_p1 : IsOpenImmersion p1.{u} := by
  have : IsOpenImmersion (p1 ≫ j1) := p1_comp_j1.symm ▸ inferInstance
  exact IsOpenImmersion.of_comp p1 j1

lemma exists_r01_of_eq (z : Spec (CommRingCat.of R0.{u})) (w : Spec (CommRingCat.of R1.{u}))
    (h : j0 z = j1 w) : ∃ pt : Spec (CommRingCat.of R01.{u}), p0 pt = z ∧ p1 pt = w := by
  have h0 : j0 z ∈ U0 := by
    change j0 z ∈ Proj.basicOpen Grading2 x0
    rw [← Proj.opensRange_awayι Grading2 x0 hx0 Nat.one_pos]; exact ⟨z, rfl⟩
  have h1 : j0 z ∈ U1 := by
    change j0 z ∈ Proj.basicOpen Grading2 x1
    rw [h, ← Proj.opensRange_awayι Grading2 x1 hx1 Nat.one_pos]; exact ⟨w, rfl⟩
  have h01 : j0 z ∈ j01.opensRange := by
    rw [Proj.opensRange_awayι Grading2 (x0 * x1) hx01 (Nat.succ_pos 1),
      Proj.basicOpen_mul]
    exact ⟨h0, h1⟩
  rcases h01 with ⟨pt, hpt⟩
  have hp0 : p0 pt = z := j0.isOpenEmbedding.injective <| by
    have hc : j0 (p0 pt) = j01 pt :=
      congrArg (fun k => k.base pt) p0_comp_j0
    exact hc.trans hpt
  have hp1 : p1 pt = w := j1.isOpenEmbedding.injective <| by
    have hc : j1 (p1 pt) = j01 pt :=
      congrArg (fun k => k.base pt) p1_comp_j1
    exact hc.trans (hpt.trans h)
  exact ⟨pt, hp0, hp1⟩

lemma opens_bc_01 (W : (Spec (CommRingCat.of R1.{u})).Opens) :
    j0 ⁻¹ᵁ (j1 ''ᵁ W) = p0 ''ᵁ (p1 ⁻¹ᵁ W) := by
  ext z
  change (∃ w ∈ W, j1 w = j0 z) ↔ ∃ u ∈ W.1.preimage p1, p0 u = z
  constructor
  · rintro ⟨w, hw, hwz⟩
    obtain ⟨pt, rfl, rfl⟩ := exists_r01_of_eq z w hwz.symm
    exact ⟨pt, hw, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    refine ⟨p1 u, hu, ?_⟩
    exact (congrArg (fun k => k.base u) p1_comp_j1).trans
      (congrArg (fun k => k.base u) p0_comp_j0).symm

lemma opens_bc_10 (W : (Spec (CommRingCat.of R0.{u})).Opens) :
    j1 ⁻¹ᵁ (j0 ''ᵁ W) = p1 ''ᵁ (p0 ⁻¹ᵁ W) := by
  ext z
  change (∃ w ∈ W, j0 w = j1 z) ↔ ∃ u ∈ W.1.preimage p0, p1 u = z
  constructor
  · rintro ⟨w, hw, hwz⟩
    obtain ⟨pt, rfl, rfl⟩ := exists_r01_of_eq w z hwz
    exact ⟨pt, hw, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    refine ⟨p0 u, hu, ?_⟩
    exact (congrArg (fun k => k.base u) p0_comp_j0).trans
      (congrArg (fun k => k.base u) p1_comp_j1).symm

lemma ring_bc_eq {S₀ S₁ S₀₁ X : Scheme.{u}}
    (f₀ : S₀ ⟶ X) (f₁ : S₁ ⟶ X) (q₀ : S₀₁ ⟶ S₀) (q₁ : S₀₁ ⟶ S₁)
    [IsOpenImmersion f₀] [IsOpenImmersion f₁] [IsOpenImmersion q₀]
    (hcomm : q₀ ≫ f₀ = q₁ ≫ f₁)
    (hop : ∀ W : S₁.Opens, f₀ ⁻¹ᵁ (f₁ ''ᵁ W) = q₀ ''ᵁ (q₁ ⁻¹ᵁ W))
    (W : S₁.Opens) :
    (f₁.appIso W).inv ≫ f₀.app (f₁ ''ᵁ W) ≫
      S₀.presheaf.map (eqToHom (hop W).symm).op =
    q₁.app W ≫ (q₀.appIso (q₁ ⁻¹ᵁ W)).inv := by
  rw [← cancel_mono (q₀.appIso (q₁ ⁻¹ᵁ W)).hom, Category.assoc, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, Scheme.Hom.appIso_hom']
  have hlhs : f₀.app (f₁ ''ᵁ W) ≫ S₀.presheaf.map (eqToHom (hop W).symm).op ≫
      q₀.appLE (q₀ ''ᵁ (q₁ ⁻¹ᵁ W)) (q₁ ⁻¹ᵁ W) (q₀.preimage_image_eq _).ge =
      (q₀ ≫ f₀).appLE (f₁ ''ᵁ W) (q₁ ⁻¹ᵁ W) (by
        change q₁ ⁻¹ᵁ W ≤ q₀ ⁻¹ᵁ (f₀ ⁻¹ᵁ (f₁ ''ᵁ W))
        rw [hop W, q₀.preimage_image_eq]) := by
    simp [Scheme.Hom.app_eq_appLE, Scheme.Hom.map_appLE, Scheme.Hom.appLE_comp_appLE]
  have hrhs : (f₁.appIso W).hom ≫ q₁.app W =
      (q₁ ≫ f₁).appLE (f₁ ''ᵁ W) (q₁ ⁻¹ᵁ W) (by
        change q₁ ⁻¹ᵁ W ≤ q₁ ⁻¹ᵁ (f₁ ⁻¹ᵁ (f₁ ''ᵁ W))
        rw [f₁.preimage_image_eq]) := by
    simp [Scheme.Hom.appIso_hom', Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
  rw [hlhs, ← cancel_epi (f₁.appIso W).hom, Iso.hom_inv_id_assoc, hrhs]
  have hcongr : ∀ {g₁ g₂ : S₀₁ ⟶ X} (hg : g₁ = g₂) (e₁ : q₁ ⁻¹ᵁ W ≤ g₁ ⁻¹ᵁ (f₁ ''ᵁ W))
      (e₂ : q₁ ⁻¹ᵁ W ≤ g₂ ⁻¹ᵁ (f₁ ''ᵁ W)),
      g₁.appLE (f₁ ''ᵁ W) (q₁ ⁻¹ᵁ W) e₁ = g₂.appLE (f₁ ''ᵁ W) (q₁ ⁻¹ᵁ W) e₂ := by
    intro g₁ g₂ hg _ _; subst hg; rfl
  exact hcongr hcomm _ _

noncomputable def openBaseChangeIso {S₀ S₁ S₀₁ X : Scheme.{u}}
    (f₀ : S₀ ⟶ X) (f₁ : S₁ ⟶ X) (q₀ : S₀₁ ⟶ S₀) (q₁ : S₀₁ ⟶ S₁)
    [IsOpenImmersion f₀] [IsOpenImmersion f₁] [IsOpenImmersion q₀]
    (hcomm : q₀ ≫ f₀ = q₁ ≫ f₁)
    (hop : ∀ W : S₁.Opens, f₀ ⁻¹ᵁ (f₁ ''ᵁ W) = q₀ ''ᵁ (q₁ ⁻¹ᵁ W)) :
    Scheme.Modules.pushforward.{u} f₀ ⋙ Scheme.Modules.restrictFunctor.{u} f₁ ≅
      Scheme.Modules.restrictFunctor.{u} q₀ ⋙ Scheme.Modules.pushforward.{u} q₁ := by
  have := Functor.isContinuous_comp.{u} f₁.opensFunctor (Opens.map f₀.base)
    (Opens.grothendieckTopology S₁) (Opens.grothendieckTopology X)
    (Opens.grothendieckTopology S₀)
  have := Functor.isContinuous_comp.{u} (Opens.map q₁.base) q₀.opensFunctor
    (Opens.grothendieckTopology S₁) (Opens.grothendieckTopology S₀₁)
    (Opens.grothendieckTopology S₀)
  exact SheafOfModules.pushforwardComp _ _ ≪≫
    SheafOfModules.pushforwardNatIso _
      (NatIso.ofComponents (fun W => eqToIso (hop W).symm) fun _ => rfl) ≪≫
    SheafOfModules.pushforwardCongr (by
      ext W x
      exact congr($((ring_bc_eq f₀ f₁ q₀ q₁ hcomm hop W.unop)) x)) ≪≫
    (SheafOfModules.pushforwardComp _ _).symm

structure ChartSetup : Type (u + 1) where
  K : Type u
  fieldK : Field K
  X : Scheme.{u}
  R0 : Type u
  ring0 : CommRing R0
  alg0 : Algebra K R0
  nontrivial_R0 : Nontrivial R0
  R1 : Type u
  ring1 : CommRing R1
  alg1 : Algebra K R1
  R01 : Type u
  ring01 : CommRing R01
  U0 : X.Opens
  U1 : X.Opens
  cover : U0 ⊔ U1 = ⊤
  j0 : Spec (CommRingCat.of R0) ⟶ X
  open_j0 : IsOpenImmersion j0
  j0_range : j0.opensRange = U0
  j1 : Spec (CommRingCat.of R1) ⟶ X
  open_j1 : IsOpenImmersion j1
  j1_range : j1.opensRange = U1
  j01 : Spec (CommRingCat.of R01) ⟶ X
  open_j01 : IsOpenImmersion j01
  ι0Hom : R0 →+* R01
  ι1Hom : R1 →+* R01
  open_p0 : IsOpenImmersion (Spec.map (CommRingCat.ofHom ι0Hom))
  open_p1 : IsOpenImmersion (Spec.map (CommRingCat.ofHom ι1Hom))
  p0_comp_j0 : Spec.map (CommRingCat.ofHom ι0Hom) ≫ j0 = j01
  p1_comp_j1 : Spec.map (CommRingCat.ofHom ι1Hom) ≫ j1 = j01
  opens_bc_01 : ∀ W : (Spec (CommRingCat.of R1)).Opens,
    j0 ⁻¹ᵁ (j1 ''ᵁ W) =
      Spec.map (CommRingCat.ofHom ι0Hom) ''ᵁ (Spec.map (CommRingCat.ofHom ι1Hom) ⁻¹ᵁ W)
  opens_bc_10 : ∀ W : (Spec (CommRingCat.of R0)).Opens,
    j1 ⁻¹ᵁ (j0 ''ᵁ W) =
      Spec.map (CommRingCat.ofHom ι1Hom) ''ᵁ (Spec.map (CommRingCat.ofHom ι0Hom) ⁻¹ᵁ W)
  hqcoh_of_restr : ∀ M : Scheme.Modules.{u} X,
    (M.restrict j0).IsQuasicoherent → (M.restrict j1).IsQuasicoherent → M.IsQuasicoherent
  hqcoh_kernel : ∀ {A B : Scheme.Modules.{u} X} [A.IsQuasicoherent] [B.IsQuasicoherent]
    (g : A ⟶ B), (kernel g).IsQuasicoherent
  hqcoh_biprod : ∀ (A B : Scheme.Modules.{u} X) [A.IsQuasicoherent] [B.IsQuasicoherent],
    (A ⊞ B).IsQuasicoherent
  tElem : R0
  sElem : R1
  t01_mul_s01 : ι0Hom tElem * ι1Hom sElem = 1
  no_global_O_neg1 : ∀ (a : R0) (b : R1), ι0Hom tElem * ι0Hom a = ι1Hom b → a = 0 ∧ b = 0

namespace ChartSetup

instance (D : ChartSetup.{u}) : Field D.K := D.fieldK
instance (D : ChartSetup.{u}) : CommRing D.R0 := D.ring0
instance (D : ChartSetup.{u}) : Algebra D.K D.R0 := D.alg0
instance (D : ChartSetup.{u}) : CommRing D.R1 := D.ring1
instance (D : ChartSetup.{u}) : Algebra D.K D.R1 := D.alg1
instance (D : ChartSetup.{u}) : CommRing D.R01 := D.ring01

noncomputable abbrev p0 (D : ChartSetup.{u}) :
    Spec (CommRingCat.of D.R01) ⟶ Spec (CommRingCat.of D.R0) :=
  Spec.map (CommRingCat.ofHom D.ι0Hom)

noncomputable abbrev p1 (D : ChartSetup.{u}) :
    Spec (CommRingCat.of D.R01) ⟶ Spec (CommRingCat.of D.R1) :=
  Spec.map (CommRingCat.ofHom D.ι1Hom)

instance (D : ChartSetup.{u}) : IsOpenImmersion D.j0 := D.open_j0
instance (D : ChartSetup.{u}) : IsOpenImmersion D.j1 := D.open_j1
instance (D : ChartSetup.{u}) : IsOpenImmersion D.j01 := D.open_j01
instance (D : ChartSetup.{u}) : IsOpenImmersion D.p0 := D.open_p0
instance (D : ChartSetup.{u}) : IsOpenImmersion D.p1 := D.open_p1

noncomputable abbrev t01 (D : ChartSetup.{u}) : D.R01 := D.ι0Hom D.tElem
noncomputable abbrev s01 (D : ChartSetup.{u}) : D.R01 := D.ι1Hom D.sElem

lemma s01_mul_t01 (D : ChartSetup.{u}) : D.s01 * D.t01 = 1 :=
  (mul_comm D.s01 D.t01).trans D.t01_mul_s01

lemma t01_pow_mul_s01_pow (D : ChartSetup.{u}) (m : ℕ) : D.t01 ^ m * D.s01 ^ m = 1 := by
  rw [← mul_pow, D.t01_mul_s01, one_pow]

end ChartSetup

noncomputable def pushCompIso {S₀ S₀₁ X : Scheme.{u}}
    (f₀ : S₀ ⟶ X) (q₀ : S₀₁ ⟶ S₀) (f₀₁ : S₀₁ ⟶ X) (h : q₀ ≫ f₀ = f₀₁) :
    Scheme.Modules.pushforward.{u} q₀ ⋙ Scheme.Modules.pushforward.{u} f₀ ≅
      Scheme.Modules.pushforward.{u} f₀₁ :=
  (Scheme.Modules.pushforwardCongr h.symm ≪≫
    Scheme.Modules.pushforwardComp.{u} q₀ f₀).symm

section AbstractChartProof
variable {D : ChartSetup.{u}}

noncomputable def bc01 :
    Scheme.Modules.pushforward.{u} D.j0 ⋙ Scheme.Modules.restrictFunctor.{u} D.j1 ≅
      Scheme.Modules.restrictFunctor.{u} D.p0 ⋙ Scheme.Modules.pushforward.{u} D.p1 :=
  openBaseChangeIso D.j0 D.j1 D.p0 D.p1 (D.p0_comp_j0.trans D.p1_comp_j1.symm) D.opens_bc_01

noncomputable def bc10 :
    Scheme.Modules.pushforward.{u} D.j1 ⋙ Scheme.Modules.restrictFunctor.{u} D.j0 ≅
      Scheme.Modules.restrictFunctor.{u} D.p1 ⋙ Scheme.Modules.pushforward.{u} D.p0 :=
  openBaseChangeIso D.j1 D.j0 D.p1 D.p0 (D.p1_comp_j1.trans D.p0_comp_j0.symm) D.opens_bc_10

lemma isQuasicoherent_pushforward_j0 (M : Scheme.Modules.{u} (Spec (CommRingCat.of D.R0)))
    [M.IsQuasicoherent] :
    ((Scheme.Modules.pushforward.{u} D.j0).obj M).IsQuasicoherent := by
  refine D.hqcoh_of_restr _ ?_ ?_
  · exact qcoh_of_iso
      ((Scheme.Modules.restrictFunctorAdjCounitIso D.j0).symm.app M) ‹M.IsQuasicoherent›
  · have hp := isQuasicoherent_pushforward_specMap (CommRingCat.ofHom D.ι1Hom) (M.restrict D.p0)
    exact qcoh_of_iso (bc01.symm.app M) hp

lemma isQuasicoherent_pushforward_j1 (M : Scheme.Modules.{u} (Spec (CommRingCat.of D.R1)))
    [M.IsQuasicoherent] :
    ((Scheme.Modules.pushforward.{u} D.j1).obj M).IsQuasicoherent := by
  refine D.hqcoh_of_restr _ ?_ ?_
  · have hp := isQuasicoherent_pushforward_specMap (CommRingCat.ofHom D.ι0Hom) (M.restrict D.p1)
    exact qcoh_of_iso (bc10.symm.app M) hp
  · exact qcoh_of_iso
      ((Scheme.Modules.restrictFunctorAdjCounitIso D.j1).symm.app M) ‹M.IsQuasicoherent›

lemma isQuasicoherent_pushforward_j01 (M : Scheme.Modules.{u} (Spec (CommRingCat.of D.R01)))
    [M.IsQuasicoherent] :
    ((Scheme.Modules.pushforward.{u} D.j01).obj M).IsQuasicoherent := by
  have := isQuasicoherent_pushforward_specMap (CommRingCat.ofHom D.ι0Hom) M
  have h0 := isQuasicoherent_pushforward_j0 ((Scheme.Modules.pushforward.{u} D.p0).obj M)
  exact qcoh_of_iso ((pushCompIso D.j0 D.p0 D.j01 D.p0_comp_j0).app M) h0

/-! ### Part 6: Injective cogenerator `E` of `Qcoh(ℙ¹)` -/

lemma isQuasicoherent_restrict_open {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    (M : Scheme.Modules.{u} Y) [hM : M.IsQuasicoherent] :
    (M.restrict f).IsQuasicoherent := by
  obtain ⟨⟨qd⟩⟩ := hM
  let cov : qd.I → X.Opens := fun i => f ⁻¹ᵁ (qd.X i)
  have hcov : (Opens.grothendieckTopology X).CoversTop cov := by
    rw [Opens.coversTop_iff]
    have hY : (⨆ i, qd.X i : Y.Opens) = ⊤ := (Opens.coversTop_iff _ qd.X).mp qd.coversTop
    refine top_unique fun x _ => ?_
    have hfx : f x ∈ (⨆ i, qd.X i : Y.Opens) := by rw [hY]; trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hfx
    exact Opens.mem_iSup.mpr ⟨i, hi⟩
  have : ∀ i : qd.I, ((M.restrict f).over (cov i)).IsQuasicoherent := fun i => by
    let pr0 := qd.presentation i
    let U : Y.Opens := qd.X i
    let V : X.Opens := f ⁻¹ᵁ U
    let fUV : V.toScheme ⟶ U.toScheme := IsOpenImmersion.lift U.ι (V.ι ≫ f) (by
      rintro _ ⟨v, rfl⟩
      exact ⟨⟨f (V.ι v), v.2⟩, rfl⟩)
    have hfUV : fUV ≫ U.ι = V.ι ≫ f := IsOpenImmersion.lift_fac _ _ _
    have : IsOpenImmersion (V.ι ≫ f) := inferInstance
    have : IsOpenImmersion (fUV ≫ U.ι) := hfUV.symm ▸ inferInstance
    have : IsOpenImmersion fUV := IsOpenImmersion.of_comp fUV U.ι
    let ovU := Scheme.Modules.overEquiv U
    let ovV := Scheme.Modules.overEquiv V
    let G1 : SheafOfModules.{u} (Y.ringCatSheaf.over U) ⥤
        SheafOfModules.{u} U.toScheme.ringCatSheaf := ovU.functor
    have : PreservesColimitsOfSize.{u, u} G1 := ovU.toAdjunction.leftAdjoint_preservesColimits
    let uG1 := (Scheme.Modules.restrictUnitIso U.ι).symm ≪≫
      ((Scheme.Modules.overFunctorEquiv U).symm.app
        (SheafOfModules.unit Y.ringCatSheaf : Scheme.Modules.{u} Y))
    let uG1' : SheafOfModules.unit U.toScheme.ringCatSheaf ≅
        G1.obj (SheafOfModules.unit (Y.ringCatSheaf.over U)) :=
      { hom := uG1.hom, inv := uG1.inv, hom_inv_id := uG1.hom_inv_id, inv_hom_id := uG1.inv_hom_id }
    let pr1 := pr0.map G1 uG1'
    let G2 : SheafOfModules.{u} U.toScheme.ringCatSheaf ⥤
        SheafOfModules.{u} V.toScheme.ringCatSheaf := Scheme.Modules.restrictFunctor.{u} fUV
    have : PreservesColimitsOfSize.{u, u} G2 :=
      (Scheme.Modules.restrictAdjunction fUV).leftAdjoint_preservesColimits
    let uG2 := (Scheme.Modules.restrictUnitIso fUV).symm
    let uG2' : SheafOfModules.unit V.toScheme.ringCatSheaf ≅
        G2.obj (SheafOfModules.unit U.toScheme.ringCatSheaf) :=
      { hom := uG2.hom, inv := uG2.inv, hom_inv_id := uG2.hom_inv_id, inv_hom_id := uG2.inv_hom_id }
    let pr2 := pr1.map G2 uG2'
    let G3 : SheafOfModules.{u} V.toScheme.ringCatSheaf ⥤
        SheafOfModules.{u} (X.ringCatSheaf.over V) := ovV.inverse
    have : PreservesColimitsOfSize.{u, u} G3 := ovV.symm.toAdjunction.leftAdjoint_preservesColimits
    let uG3 : SheafOfModules.unit (X.ringCatSheaf.over V) ≅
        G3.obj (SheafOfModules.unit V.toScheme.ringCatSheaf) :=
      (ovV.unitIso.app _) ≪≫ ovV.inverse.mapIso
        (((Scheme.Modules.overFunctorEquiv V).app
          (SheafOfModules.unit X.ringCatSheaf : Scheme.Modules.{u} X)) ≪≫
          Scheme.Modules.restrictUnitIso V.ι)
    let pr3 := pr2.map G3 uG3
    let eMid : (M.restrict U.ι).restrict fUV ≅ (M.restrict f).restrict V.ι :=
      ((Scheme.Modules.restrictFunctorComp fUV U.ι).symm ≪≫
        Scheme.Modules.restrictFunctorCongr hfUV ≪≫
        Scheme.Modules.restrictFunctorComp V.ι f).app M
    let eTot : G3.obj (G2.obj (G1.obj (M.over U))) ≅ (M.restrict f).over V :=
      ovV.inverse.mapIso ((Scheme.Modules.restrictFunctor.{u} fUV).mapIso
        ((Scheme.Modules.overFunctorEquiv U).app M) ≪≫ eMid ≪≫
        (Scheme.Modules.overFunctorEquiv V).symm.app (M.restrict f)) ≪≫
      (ovV.unitIso.app ((M.restrict f).over V)).symm
    exact (pr3.ofIsIso eTot.hom).isQuasicoherent
  exact SheafOfModules.IsQuasicoherent.of_coversTop (M.restrict f) cov hcov

noncomputable def qcohPushJ0 (I : ModuleCat.{u} (CommRingCat.of D.R0)) : Qcoh D.X :=
  ⟨(Scheme.Modules.pushforward.{u} D.j0).obj (tilde I), isQuasicoherent_pushforward_j0 (tilde I)⟩

noncomputable def qcohPushJ1 (I : ModuleCat.{u} (CommRingCat.of D.R1)) : Qcoh D.X :=
  ⟨(Scheme.Modules.pushforward.{u} D.j1).obj (tilde I), isQuasicoherent_pushforward_j1 (tilde I)⟩

noncomputable def qcohHomPushEquiv {R : CommRingCat.{u}} (j : Spec R ⟶ D.X) [IsOpenImmersion j]
    (I : ModuleCat.{u} R)
    (hq : ((Scheme.Modules.pushforward.{u} j).obj (tilde I)).IsQuasicoherent)
    (G : Qcoh D.X) :
    (G ⟶ (⟨(Scheme.Modules.pushforward.{u} j).obj (tilde I), hq⟩ : Qcoh D.X)) ≃
      ((moduleSpecΓFunctor (R := R)).obj ((Scheme.Modules.restrictFunctor.{u} j).obj G.obj) ⟶ I) :=
  { toFun := fun φ =>
      (moduleSpecΓFunctor (R := R)).map
        (((Scheme.Modules.restrictAdjunction j).homEquiv G.obj (tilde I)).symm φ.hom) ≫
        (tilde.isoTop I).inv
    invFun := fun θ =>
      ObjectProperty.homMk (((Scheme.Modules.restrictAdjunction j).homEquiv G.obj (tilde I))
        ((have := isQuasicoherent_restrict_open j (G.obj : Scheme.Modules.{u} D.X);
          (fromTildeΓIso ((Scheme.Modules.restrictFunctor.{u} j).obj G.obj)).inv) ≫ tilde.map θ))
    left_inv := fun φ => by
      apply ObjectProperty.hom_ext
      have _ := isQuasicoherent_restrict_open j (G.obj : Scheme.Modules.{u} D.X)
      set eG := fromTildeΓIso ((Scheme.Modules.restrictFunctor.{u} j).obj G.obj)
      apply ((Scheme.Modules.restrictAdjunction j).homEquiv G.obj (tilde I)).symm.injective
      change ((Scheme.Modules.restrictAdjunction j).homEquiv G.obj (tilde I)).symm
        (((Scheme.Modules.restrictAdjunction j).homEquiv G.obj (tilde I))
          (eG.inv ≫ tilde.map ((moduleSpecΓFunctor (R := R)).map
            (((Scheme.Modules.restrictAdjunction j).homEquiv G.obj (tilde I)).symm φ.hom) ≫
            (tilde.isoTop I).inv))) =
        ((Scheme.Modules.restrictAdjunction j).homEquiv G.obj (tilde I)).symm φ.hom
      let ψ := ((Scheme.Modules.restrictAdjunction j).homEquiv G.obj (tilde I)).symm φ.hom
      have hnat : tilde.map ((moduleSpecΓFunctor (R := R)).map ψ) ≫ (tilde I).fromTildeΓ =
          eG.hom ≫ ψ := Scheme.Modules.fromTildeΓNatTrans.naturality ψ
      have hfrom : tilde.map (tilde.isoTop I).inv = (tilde I).fromTildeΓ := by
        have ht : tilde.map (tilde.isoTop I).hom ≫ (tilde I).fromTildeΓ = 𝟙 (tilde I) :=
          (tilde.adjunction (R := R)).left_triangle_components I
        let eH : tilde I ≅ tilde ((moduleSpecΓFunctor (R := R)).obj (tilde I)) :=
          (tilde.functor (R := R)).mapIso (tilde.isoTop I)
        exact ((eH.inv_hom_id_assoc (tilde I).fromTildeΓ).symm.trans
          ((congrArg (eH.inv ≫ ·) ht).trans (Category.comp_id eH.inv))).symm
      have hbody : eG.inv ≫ tilde.map ((moduleSpecΓFunctor (R := R)).map ψ ≫
          (tilde.isoTop I).inv) = ψ :=
        eG.inv_comp_eq.mpr ((tilde.map_comp _ _).trans
          ((congrArg (tilde.map ((moduleSpecΓFunctor (R := R)).map ψ) ≫ ·) hfrom).trans hnat))
      exact (Equiv.symm_apply_apply _ _).trans hbody
    right_inv := fun θ => by
      have _ := isQuasicoherent_restrict_open j (G.obj : Scheme.Modules.{u} D.X)
      set eG := fromTildeΓIso ((Scheme.Modules.restrictFunctor.{u} j).obj G.obj)
      change (moduleSpecΓFunctor (R := R)).map
        (((Scheme.Modules.restrictAdjunction j).homEquiv G.obj (tilde I)).symm
          (((Scheme.Modules.restrictAdjunction j).homEquiv G.obj (tilde I))
            (eG.inv ≫ tilde.map θ))) ≫ (tilde.isoTop I).inv = θ
      let M0 : Scheme.Modules.{u} (Spec R) :=
        (Scheme.Modules.restrictFunctor.{u} j).obj G.obj
      have h0 : (tilde.isoTop ((moduleSpecΓFunctor (R := R)).obj M0)).hom ≫
          (moduleSpecΓFunctor (R := R)).map (tilde.map θ) = θ ≫ (tilde.isoTop I).hom :=
        ModuleCat.hom_ext (LinearMap.ext fun m =>
          ConcreteCategory.congr_hom (tilde.toOpen_map_app θ ⊤) m)
      have h1 : (moduleSpecΓFunctor (R := R)).map (tilde.map θ) ≫ (tilde.isoTop I).inv =
          (tilde.isoTop ((moduleSpecΓFunctor (R := R)).obj M0)).inv ≫ θ :=
        (Iso.comp_inv_eq _).mpr (((Iso.eq_inv_comp _).mpr h0).trans (Category.assoc _ _ _).symm)
      have hrt : (tilde.isoTop ((moduleSpecΓFunctor (R := R)).obj M0)).hom ≫
          (moduleSpecΓFunctor (R := R)).map eG.hom = 𝟙 _ :=
        (tilde.adjunction (R := R)).right_triangle_components M0
      have h2 : (moduleSpecΓFunctor (R := R)).map eG.inv ≫
          (tilde.isoTop ((moduleSpecΓFunctor (R := R)).obj M0)).inv = 𝟙 _ := by
        let eM := (moduleSpecΓFunctor (R := R)).mapIso eG
        have heq : (tilde.isoTop ((moduleSpecΓFunctor (R := R)).obj M0)).hom = eM.inv :=
          ((Iso.eq_comp_inv eM).mpr hrt).trans (Category.id_comp eM.inv)
        exact (Iso.comp_inv_eq _).mpr ((Category.id_comp _).trans heq.symm)
      have hstep1 := congrArg (fun z => (moduleSpecΓFunctor (R := R)).map z ≫
        (tilde.isoTop I).inv)
        (((Scheme.Modules.restrictAdjunction j).homEquiv G.obj (tilde I)).symm_apply_apply
          (eG.inv ≫ tilde.map θ))
      have hstep2 : (moduleSpecΓFunctor (R := R)).map (eG.inv ≫ tilde.map θ) ≫
          (tilde.isoTop I).inv = θ :=
        (congrArg (· ≫ (tilde.isoTop I).inv)
          ((moduleSpecΓFunctor (R := R)).map_comp eG.inv (tilde.map θ))).trans
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h1).trans
            ((Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ θ) h2).trans (Category.id_comp θ)))))
      exact hstep1.trans hstep2 }

lemma qcohHomPushEquiv_comp {R : CommRingCat.{u}} (j : Spec R ⟶ D.X) [IsOpenImmersion j]
    (I : ModuleCat.{u} R)
    (hq : ((Scheme.Modules.pushforward.{u} j).obj (tilde I)).IsQuasicoherent)
    {A B : Qcoh D.X} (f : A ⟶ B)
    (φ : B ⟶ ⟨(Scheme.Modules.pushforward.{u} j).obj (tilde I), hq⟩) :
    qcohHomPushEquiv j I hq A (f ≫ φ) =
      (moduleSpecΓFunctor (R := R)).map ((Scheme.Modules.restrictFunctor.{u} j).map f.hom) ≫
        qcohHomPushEquiv j I hq B φ := by
  dsimp [qcohHomPushEquiv]
  have hn := Adjunction.homEquiv_naturality_left_symm (Scheme.Modules.restrictAdjunction j)
    f.hom φ.hom
  have hm := (moduleSpecΓFunctor (R := R)).map_comp
    ((Scheme.Modules.restrictFunctor.{u} j).map f.hom)
    (((Scheme.Modules.restrictAdjunction j).homEquiv B.obj (tilde I)).symm φ.hom)
  exact (congrArg (fun x => (moduleSpecΓFunctor (R := R)).map x ≫ (tilde.isoTop I).inv) hn).trans
    ((congrArg (· ≫ (tilde.isoTop I).inv) hm).trans (Category.assoc _ _ _))

lemma mono_hom_of_mono_qcoh {A B : Qcoh D.X} (f : A ⟶ B) [Mono f] : Mono f.hom := by
  let K : Qcoh D.X := ⟨kernel f.hom, D.hqcoh_kernel f.hom⟩
  let ι : K ⟶ A := ObjectProperty.homMk (kernel.ι f.hom)
  have h0 : ι ≫ f = 0 := ObjectProperty.hom_ext _ (kernel.condition f.hom)
  have hι : ι = 0 := (cancel_mono f).mp (h0.trans zero_comp.symm)
  have hι0 : kernel.ι f.hom = 0 := congrArg InducedCategory.Hom.hom hι
  refine Preadditive.mono_of_cancel_zero f.hom fun {Z} h hh => ?_
  rw [← kernel.lift_ι f.hom h hh, hι0, comp_zero]

lemma injective_push {R : CommRingCat.{u}} (j : Spec R ⟶ D.X) [IsOpenImmersion j]
    (I : ModuleCat.{u} R) (hI : Injective I)
    (hq : ((Scheme.Modules.pushforward.{u} j).obj (tilde I)).IsQuasicoherent) :
    Injective (⟨(Scheme.Modules.pushforward.{u} j).obj (tilde I), hq⟩ : Qcoh D.X) := by
  refine ⟨fun {A B} g f hf => ?_⟩
  have hmf : @Mono (Scheme.Modules.{u} D.X) _ A.obj B.obj f.hom := mono_hom_of_mono_qcoh f
  have : Mono ((Scheme.Modules.restrictFunctor.{u} j).map f.hom) := by
    have : @Mono (Scheme.Modules.{u} D.X) _ A.obj B.obj f.hom := hmf
    exact (Scheme.Modules.restrictFunctor.{u} j).map_mono f.hom
  have hmΓ : Mono ((moduleSpecΓFunctor (R := R)).map
      ((Scheme.Modules.restrictFunctor.{u} j).map f.hom)) := by
    let u := (Scheme.Modules.restrictFunctor.{u} j).map f.hom
    rw [ModuleCat.mono_iff_injective]
    intro s₁ s₂ hs
    suffices h0 : ∀ s : Γ(((Scheme.Modules.restrictFunctor.{u} j).obj A.obj), ⊤),
        (u.app ⊤) s = 0 → s = 0 from
      sub_eq_zero.mp (h0 (s₁ - s₂) (by
        change ((moduleSpecΓFunctor (R := R)).map u).hom (s₁ - s₂) = 0
        rw [map_sub, hs, sub_self]))
    intro s hs0
    have hl1 := isLimitOfPreserves (Scheme.Modules.toPresheaf (Spec R)) (kernelIsKernel u)
    have hl2 := isLimitOfPreserves
      ((evaluation (Spec R).Opensᵒᵖ AddCommGrpCat.{u}).obj (op ⊤)) hl1
    let g0 : AddCommGrpCat.of (ULift.{u} ℤ) ⟶
        ((Scheme.Modules.restrictFunctor.{u} j).obj A.obj).presheaf.obj (op ⊤) :=
      AddCommGrpCat.ofHom
        { toFun := fun n => n.down • s
          map_zero' := zero_zsmul _
          map_add' := fun a b => add_zsmul _ a.down b.down }
    have hg0 : g0 ≫ u.app ⊤ = 0 := by
      ext n; change (u.app ⊤) (n.down • s) = 0; rw [map_zsmul, hs0, smul_zero]
    let c0 : Cone (parallelPair u 0 ⋙ Scheme.Modules.toPresheaf (Spec R) ⋙
        (evaluation (Spec R).Opensᵒᵖ AddCommGrpCat.{u}).obj (op ⊤)) :=
      { pt := AddCommGrpCat.of (ULift.{u} ℤ)
        π :=
          { app := fun p => WalkingParallelPair.casesOn p g0 0
            naturality := fun {p₁ p₂} k => by
              cases k
              · exact (Category.id_comp _).trans hg0.symm
              · exact (Category.id_comp _).trans comp_zero.symm
              · cases p₁ <;> exact (Category.id_comp _).trans (Category.comp_id _).symm } }
    have hfac := hl2.fac c0 WalkingParallelPair.zero
    have hki : kernel.ι u = 0 := (cancel_mono u).mp ((kernel.condition u).trans zero_comp.symm)
    have hka : (kernel.ι u).app ⊤ = 0 := by rw [hki]; rfl
    have hg0z : g0 = 0 :=
      (show hl2.lift c0 ≫ (kernel.ι u).app ⊤ = g0 from hfac).symm.trans
        ((congrArg (hl2.lift c0 ≫ ·) hka).trans comp_zero)
    have h1 := ConcreteCategory.congr_hom hg0z ⟨1⟩
    change (1 : ℤ) • s = 0 at h1
    rwa [one_zsmul] at h1
  let g' := qcohHomPushEquiv j I hq A g
  let h' := @Injective.factorThru _ _ I _ _ hI g' _ hmΓ
  have hh' : (moduleSpecΓFunctor (R := R)).map
      ((Scheme.Modules.restrictFunctor.{u} j).map f.hom) ≫ h' = g' :=
    @Injective.comp_factorThru _ _ I _ _ hI g' _ hmΓ
  refine ⟨(qcohHomPushEquiv j I hq B).symm h', ?_⟩
  apply (qcohHomPushEquiv j I hq A).injective
  rw [qcohHomPushEquiv_comp, Equiv.apply_symm_apply, hh']

noncomputable def E0 : Qcoh D.X := qcohPushJ0 (coindMod D.K D.R0)
noncomputable def E1 : Qcoh D.X := qcohPushJ1 (coindMod D.K D.R1)

noncomputable def Eqcoh : Qcoh D.X :=
  ⟨E0.obj ⊞ E1.obj, D.hqcoh_biprod E0.obj E1.obj⟩

lemma Eqcoh_isInjectiveCogenerator : IsInjectiveCogenerator (Eqcoh (D := D)) := by
  have hI0 : Injective E0 :=
    injective_push D.j0 (coindMod D.K D.R0) (coindMod_injective D.K D.R0) E0.property
  have hI1 : Injective E1 :=
    injective_push D.j1 (coindMod D.K D.R1) (coindMod_injective D.K D.R1) E1.property
  let inl : E0 (D := D) ⟶ Eqcoh (D := D) := ObjectProperty.homMk biprod.inl
  let inr : E1 (D := D) ⟶ Eqcoh (D := D) := ObjectProperty.homMk biprod.inr
  let fst : Eqcoh (D := D) ⟶ E0 (D := D) := ObjectProperty.homMk biprod.fst
  let snd : Eqcoh (D := D) ⟶ E1 (D := D) := ObjectProperty.homMk biprod.snd
  constructor
  · refine ⟨fun {A B} g f hf => ?_⟩
    obtain ⟨h0, hh0⟩ := hI0.factors (g ≫ fst) f
    obtain ⟨h1, hh1⟩ := hI1.factors (g ≫ snd) f
    refine ⟨ObjectProperty.homMk (biprod.lift h0.hom h1.hom), ?_⟩
    apply ObjectProperty.hom_ext
    apply biprod.hom_ext
    · change f.hom ≫ biprod.lift h0.hom h1.hom ≫ biprod.fst = (g ≫ fst).hom
      rw [biprod.lift_fst]; exact congrArg InducedCategory.Hom.hom hh0
    · change f.hom ≫ biprod.lift h0.hom h1.hom ≫ biprod.snd = (g ≫ snd).hom
      rw [biprod.lift_snd]; exact congrArg InducedCategory.Hom.hom hh1
  · intro G hG
    by_cases hz0 : ¬ IsZero ((moduleSpecΓFunctor (R := CommRingCat.of D.R0)).obj
      ((Scheme.Modules.restrictFunctor.{u} D.j0).obj G.obj))
    · obtain ⟨ψ, hψ⟩ := coindMod_cogenerates D.K D.R0 _ hz0
      let φ0 : G ⟶ E0 := (qcohHomPushEquiv D.j0 _ E0.property G).symm ψ
      refine ⟨φ0 ≫ inl, fun h0 => hψ ?_⟩
      have hφ0 : φ0 = 0 := by
        have := congrArg (· ≫ fst) h0
        have hid : inl ≫ fst = 𝟙 E0 := ObjectProperty.hom_ext _ biprod.inl_fst
        simpa [Category.assoc, hid] using this
      have hq := congrArg (qcohHomPushEquiv D.j0 _ E0.property G) hφ0
      rw [Equiv.apply_symm_apply] at hq
      refine hq.trans ?_
      dsimp [qcohHomPushEquiv]
      let z0 : (G.obj : Scheme.Modules.{u} D.X) ⟶ E0.obj := 0
      have hz : ((Scheme.Modules.restrictAdjunction D.j0).homEquiv G.obj _).symm z0 = 0 := by
        exact (congrArg (fun k => k ≫ _)
          ((Scheme.Modules.restrictFunctor.{u} D.j0).map_zero G.obj E0.obj)).trans zero_comp
      have hmz : (moduleSpecΓFunctor (R := CommRingCat.of D.R0)).map
          (0 : ((Scheme.Modules.restrictFunctor.{u} D.j0).obj G.obj) ⟶
            tilde (coindMod D.K D.R0)) = 0 :=
        ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
      rw [hz, hmz]; exact zero_comp
    · rw [not_not] at hz0
      by_cases hz1 : ¬ IsZero ((moduleSpecΓFunctor (R := CommRingCat.of D.R1)).obj
        ((Scheme.Modules.restrictFunctor.{u} D.j1).obj G.obj))
      · obtain ⟨ψ, hψ⟩ := coindMod_cogenerates D.K D.R1 _ hz1
        let φ1 : G ⟶ E1 := (qcohHomPushEquiv D.j1 _ E1.property G).symm ψ
        refine ⟨φ1 ≫ inr, fun h0 => hψ ?_⟩
        have hφ1 : φ1 = 0 := by
          have := congrArg (· ≫ snd) h0
          have hid : inr ≫ snd = 𝟙 E1 := ObjectProperty.hom_ext _ biprod.inr_snd
          simpa [Category.assoc, hid] using this
        have hq := congrArg (qcohHomPushEquiv D.j1 _ E1.property G) hφ1
        rw [Equiv.apply_symm_apply] at hq
        refine hq.trans ?_
        dsimp [qcohHomPushEquiv]
        let z1 : (G.obj : Scheme.Modules.{u} D.X) ⟶ E1.obj := 0
        have hz : ((Scheme.Modules.restrictAdjunction D.j1).homEquiv G.obj _).symm z1 = 0 := by
          exact (congrArg (fun k => k ≫ _)
            ((Scheme.Modules.restrictFunctor.{u} D.j1).map_zero G.obj E1.obj)).trans zero_comp
        have hmz : (moduleSpecΓFunctor (R := CommRingCat.of D.R1)).map
            (0 : ((Scheme.Modules.restrictFunctor.{u} D.j1).obj G.obj) ⟶
              tilde (coindMod D.K D.R1)) = 0 :=
          ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
        rw [hz, hmz]; exact zero_comp
      · rw [not_not] at hz1
        exfalso
        apply hG
        rw [IsZero.iff_id_eq_zero]
        apply ObjectProperty.hom_ext
        have hr0 : IsZero ((Scheme.Modules.restrictFunctor.{u} D.j0).obj G.obj) :=
          IsZero.of_iso ((tilde.functor _).map_isZero hz0)
            (have := isQuasicoherent_restrict_open D.j0 (G.obj : Scheme.Modules.{u} D.X);
              (fromTildeΓIso ((Scheme.Modules.restrictFunctor.{u} D.j0).obj G.obj)).symm)
        have hr1 : IsZero ((Scheme.Modules.restrictFunctor.{u} D.j1).obj G.obj) :=
          IsZero.of_iso ((tilde.functor _).map_isZero hz1)
            (have := isQuasicoherent_restrict_open D.j1 (G.obj : Scheme.Modules.{u} D.X);
              (fromTildeΓIso ((Scheme.Modules.restrictFunctor.{u} D.j1).obj G.obj)).symm)
        let G' : Scheme.Modules.{u} D.X := G.obj
        refine Scheme.Modules.hom_ext (𝟙 G') 0 fun W => ?_
        ext s
        refine section_eq_zero_of_germ_zero G' W s fun x hxW => ?_
        have hx : x ∈ D.U0 ∨ x ∈ D.U1 := by
          have : x ∈ (D.U0 ⊔ D.U1 : D.X.Opens) := by rw [D.cover]; trivial
          exact this
        rcases hx with hx0' | hx1'
        · have hrg : x ∈ D.j0.opensRange := by rwa [D.j0_range]
          rcases hrg with ⟨y, rfl⟩
          let e := (Scheme.Modules.restrictStalkNatIso D.j0 y).app G.obj
          have hst : IsZero (((Scheme.Modules.toPresheaf D.X).obj G.obj).stalk (D.j0 y)) :=
            IsZero.of_iso (by
              rw [IsZero.iff_id_eq_zero]
              have hid0 : 𝟙 ((Scheme.Modules.restrictFunctor.{u} D.j0).obj G.obj) = 0 :=
                hr0.eq_zero_of_src _
              let St0 := Scheme.Modules.toPresheaf (Spec (CommRingCat.of D.R0)) ⋙
                TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y
              exact (St0.map_id _).symm.trans
                ((congrArg St0.map hid0).trans (stalk_map_zero y))) e.symm
          have hz : TopCat.Presheaf.germ ((Scheme.Modules.toPresheaf D.X).obj G.obj) W
              (D.j0 y) hxW = 0 := hst.eq_zero_of_tgt _
          exact ConcreteCategory.congr_hom hz s
        · have hrg : x ∈ D.j1.opensRange := by rwa [D.j1_range]
          rcases hrg with ⟨y, rfl⟩
          let e := (Scheme.Modules.restrictStalkNatIso D.j1 y).app G.obj
          have hst : IsZero (((Scheme.Modules.toPresheaf D.X).obj G.obj).stalk (D.j1 y)) :=
            IsZero.of_iso (by
              rw [IsZero.iff_id_eq_zero]
              have hid1 : 𝟙 ((Scheme.Modules.restrictFunctor.{u} D.j1).obj G.obj) = 0 :=
                hr1.eq_zero_of_src _
              let St1 := Scheme.Modules.toPresheaf (Spec (CommRingCat.of D.R1)) ⋙
                TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y
              exact (St1.map_id _).symm.trans
                ((congrArg St1.map hid1).trans (stalk_map_zero y))) e.symm
          have hz : TopCat.Presheaf.germ ((Scheme.Modules.toPresheaf D.X).obj G.obj) W
              (D.j1 y) hxW = 0 := hst.eq_zero_of_tgt _
          exact ConcreteCategory.congr_hom hz s

/-! ### Part 7: Twisting sheaves `𝒪(-m)` via Cech kernels and Euler exact sequence -/

noncomputable abbrev freeMod (R : Type u) [CommRing R] : ModuleCat.{u} (CommRingCat.of R) :=
  ModuleCat.of (CommRingCat.of R) R

noncomputable def mulHom {R : Type u} [CommRing R] (c : R) : freeMod R ⟶ freeMod R :=
  ModuleCat.ofHom (LinearMap.mulLeft R c)

noncomputable def sTopOf {S : Type u} [CommRing S] (x : S) :
    Γ(tilde (freeMod S), ⊤) :=
  (tilde.isoTop (freeMod S)).hom x

lemma sTopOf_add {S : Type u} [CommRing S] (x y : S) :
    sTopOf (x + y) = sTopOf x + sTopOf y := map_add _ x y

lemma sTopOf_neg {S : Type u} [CommRing S] (x : S) :
    sTopOf (-x) = -sTopOf x := map_neg _ x

lemma sTopOf_zero {S : Type u} [CommRing S] :
    sTopOf (0 : S) = 0 := map_zero _

lemma sTopOf_mul {S : Type u} [CommRing S] (r x : S) :
    (((Spec (CommRingCat.of S)).presheaf.map (⊤ : (Spec (.of S)).Opens).leTop.op)
      ((Scheme.ΓSpecIso (.of S)).inv r)) • sTopOf x = sTopOf (r * x) := by
  rw [← Scheme.Modules.smul_Spec_def]
  exact ((tilde.toOpen (freeMod S) ⊤).hom.map_smul r x).symm

lemma sTopOf_injective {S : Type u} [CommRing S] :
    Function.Injective (sTopOf (S := S)) :=
  (ConcreteCategory.bijective_of_isIso (tilde.isoTop (freeMod S)).hom).1

noncomputable def ringPushMod {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (c : S) :
    freeMod R ⟶ (moduleSpecΓFunctor (R := CommRingCat.of R)).obj
      ((Scheme.Modules.pushforward.{u} (Spec.map (CommRingCat.ofHom φ))).obj
        (tilde (freeMod S))) :=
  let R' := CommRingCat.of R
  let T : ModuleCat.{u} R' :=
    (moduleSpecΓFunctor (R := R')).obj
      ((Scheme.Modules.pushforward.{u} (Spec.map (CommRingCat.ofHom φ))).obj (tilde (freeMod S)))
  let fn : (freeMod R : Type u) →ₗ[R'] (T : Type u) :=
    { toFun := fun r : R =>
        show Γ(tilde (freeMod S), Spec.map (CommRingCat.ofHom φ) ⁻¹ᵁ ⊤) from sTopOf (φ r * c)
      map_add' := fun r₁ r₂ : R => by
        change sTopOf (φ (r₁ + r₂) * c) = sTopOf (φ r₁ * c) + sTopOf (φ r₂ * c)
        rw [map_add, add_mul, sTopOf_add]
      map_smul' := fun r₁ r₂ : R => by
        have hcomm : (Scheme.ΓSpecIso R').inv ≫ (Spec.map (CommRingCat.ofHom φ)).appTop =
            CommRingCat.ofHom φ ≫ (Scheme.ΓSpecIso (CommRingCat.of S)).inv := by
          rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
          exact Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φ)
        have hr := ConcreteCategory.congr_hom hcomm r₁
        have hmR : ((Spec R').presheaf.map (⊤ : (Spec R').Opens).leTop.op)
            ((Scheme.ΓSpecIso R').inv r₁) = (Scheme.ΓSpecIso R').inv r₁ :=
          ConcreteCategory.congr_hom ((Spec R').presheaf.map_id (op ⊤)) _
        have hmS : ((Spec (CommRingCat.of S)).presheaf.map (⊤ : (Spec (.of S)).Opens).leTop.op)
            ((Scheme.ΓSpecIso (.of S)).inv (φ r₁)) = (Scheme.ΓSpecIso (.of S)).inv (φ r₁) :=
          ConcreteCategory.congr_hom ((Spec (CommRingCat.of S)).presheaf.map_id (op ⊤)) _
        have hsm : sTopOf (φ (r₁ * r₂) * c) =
            ((Scheme.ΓSpecIso (.of S)).inv (φ r₁)) • sTopOf (φ r₂ * c) := by
          rw [map_mul, mul_assoc, ← sTopOf_mul (φ r₁) (φ r₂ * c), hmS]
        have hlhs : (((Spec.map (CommRingCat.ofHom φ)).appTop)
            (((Spec R').presheaf.map (⊤ : (Spec R').Opens).leTop.op)
              ((Scheme.ΓSpecIso R').inv r₁))) = (Scheme.ΓSpecIso (.of S)).inv (φ r₁) := by
          rw [hmR]; exact hr
        exact hsm.trans (congrArg (fun z : Γ(Spec (.of S), ⊤) => z • sTopOf (φ r₂ * c)) hlhs.symm) }
  @ModuleCat.ofHom R' _ (freeMod R) (T : Type u) _ _ _ T.isModule fn

noncomputable def ringPushTilde {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (c : S) :
    tilde (freeMod R) ⟶
      (Scheme.Modules.pushforward.{u} (Spec.map (CommRingCat.ofHom φ))).obj (tilde (freeMod S)) :=
  ((tilde.adjunction (R := CommRingCat.of R)).homEquiv (freeMod R)
    ((Scheme.Modules.pushforward.{u} (Spec.map (CommRingCat.ofHom φ))).obj
      (tilde (freeMod S)))).symm (ringPushMod φ c)

lemma mulHom_ringPushTilde {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (a : R) (c : S) :
    tilde.map (mulHom a) ≫ ringPushTilde φ c = ringPushTilde φ (φ a * c) := by
  let R' := CommRingCat.of R
  let adj := tilde.adjunction (R := R')
  let Y : Scheme.Modules.{u} (Spec R') :=
    (Scheme.Modules.pushforward.{u} (Spec.map (CommRingCat.ofHom φ))).obj (tilde (freeMod S))
  have heq : mulHom a ≫ ringPushMod φ c = ringPushMod φ (φ a * c) :=
    ModuleCat.hom_ext (LinearMap.ext fun r : R => by
      change sTopOf (φ (a * r) * c) = sTopOf (φ r * (φ a * c))
      exact congrArg sTopOf (by rw [map_mul]; ring))
  unfold ringPushTilde
  rw [← heq]
  exact (adj.homEquiv_naturality_left_symm (mulHom a) (ringPushMod φ c)).symm

lemma ringPushTilde_mulHom {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (c d : S) :
    ringPushTilde φ c ≫
      (Scheme.Modules.pushforward.{u} (Spec.map (CommRingCat.ofHom φ))).map (tilde.map (mulHom d)) =
    ringPushTilde φ (d * c) := by
  let R' := CommRingCat.of R
  let adj := tilde.adjunction (R := R')
  let g :=
    (Scheme.Modules.pushforward.{u} (Spec.map (CommRingCat.ofHom φ))).map (tilde.map (mulHom d))
  have heq : ringPushMod φ c ≫ (moduleSpecΓFunctor (R := R')).map g = ringPushMod φ (d * c) :=
    ModuleCat.hom_ext (LinearMap.ext fun r : R => by
      have ht := ConcreteCategory.congr_hom (tilde.toOpen_map_app (mulHom d) ⊤) (φ r * c)
      change ((tilde.map (mulHom d)).app ⊤) (sTopOf (φ r * c)) = sTopOf (d * (φ r * c)) at ht
      exact ht.trans (congrArg sTopOf (by ring)))
  unfold ringPushTilde
  rw [← heq]
  exact (adj.homEquiv_naturality_right_symm (ringPushMod φ c) g).symm

lemma ringPushTilde_add {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (c₁ c₂ : S) :
    ringPushTilde φ c₁ + ringPushTilde φ c₂ = ringPushTilde φ (c₁ + c₂) := by
  let R' := CommRingCat.of R
  let adj := tilde.adjunction (R := R')
  let Y : Scheme.Modules.{u} (Spec R') :=
    (Scheme.Modules.pushforward.{u} (Spec.map (CommRingCat.ofHom φ))).obj (tilde (freeMod S))
  have hmap : ringPushMod φ c₁ + ringPushMod φ c₂ = ringPushMod φ (c₁ + c₂) :=
    ModuleCat.hom_ext (LinearMap.ext fun r : R => by
      change sTopOf (φ r * c₁) + sTopOf (φ r * c₂) = sTopOf (φ r * (c₁ + c₂))
      rw [mul_add, sTopOf_add])
  unfold ringPushTilde
  rw [← hmap]
  change tilde.map (ringPushMod φ c₁) ≫ adj.counit.app Y +
      tilde.map (ringPushMod φ c₂) ≫ adj.counit.app Y =
    tilde.map (ringPushMod φ c₁ + ringPushMod φ c₂) ≫ adj.counit.app Y
  have : (tilde.functor (R := R')).IsLeftAdjoint := adj.isLeftAdjoint
  have : Functor.PreservesZeroMorphisms (tilde.functor (R := R')) :=
    ⟨fun X Y => tilde_map_zero X Y⟩
  have : PreservesBinaryBiproducts (tilde.functor (R := R')) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts (tilde.functor (R := R'))
  have : (tilde.functor (R := R')).Additive :=
    Functor.additive_of_preservesBinaryBiproducts (tilde.functor (R := R'))
  exact ((congrArg (· ≫ adj.counit.app Y)
    ((tilde.functor (R := R')).map_add (f := ringPushMod φ c₁) (g := ringPushMod φ c₂))).trans
      (Preadditive.add_comp _ _ _ _ _ _)).symm

lemma ringPushTilde_zero {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) :
    ringPushTilde φ (0 : S) = 0 := by
  let R' := CommRingCat.of R
  let adj := tilde.adjunction (R := R')
  let Y : Scheme.Modules.{u} (Spec R') :=
    (Scheme.Modules.pushforward.{u} (Spec.map (CommRingCat.ofHom φ))).obj (tilde (freeMod S))
  have hz : ringPushMod φ (0 : S) = 0 :=
    ModuleCat.hom_ext (LinearMap.ext fun r : R => by
      change sTopOf (φ r * 0) = 0; rw [mul_zero, sTopOf_zero])
  change tilde.map (ringPushMod φ 0) ≫ adj.counit.app Y = 0
  rw [hz, tilde_map_zero]; exact zero_comp

noncomputable abbrev C0 : Scheme.Modules.{u} D.X :=
  (Scheme.Modules.pushforward.{u} D.j0).obj (tilde (freeMod D.R0))
noncomputable abbrev C1 : Scheme.Modules.{u} D.X :=
  (Scheme.Modules.pushforward.{u} D.j1).obj (tilde (freeMod D.R1))
noncomputable abbrev C01 : Scheme.Modules.{u} D.X :=
  (Scheme.Modules.pushforward.{u} D.j01).obj (tilde (freeMod D.R01))

noncomputable def pushIso0 :
    Scheme.Modules.pushforward.{u} D.p0 ⋙ Scheme.Modules.pushforward.{u} D.j0 ≅
      Scheme.Modules.pushforward.{u} D.j01 :=
  pushCompIso D.j0 D.p0 D.j01 D.p0_comp_j0

noncomputable def pushIso1 :
    Scheme.Modules.pushforward.{u} D.p1 ⋙ Scheme.Modules.pushforward.{u} D.j1 ≅
      Scheme.Modules.pushforward.{u} D.j01 :=
  pushCompIso D.j1 D.p1 D.j01 D.p1_comp_j1

noncomputable def c0To01 (c : D.R01) : C0 (D := D) ⟶ C01 (D := D) :=
  (Scheme.Modules.pushforward.{u} D.j0).map (ringPushTilde D.ι0Hom c) ≫
    pushIso0.hom.app (tilde (freeMod D.R01))

noncomputable def c1To01 (c : D.R01) : C1 (D := D) ⟶ C01 (D := D) :=
  (Scheme.Modules.pushforward.{u} D.j1).map (ringPushTilde D.ι1Hom c) ≫
    pushIso1.hom.app (tilde (freeMod D.R01))

noncomputable def c0End (a : D.R0) : C0 (D := D) ⟶ C0 (D := D) :=
  (Scheme.Modules.pushforward.{u} D.j0).map (tilde.map (mulHom a))

noncomputable def c1End (b : D.R1) : C1 (D := D) ⟶ C1 (D := D) :=
  (Scheme.Modules.pushforward.{u} D.j1).map (tilde.map (mulHom b))

noncomputable def c01End (d : D.R01) : C01 (D := D) ⟶ C01 (D := D) :=
  (Scheme.Modules.pushforward.{u} D.j01).map (tilde.map (mulHom d))

lemma c0End_c0To01 (a : D.R0) (c : D.R01) :
    c0End a ≫ c0To01 c = c0To01 (D.ι0Hom a * c) := by
  simp only [c0End, c0To01, ← Category.assoc, ← Functor.map_comp, mulHom_ringPushTilde]

lemma c1End_c1To01 (b : D.R1) (c : D.R01) :
    c1End b ≫ c1To01 c = c1To01 (D.ι1Hom b * c) := by
  simp only [c1End, c1To01, ← Category.assoc, ← Functor.map_comp, mulHom_ringPushTilde]

lemma c0To01_c01End (c d : D.R01) :
    c0To01 c ≫ c01End d = c0To01 (d * c) := by
  simp only [c0To01, c01End, Category.assoc, ← pushIso0.hom.naturality]
  rw [Functor.comp_map, ← (Scheme.Modules.pushforward.{u} D.j0).map_comp_assoc,
    ringPushTilde_mulHom]

lemma c1To01_c01End (c d : D.R01) :
    c1To01 c ≫ c01End d = c1To01 (d * c) := by
  simp only [c1To01, c01End, Category.assoc, ← pushIso1.hom.naturality]
  rw [Functor.comp_map, ← (Scheme.Modules.pushforward.{u} D.j1).map_comp_assoc,
    ringPushTilde_mulHom]

noncomputable def cechDiff (m : ℕ) : C0 (D := D) ⊞ C1 (D := D) ⟶ C01 (D := D) :=
  biprod.desc (c0To01 (D.t01 ^ m)) (c1To01 (-1))

noncomputable abbrev lineMod (m : ℕ) : Scheme.Modules.{u} D.X := kernel (cechDiff (D := D) m)

lemma lineMod_isQuasicoherent (m : ℕ) : (lineMod (D := D) m).IsQuasicoherent := by
  have : (C0 (D := D)).IsQuasicoherent := isQuasicoherent_pushforward_j0 (tilde (freeMod D.R0))
  have : (C1 (D := D)).IsQuasicoherent := isQuasicoherent_pushforward_j1 (tilde (freeMod D.R1))
  have : (C0 (D := D) ⊞ C1 (D := D)).IsQuasicoherent := D.hqcoh_biprod (C0 (D := D)) (C1 (D := D))
  have : (C01 (D := D)).IsQuasicoherent := isQuasicoherent_pushforward_j01 (tilde (freeMod D.R01))
  exact D.hqcoh_kernel (cechDiff (D := D) m)

noncomputable def lineMap {m n : ℕ} (a : D.R0) (b : D.R1) (d : D.R01)
    (ha : D.ι0Hom a * D.t01 ^ n = d * D.t01 ^ m)
    (hb : D.ι1Hom b * (-1) = d * (-1)) :
    lineMod (D := D) m ⟶ lineMod (D := D) n :=
  kernel.lift (cechDiff n) (kernel.ι (cechDiff m) ≫ biprod.map (c0End a) (c1End b)) <| by
    have hcomm : biprod.map (c0End a) (c1End b) ≫ cechDiff n = cechDiff m ≫ c01End d := by
      apply biprod.hom_ext'
      · simp only [cechDiff, biprod.inl_map_assoc, biprod.inl_desc,
          biprod.inl_desc_assoc, c0End_c0To01, c0To01_c01End, ha]
      · simp only [cechDiff, biprod.inr_map_assoc, biprod.inr_desc,
          biprod.inr_desc_assoc, c1End_c1To01, c1To01_c01End, hb]
    rw [Category.assoc, hcomm, ← Category.assoc, kernel.condition, zero_comp]

noncomputable def eulerU1 : lineMod (D := D) 2 ⟶ lineMod (D := D) 1 :=
  lineMap (-D.tElem) (-1) (-1)
    (by
      have h : ∀ (A B : Type u) [CommRing A] [CommRing B] (f : A →+* B) (x : A),
          f (-x) * f x ^ 1 = -1 * f x ^ 2 := fun _ _ _ _ f x => by rw [map_neg]; ring
      exact h D.R0 D.R01 D.ι0Hom D.tElem)
    (by
      have h : ∀ (A B : Type u) [CommRing A] [CommRing B] (f : A →+* B),
          f (-1) * (-1) = (-1 : B) * (-1) := fun _ _ _ _ f => by rw [map_neg, map_one]
      exact h D.R1 D.R01 D.ι1Hom)

noncomputable def eulerU2 : lineMod (D := D) 2 ⟶ lineMod (D := D) 1 :=
  lineMap 1 D.sElem D.s01
    (by
      have h : ∀ (A : Type u) [CommRing A] (a b : A), b * a = 1 → 1 * a ^ 1 = b * a ^ 2 := by
        intro A _ a b hab
        calc 1 * a ^ 1 = (b * a) * a := by rw [hab]; ring
          _ = b * a ^ 2 := by ring
      rw [map_one]; exact h D.R01 D.t01 D.s01 D.s01_mul_t01)
    rfl

noncomputable def eulerV1 : lineMod (D := D) 1 ⟶ lineMod (D := D) 0 :=
  lineMap 1 D.sElem D.s01
    (by
      have h : ∀ (A : Type u) [CommRing A] (a b : A), b * a = 1 → 1 * a ^ 0 = b * a ^ 1 := by
        intro A _ a b hab; rw [pow_zero, pow_one, mul_one, hab]
      rw [map_one]; exact h D.R01 D.t01 D.s01 D.s01_mul_t01)
    rfl

noncomputable def eulerV2 : lineMod (D := D) 1 ⟶ lineMod (D := D) 0 :=
  lineMap D.tElem 1 1
    (by
      have h : ∀ (A : Type u) [CommRing A] (a : A), a * a ^ 0 = 1 * a ^ 1 :=
        fun _ _ _ => by ring
      exact h D.R01 D.t01)
    (by rw [map_one])

noncomputable def eulerU : lineMod (D := D) 2 ⟶ lineMod (D := D) 1 ⊞ lineMod (D := D) 1 :=
  biprod.lift eulerU1 eulerU2

noncomputable def eulerV : lineMod (D := D) 1 ⊞ lineMod (D := D) 1 ⟶ lineMod (D := D) 0 :=
  biprod.desc eulerV1 eulerV2

lemma tilde_free_hom_ext {S : Type u} [CommRing S]
    {M : Scheme.Modules.{u} (Spec (CommRingCat.of S))}
    {f g : tilde (freeMod S) ⟶ M}
    (h : (f.app ⊤).hom (sTopOf (1 : S)) = (g.app ⊤).hom (sTopOf (1 : S))) : f = g := by
  let e := (tilde.adjunction (R := CommRingCat.of S)).homEquiv (freeMod S) M
  apply e.injective
  refine ModuleCat.hom_ext (LinearMap.ext fun r => ?_)
  have hr : r = r • (1 : freeMod S) := (mul_one r).symm
  have h1 : (e f).hom (1 : freeMod S) = (e g).hom (1 : freeMod S) := h
  exact (congrArg (e f).hom hr).trans
    (((e f).hom.map_smul r (1 : freeMod S)).trans
      ((congrArg (r • ·) h1).trans
        (((e g).hom.map_smul r (1 : freeMod S)).symm.trans (congrArg (e g).hom hr.symm))))

lemma eulerU_comp_eulerV : eulerU (D := D) ≫ eulerV (D := D) = 0 := by
  rw [← cancel_mono (kernel.ι (cechDiff 0)), zero_comp]
  simp only [eulerU, eulerV, biprod.lift_desc, Preadditive.add_comp, Category.assoc,
    eulerU1, eulerU2, eulerV1, eulerV2, lineMap, kernel.lift_ι, kernel.lift_ι_assoc,
    ← Preadditive.comp_add]
  suffices h : biprod.map (c0End (-D.tElem)) (c1End (-1)) ≫ biprod.map (c0End 1) (c1End D.sElem) +
      biprod.map (c0End 1) (c1End D.sElem) ≫ biprod.map (c0End D.tElem) (c1End 1) = 0 by
    rw [h, comp_zero]
  have hmul : ∀ {A : Type u} [CommRing A] (x y : A),
      mulHom x ≫ mulHom y = mulHom (y * x) := fun x y =>
    ModuleCat.hom_ext (LinearMap.ext fun r => by
      change y * (x * r) = (y * x) * r; rw [mul_assoc])
  have hadd : ∀ {A : Type u} [CommRing A] (x y : A),
      tilde.map (mulHom x) + tilde.map (mulHom y) = tilde.map (mulHom (x + y)) :=
    fun {A} _ x y => tilde_free_hom_ext (by
      have hm : ∀ z : A, ((tilde.map (mulHom z)).app ⊤).hom (sTopOf (1 : A)) = sTopOf z :=
        fun z => (ConcreteCategory.congr_hom (tilde.toOpen_map_app (mulHom z) ⊤) 1).trans
          (congrArg sTopOf (mul_one z))
      change ((tilde.map (mulHom x)).app ⊤).hom (sTopOf 1) +
        ((tilde.map (mulHom y)).app ⊤).hom (sTopOf 1) = _
      rw [hm x, hm y, hm (x + y), sTopOf_add])
  have hzero : ∀ (A : Type u) [CommRing A], mulHom (0 : A) = 0 := fun A _ =>
    ModuleCat.hom_ext (LinearMap.ext fun r => zero_mul r)
  have hmul0 : ∀ x y : D.R0, c0End x ≫ c0End y = c0End (y * x) := fun x y => by
    dsimp [c0End]; rw [← Functor.map_comp, ← tilde.map_comp, hmul]
  have hmul1 : ∀ x y : D.R1, c1End x ≫ c1End y = c1End (y * x) := fun x y => by
    dsimp [c1End]; rw [← Functor.map_comp, ← tilde.map_comp, hmul]
  have hadd0 : ∀ x y : D.R0, c0End x + c0End y = c0End (x + y) := fun x y => by
    dsimp [c0End]; rw [← Functor.map_add, hadd]
  have hadd1 : ∀ x y : D.R1, c1End x + c1End y = c1End (x + y) := fun x y => by
    dsimp [c1End]; rw [← Functor.map_add, hadd]
  apply biprod.hom_ext' <;> apply biprod.hom_ext
  · simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc, biprod.inl_map_assoc,
      biprod.map_fst, biprod.inl_fst_assoc, comp_zero]
    rw [hmul0, hmul0, hadd0, zero_comp]
    have hz0 : (1 : D.R0) * (-D.tElem) + D.tElem * 1 = 0 := by
      have : ∀ (A : Type u) [CommRing A] (a : A), 1 * (-a) + a * 1 = 0 := fun _ _ _ => by ring
      exact this D.R0 D.tElem
    rw [hz0]; dsimp [c0End]; rw [hzero D.R0, tilde_map_zero]
    exact (Scheme.Modules.pushforward.{u} D.j0).map_zero _ _
  · simp
  · simp
  · simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc, biprod.inr_map_assoc,
      biprod.map_snd, biprod.inr_snd_assoc, comp_zero]
    rw [hmul1, hmul1, hadd1, zero_comp]
    have hz1 : D.sElem * (-1 : D.R1) + 1 * D.sElem = 0 := by
      have : ∀ (A : Type u) [CommRing A] (a : A), a * (-1) + 1 * a = 0 := fun _ _ _ => by ring
      exact this D.R1 D.sElem
    rw [hz1]; dsimp [c1End]; rw [hzero D.R1, tilde_map_zero]
    exact (Scheme.Modules.pushforward.{u} D.j1).map_zero _ _

/-! ### Part 8: Exactness of the Euler sequence on `D.U0` and `D.U1` -/

noncomputable def c1Restr0Iso :
    C1.restrict D.j0 ≅ (Scheme.Modules.pushforward.{u} D.p0).obj (tilde (freeMod D.R01)) :=
  bc10.app (tilde (freeMod D.R1)) ≪≫
    (Scheme.Modules.pushforward.{u} D.p0).mapIso (Scheme.Modules.restrictUnitIso D.p1)

noncomputable def c01Restr0Iso :
    C01.restrict D.j0 ≅ (Scheme.Modules.pushforward.{u} D.p0).obj (tilde (freeMod D.R01)) :=
  (Scheme.Modules.restrictFunctor.{u} D.j0).mapIso (pushIso0.symm.app (tilde (freeMod D.R01))) ≪≫
    (Scheme.Modules.restrictFunctorAdjCounitIso D.j0).app _

noncomputable def c0Restr0Iso : C0.restrict D.j0 ≅ tilde (freeMod D.R0) :=
  (Scheme.Modules.restrictFunctorAdjCounitIso D.j0).app (tilde (freeMod D.R0))

lemma pushCompIso_hom_top {S₀ S₀₁ X : Scheme.{u}}
    (f₀ : S₀ ⟶ X) (q₀ : S₀₁ ⟶ S₀) (f₀₁ : S₀₁ ⟶ X) (h : q₀ ≫ f₀ = f₀₁)
    (M : Scheme.Modules.{u} S₀₁) (s : Γ(M, ⊤)) :
    ((((pushCompIso f₀ q₀ f₀₁ h).hom.app M).app ⊤).hom
        ((M.presheaf.map (q₀ ⁻¹ᵁ (f₀ ⁻¹ᵁ ⊤)).leTop.op).hom s)) =
      (M.presheaf.map (f₀₁ ⁻¹ᵁ ⊤).leTop.op).hom s := by
  have h1 : ((((pushCompIso f₀ q₀ f₀₁ h).hom.app M).app ⊤).hom
        ((M.presheaf.map (q₀ ⁻¹ᵁ (f₀ ⁻¹ᵁ ⊤)).leTop.op).hom s)) =
      (M.presheaf.map (eqToHom (show f₀₁ ⁻¹ᵁ ⊤ = q₀ ⁻¹ᵁ (f₀ ⁻¹ᵁ ⊤) by rw [← h]; rfl)).op).hom
        ((M.presheaf.map (q₀ ⁻¹ᵁ (f₀ ⁻¹ᵁ ⊤)).leTop.op).hom s) := rfl
  rw [h1, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  exact congrArg (fun k => (M.presheaf.map k).hom s) (Subsingleton.elim _ _)

lemma pushCompIso_restr_top {S₀ S₁ S₀₁ X : Scheme.{u}}
    (f₀ : S₀ ⟶ X) (f₁ : S₁ ⟶ X) [IsOpenImmersion f₁]
    (q₀ : S₀₁ ⟶ S₀) (q₁ : S₀₁ ⟶ S₁) (f₀₁ : S₀₁ ⟶ X)
    (h₀ : q₀ ≫ f₀ = f₀₁) (h₁ : q₁ ≫ f₁ = f₀₁)
    (M : Scheme.Modules.{u} S₀₁) (s : Γ(M, ⊤)) :
    ((((Scheme.Modules.restrictFunctor.{u} f₁).mapIso
        ((pushCompIso f₁ q₁ f₀₁ h₁).symm.app M) ≪≫
        (Scheme.Modules.restrictFunctorAdjCounitIso f₁).app _).hom).app ⊤).hom
      (((((Scheme.Modules.pushforward.{u} f₀₁).obj M).presheaf.map (f₁ ''ᵁ ⊤).leTop.op).hom)
        ((((pushCompIso f₀ q₀ f₀₁ h₀).hom.app M).app ⊤).hom
            ((M.presheaf.map (q₀ ⁻¹ᵁ (f₀ ⁻¹ᵁ ⊤)).leTop.op).hom s))) =
      (M.presheaf.map (q₁ ⁻¹ᵁ ⊤).leTop.op).hom s := by
  rw [pushCompIso_hom_top f₀ q₀ f₀₁ h₀ M s]
  let i1 : f₀₁ ⁻¹ᵁ (f₁ ''ᵁ ⊤) ⟶ f₀₁ ⁻¹ᵁ ⊤ := homOfLE (by intro _ _; trivial)
  let i2 : q₁ ⁻¹ᵁ (f₁ ⁻¹ᵁ (f₁ ''ᵁ ⊤)) ⟶ f₀₁ ⁻¹ᵁ (f₁ ''ᵁ ⊤) :=
    eqToHom (by rw [← h₁]; rfl)
  let i3 : q₁ ⁻¹ᵁ ⊤ ⟶ q₁ ⁻¹ᵁ (f₁ ⁻¹ᵁ (f₁ ''ᵁ ⊤)) :=
    (Opens.map q₁.base).map (eqToHom (f₁.preimage_image_eq ⊤).symm)
  have h1 : ((((Scheme.Modules.restrictFunctor.{u} f₁).mapIso
        ((pushCompIso f₁ q₁ f₀₁ h₁).symm.app M) ≪≫
        (Scheme.Modules.restrictFunctorAdjCounitIso f₁).app _).hom).app ⊤).hom
      ((M.presheaf.map i1.op).hom ((M.presheaf.map (f₀₁ ⁻¹ᵁ ⊤).leTop.op).hom s)) =
      (M.presheaf.map i3.op).hom ((M.presheaf.map i2.op).hom
        ((M.presheaf.map i1.op).hom ((M.presheaf.map (f₀₁ ⁻¹ᵁ ⊤).leTop.op).hom s))) := rfl
  refine h1.trans ?_
  simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  exact congrArg (fun k => (M.presheaf.map k).hom s) (Subsingleton.elim _ _)

lemma same_restr_cTo01 {S₀ S₀₁ X : Scheme.{u}}
    (j0 : S₀ ⟶ X) [IsOpenImmersion j0] (q0 : S₀₁ ⟶ S₀) (j01 : S₀₁ ⟶ X)
    (h0 : q0 ≫ j0 = j01) (M0 : Scheme.Modules.{u} S₀) (M01 : Scheme.Modules.{u} S₀₁)
    (rp : M0 ⟶ (Scheme.Modules.pushforward.{u} q0).obj M01) :
    ((Scheme.Modules.restrictFunctorAdjCounitIso j0).app M0).inv ≫
      (Scheme.Modules.restrictFunctor.{u} j0).map
        ((Scheme.Modules.pushforward.{u} j0).map rp ≫
          (pushCompIso j0 q0 j01 h0).hom.app M01) ≫
      ((Scheme.Modules.restrictFunctor.{u} j0).mapIso
        ((pushCompIso j0 q0 j01 h0).symm.app M01) ≪≫
        (Scheme.Modules.restrictFunctorAdjCounitIso j0).app _).hom = rp := by
  let F := Scheme.Modules.restrictFunctor.{u} j0
  let pI := pushCompIso j0 q0 j01 h0
  have hcan : F.map (pI.hom.app M01) ≫ F.map (pI.symm.app M01).hom = 𝟙 _ := by
    rw [← F.map_comp]; exact (congrArg F.map (pI.hom_inv_id_app M01)).trans (F.map_id _)
  simp only [Iso.trans_hom, Functor.mapIso_hom]
  rw [F.map_comp, Category.assoc, reassoc_of% hcan]
  exact (congrArg (((Scheme.Modules.restrictFunctorAdjCounitIso j0).app M0).inv ≫ ·)
    ((Scheme.Modules.restrictFunctorAdjCounitIso j0).hom.naturality rp)).trans
    ((Scheme.Modules.restrictFunctorAdjCounitIso j0).inv_hom_id_app_assoc M0 rp)

lemma c0To01_restr0 (c : D.R01) :
    (c0Restr0Iso (D := D)).inv ≫ (Scheme.Modules.restrictFunctor.{u} D.j0).map (c0To01 c) ≫
        c01Restr0Iso.hom =
      ringPushTilde D.ι0Hom c :=
  same_restr_cTo01 D.j0 D.p0 D.j01 D.p0_comp_j0
    (tilde (freeMod D.R0)) (tilde (freeMod D.R01)) (ringPushTilde D.ι0Hom c)

noncomputable abbrev unitMod (X : Scheme.{u}) : Scheme.Modules.{u} X :=
  SheafOfModules.unit X.ringCatSheaf

lemma unit_hom_eq_zero_top {X : Scheme.{u}} {M : Scheme.Modules.{u} X}
    {f : unitMod X ⟶ M} (h : (f.app ⊤).hom (1 : Γ(X, ⊤)) = 0) : f = 0 := by
  refine Scheme.Modules.hom_ext f 0 fun U => AddCommGrpCat.ext fun (r : Γ(X, U)) => ?_
  have hr : r = r • (1 : Γ(X, U)) := (mul_one r).symm
  have h1u : (f.app U).hom (1 : Γ(X, U)) = 0 := by
    have hn : (f.app U).hom ((X.presheaf.map U.leTop.op).hom (1 : Γ(X, ⊤))) =
        (M.presheaf.map U.leTop.op).hom ((f.app ⊤).hom (1 : Γ(X, ⊤))) :=
      ConcreteCategory.congr_hom
        (((Scheme.Modules.toPresheaf X).map f).naturality U.leTop.op) (1 : Γ(X, ⊤))
    rw [map_one, h, map_zero] at hn
    exact hn
  let oneU : Γ(unitMod X, U) := (1 : Γ(X, U))
  exact (congrArg (f.app U).hom hr).trans
    ((f.app_smul r oneU).trans ((congrArg (r • ·) h1u).trans (smul_zero r)))

lemma sTopOf_one {S : Type u} [CommRing S] :
    sTopOf (1 : S) = (1 : Γ(Spec (CommRingCat.of S), ⊤)) :=
  Subtype.ext (funext fun x => by
    have hone : ∀ y ∈ (⊤ : (Spec (CommRingCat.of S)).Opens),
        (1 : S) ∈ (@Ideal.primeCompl S _ y.asIdeal y.isPrime) := fun y _ =>
      (@Ideal.primeCompl S _ y.asIdeal y.isPrime).one_mem
    have hc := StructureSheaf.const_apply (1 : S) (1 : S) ⊤ hone x
    have h1 : (⟨1, hone x.1 x.2⟩ : @Ideal.primeCompl S _ x.1.asIdeal x.1.isPrime) = 1 := rfl
    exact hc.trans ((congrArg (LocalizedModule.mk (1 : S)) h1).trans OreLocalization.one_def.symm))

lemma top_preimage_map_inj {X Y : Scheme.{u}} (q : X ⟶ Y) (M : Scheme.Modules.{u} X) :
    Function.Injective (M.presheaf.map (q ⁻¹ᵁ ⊤).leTop.op).hom := fun a b h => by
  let invH : (⊤ : X.Opens) ⟶ q ⁻¹ᵁ ⊤ := homOfLE (fun _ _ => trivial)
  have hc : ∀ z, (M.presheaf.map invH.op).hom ((M.presheaf.map (q ⁻¹ᵁ ⊤).leTop.op).hom z) = z :=
    fun z => by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp,
        Subsingleton.elim ((q ⁻¹ᵁ ⊤).leTop.op ≫ invH.op) (𝟙 (op ⊤)), M.presheaf.map_id]
      rfl
  exact (hc a).symm.trans ((congrArg (M.presheaf.map invH.op).hom h).trans (hc b))

lemma pushforward_app_top_eq {X Y : Scheme.{u}} (q : X ⟶ Y) (M : Scheme.Modules.{u} X)
    (ψ : M ⟶ M) (s1 sx : Γ(M, ⊤))
    (hmap : (((Scheme.Modules.pushforward.{u} q).map ψ).app ⊤).hom
        ((M.presheaf.map (q ⁻¹ᵁ ⊤).leTop.op).hom s1) =
      (M.presheaf.map (q ⁻¹ᵁ ⊤).leTop.op).hom sx) :
    (ψ.app ⊤).hom s1 = sx := by
  have hnat : (ψ.app (q ⁻¹ᵁ ⊤)).hom ((M.presheaf.map (q ⁻¹ᵁ ⊤).leTop.op).hom s1) =
      (M.presheaf.map (q ⁻¹ᵁ ⊤).leTop.op).hom ((ψ.app ⊤).hom s1) :=
    ConcreteCategory.congr_hom
      (((Scheme.Modules.toPresheaf X).map ψ).naturality (q ⁻¹ᵁ ⊤).leTop.op) s1
  exact top_preimage_map_inj q M (hnat.symm.trans hmap)

lemma tilde_mul_top_one {S : Type u} [CommRing S] (z : S) :
    ((tilde.map (mulHom z)).app ⊤).hom (sTopOf (1 : S)) = sTopOf z := by
  have h := ConcreteCategory.congr_hom (tilde.toOpen_map_app (mulHom z) ⊤) (1 : S)
  change ((tilde.map (mulHom z)).app ⊤).hom (sTopOf 1) = sTopOf (z * 1) at h
  exact h.trans (congrArg sTopOf (mul_one z))

lemma end_pushforward_open_eq {X Y : Scheme.{u}} (q : X ⟶ Y) [IsOpenImmersion q]
    (M : Scheme.Modules.{u} X)
    (φ : (Scheme.Modules.pushforward.{u} q).obj M ⟶ (Scheme.Modules.pushforward.{u} q).obj M)
    (g : M ⟶ M) (s1 sx : Γ(M, ⊤))
    (hext : ∀ ψ : M ⟶ M, (ψ.app ⊤).hom s1 = sx → ψ = g)
    (htop : (φ.app ⊤).hom ((M.presheaf.map (q ⁻¹ᵁ ⊤).leTop.op).hom s1) =
      (M.presheaf.map (q ⁻¹ᵁ ⊤).leTop.op).hom sx) :
    φ = (Scheme.Modules.pushforward.{u} q).map g := by
  let ff := (Scheme.Modules.restrictAdjunction q).fullyFaithfulROfIsIsoCounit
  let ψ := ff.preimage φ
  have hpre : (Scheme.Modules.pushforward.{u} q).map ψ = φ := ff.map_preimage φ
  let t1 := (M.presheaf.map (q ⁻¹ᵁ ⊤).leTop.op).hom s1
  have hψ : (ψ.app ⊤).hom s1 = sx :=
    pushforward_app_top_eq q M ψ s1 sx ((congrArg (fun k => (k.app ⊤).hom t1) hpre).trans htop)
  exact hpre.symm.trans (congrArg (Scheme.Modules.pushforward.{u} q).map (hext ψ hψ))

lemma end_pushforward_open_tilde {S : Type u} [CommRing S] {Y : Scheme.{u}}
    (q : Spec (CommRingCat.of S) ⟶ Y) [IsOpenImmersion q]
    (φ : (Scheme.Modules.pushforward.{u} q).obj (tilde (freeMod S)) ⟶
         (Scheme.Modules.pushforward.{u} q).obj (tilde (freeMod S)))
    (x : S)
    (htop : (φ.app ⊤).hom
        (((tilde (freeMod S)).presheaf.map (q ⁻¹ᵁ ⊤).leTop.op).hom (sTopOf (1 : S))) =
      ((tilde (freeMod S)).presheaf.map (q ⁻¹ᵁ ⊤).leTop.op).hom (sTopOf x)) :
    φ = (Scheme.Modules.pushforward.{u} q).map (tilde.map (mulHom x)) :=
  end_pushforward_open_eq q (tilde (freeMod S)) φ (tilde.map (mulHom x))
    (sTopOf (1 : S)) (sTopOf x)
    (fun _ hψ => tilde_free_hom_ext (hψ.trans (tilde_mul_top_one x).symm)) htop

lemma ringPushTilde_top {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (c : S) (r : R) :
    ((ringPushTilde φ c).app ⊤).hom (sTopOf r) =
      ((tilde (freeMod S)).presheaf.map (Spec.map (CommRingCat.ofHom φ) ⁻¹ᵁ ⊤).leTop.op).hom
        (sTopOf (φ r * c)) := by
  have hadj := ((tilde.adjunction (R := CommRingCat.of R)).homEquiv _ _).apply_symm_apply
    (ringPushMod φ c)
  have h1 := ConcreteCategory.congr_hom hadj r
  have h2 : ((ringPushTilde φ c).app ⊤).hom (sTopOf r) = sTopOf (φ r * c) := h1
  have hid := ConcreteCategory.congr_hom
    ((tilde (freeMod S)).presheaf.map_id (op ⊤)) (sTopOf (φ r * c))
  exact h2.trans hid.symm

lemma ringPushTilde_top_one {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (c : S) :
    ((ringPushTilde φ c).app ⊤).hom (sTopOf (1 : R)) =
      ((tilde (freeMod S)).presheaf.map (Spec.map (CommRingCat.ofHom φ) ⁻¹ᵁ ⊤).leTop.op).hom
        (sTopOf c) := by
  have h := ringPushTilde_top φ c 1
  rwa [map_one, one_mul] at h

lemma top_preimage_map_bijective {S X : Scheme.{u}} (f : S ⟶ X) (M : Scheme.Modules.{u} S) :
    Function.Bijective ((M.presheaf.map (f ⁻¹ᵁ ⊤).leTop.op).hom) := by
  let invH : (⊤ : S.Opens) ⟶ f ⁻¹ᵁ ⊤ := homOfLE (fun _ _ => trivial)
  refine ⟨fun x y h => ?_, fun y => ⟨(M.presheaf.map invH.op).hom y, ?_⟩⟩
  · have hc := congrArg (M.presheaf.map invH.op).hom h
    have hcomp : ∀ z,
        (M.presheaf.map invH.op).hom ((M.presheaf.map (f ⁻¹ᵁ ⊤).leTop.op).hom z) = z := fun z => by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp,
        Subsingleton.elim ((f ⁻¹ᵁ ⊤).leTop.op ≫ invH.op) (𝟙 (op ⊤)), M.presheaf.map_id]
      rfl
    exact (hcomp x).symm.trans (hc.trans (hcomp y))
  · rw [← ConcreteCategory.comp_apply, ← Functor.map_comp,
      Subsingleton.elim (invH.op ≫ (f ⁻¹ᵁ ⊤).leTop.op) (𝟙 (op (f ⁻¹ᵁ ⊤))), M.presheaf.map_id]
    rfl

noncomputable def pushTopSec {S : Type u} [CommRing S] {X : Scheme.{u}}
    (f : Spec (CommRingCat.of S) ⟶ X) (a : S) :
    Γ((Scheme.Modules.pushforward.{u} f).obj (tilde (freeMod S)), ⊤) :=
  ((tilde (freeMod S)).presheaf.map (f ⁻¹ᵁ ⊤).leTop.op).hom (sTopOf a)

lemma pushTopSec_zero {S : Type u} [CommRing S] {X : Scheme.{u}}
    (f : Spec (CommRingCat.of S) ⟶ X) : pushTopSec f (0 : S) = 0 := by
  rw [pushTopSec, sTopOf_zero, map_zero]; rfl

lemma pushTopSec_neg {S : Type u} [CommRing S] {X : Scheme.{u}}
    (f : Spec (CommRingCat.of S) ⟶ X) (a : S) : pushTopSec f (-a) = -pushTopSec f a := by
  rw [pushTopSec, pushTopSec, sTopOf_neg, map_neg]; rfl

lemma pushTopSec_add {S : Type u} [CommRing S] {X : Scheme.{u}}
    (f : Spec (CommRingCat.of S) ⟶ X) (a b : S) :
    pushTopSec f (a + b) = pushTopSec f a + pushTopSec f b := by
  rw [pushTopSec, pushTopSec, pushTopSec, sTopOf_add, map_add]; rfl

lemma pushTopSec_injective {S : Type u} [CommRing S] {X : Scheme.{u}}
    (f : Spec (CommRingCat.of S) ⟶ X) {a b : S} (h : pushTopSec f a = pushTopSec f b) :
    a = b :=
  sTopOf_injective ((top_preimage_map_bijective f (tilde (freeMod S))).1 h)

lemma pushTopSec_surj {S : Type u} [CommRing S] {X : Scheme.{u}}
    (f : Spec (CommRingCat.of S) ⟶ X)
    (s : Γ((Scheme.Modules.pushforward.{u} f).obj (tilde (freeMod S)), ⊤)) :
    ∃ a : S, pushTopSec f a = s := by
  obtain ⟨t, rfl⟩ := (top_preimage_map_bijective f (tilde (freeMod S))).2 s
  obtain ⟨a, ha⟩ := (ConcreteCategory.bijective_of_isIso (tilde.isoTop (freeMod S)).hom).2 t
  exact ⟨a, congrArg ((tilde (freeMod S)).presheaf.map (f ⁻¹ᵁ ⊤).leTop.op).hom ha⟩

lemma ringPushTilde_pushTopSec {R S : Type u} [CommRing R] [CommRing S] {X : Scheme.{u}}
    (f : Spec (CommRingCat.of R) ⟶ X) (φ : R →+* S) (c : S) (a : R) :
    (((Scheme.Modules.pushforward.{u} f).map (ringPushTilde φ c)).app ⊤).hom (pushTopSec f a) =
      ((tilde (freeMod S)).presheaf.map
        ((Spec.map (CommRingCat.ofHom φ)) ⁻¹ᵁ (f ⁻¹ᵁ ⊤)).leTop.op).hom (sTopOf (φ a * c)) := by
  let g := Spec.map (CommRingCat.ofHom φ)
  let M := tilde (freeMod S)
  have hnat : ((ringPushTilde φ c).app (f ⁻¹ᵁ ⊤)).hom
      (((tilde (freeMod R)).presheaf.map (f ⁻¹ᵁ ⊤).leTop.op).hom (sTopOf a)) =
      (((Scheme.Modules.pushforward.{u} g).obj M).presheaf.map (f ⁻¹ᵁ ⊤).leTop.op).hom
        (((ringPushTilde φ c).app ⊤).hom (sTopOf a)) :=
    ConcreteCategory.congr_hom
      (((Scheme.Modules.toPresheaf _).map (ringPushTilde φ c)).naturality (f ⁻¹ᵁ ⊤).leTop.op)
      (sTopOf a)
  refine hnat.trans ?_
  rw [ringPushTilde_top φ c a]
  let i1 := (g ⁻¹ᵁ ⊤).leTop.op
  let i2 := ((Opens.map g.base).map (f ⁻¹ᵁ ⊤).leTop).op
  have hc : (M.presheaf.map i2).hom ((M.presheaf.map i1).hom (sTopOf (φ a * c))) =
      (M.presheaf.map (i1 ≫ i2)).hom (sTopOf (φ a * c)) :=
    (ConcreteCategory.comp_apply (M.presheaf.map i1) (M.presheaf.map i2)
      (sTopOf (φ a * c))).symm.trans
      (congrArg (fun k => k.hom (sTopOf (φ a * c))) (M.presheaf.map_comp i1 i2).symm)
  exact hc.trans (congrArg (fun k => (M.presheaf.map k).hom (sTopOf (φ a * c)))
    (Subsingleton.elim _ _))

lemma pushComp_ringPush_top {R S : Type u} [CommRing R] [CommRing S] {X : Scheme.{u}}
    (f : Spec (CommRingCat.of R) ⟶ X) (φ : R →+* S) (f₀₁ : Spec (CommRingCat.of S) ⟶ X)
    (h : Spec.map (CommRingCat.ofHom φ) ≫ f = f₀₁) (c : S) (a : R) :
    ((((Scheme.Modules.pushforward.{u} f).map (ringPushTilde φ c) ≫
      (pushCompIso f (Spec.map (CommRingCat.ofHom φ)) f₀₁ h).hom.app
        (tilde (freeMod S))).app ⊤).hom (pushTopSec f a)) =
      pushTopSec f₀₁ (φ a * c) :=
  (congrArg (((pushCompIso f (Spec.map (CommRingCat.ofHom φ)) f₀₁ h).hom.app
      (tilde (freeMod S))).app ⊤).hom
    (ringPushTilde_pushTopSec f φ c a)).trans
    (pushCompIso_hom_top f (Spec.map (CommRingCat.ofHom φ)) f₀₁ h (tilde (freeMod S))
      (sTopOf (φ a * c)))

lemma c0To01_top_eval (c : D.R01) (a : D.R0) :
    ((c0To01 (D := D) c).app ⊤).hom (pushTopSec D.j0 a) = pushTopSec D.j01 (D.ι0Hom a * c) :=
  pushComp_ringPush_top D.j0 D.ι0Hom D.j01 D.p0_comp_j0 c a

lemma c1To01_top_eval (c : D.R01) (b : D.R1) :
    ((c1To01 (D := D) c).app ⊤).hom (pushTopSec D.j1 b) = pushTopSec D.j01 (D.ι1Hom b * c) :=
  pushComp_ringPush_top D.j1 D.ι1Hom D.j01 D.p1_comp_j1 c b

lemma hom_add_comp_top {X : Scheme.{u}} {A B₁ B₂ C : Scheme.Modules.{u} X}
    (u₁ : A ⟶ B₁) (v₁ : B₁ ⟶ C) (u₂ : A ⟶ B₂) (v₂ : B₂ ⟶ C) (x : Γ(A, ⊤)) :
    (((u₁ ≫ v₁ + u₂ ≫ v₂).app ⊤).hom x) =
      (v₁.app ⊤).hom ((u₁.app ⊤).hom x) + (v₂.app ⊤).hom ((u₂.app ⊤).hom x) := rfl

lemma cross_restr_general {S₀ S₁ S₀₁ X : Scheme.{u}}
    (j0 : S₀ ⟶ X) [IsOpenImmersion j0]
    (j1 : S₁ ⟶ X) [IsOpenImmersion j1]
    (j01 : S₀₁ ⟶ X)
    (q0 : S₀₁ ⟶ S₀) [IsOpenImmersion q0]
    (q1 : S₀₁ ⟶ S₁)
    (h0 : q0 ≫ j0 = j01) (h1 : q1 ≫ j1 = j01)
    (hbc : ∀ W : S₁.Opens, j0 ⁻¹ᵁ (j1 ''ᵁ W) = q0 ''ᵁ (q1 ⁻¹ᵁ W))
    (M0 : Scheme.Modules.{u} S₀) (r0 : M0.restrict q0 ≅ SheafOfModules.unit S₀₁.ringCatSheaf)
    (M01 : Scheme.Modules.{u} S₀₁)
    (rp : M0 ⟶ (Scheme.Modules.pushforward.{u} q0).obj M01)
    (s0 : Γ(M0, ⊤)) (sc : Γ(M01, ⊤))
    (h11 : ((((openBaseChangeIso j0 j1 q0 q1 (h0.trans h1.symm) hbc).app M0 ≪≫
        (Scheme.Modules.pushforward.{u} q1).mapIso r0).inv).app ⊤).hom
        ((S₀₁.presheaf.map (q1 ⁻¹ᵁ ⊤).leTop.op).hom (1 : Γ(S₀₁, ⊤))) =
      (M0.presheaf.map (j0 ⁻¹ᵁ (j1 ''ᵁ ⊤)).leTop.op).hom s0)
    (hrp : (rp.app ⊤).hom s0 =
      (M01.presheaf.map (q0 ⁻¹ᵁ (j0 ⁻¹ᵁ ⊤)).leTop.op).hom sc) :
    let eC := (openBaseChangeIso j0 j1 q0 q1 (h0.trans h1.symm) hbc).app M0 ≪≫
      (Scheme.Modules.pushforward.{u} q1).mapIso r0
    let e01 := (Scheme.Modules.restrictFunctor.{u} j1).mapIso
        ((pushCompIso j1 q1 j01 h1).symm.app M01) ≪≫
      (Scheme.Modules.restrictFunctorAdjCounitIso j1).app _
    let mp := (Scheme.Modules.pushforward.{u} j0).map rp ≫ (pushCompIso j0 q0 j01 h0).hom.app M01
    ((eC.inv ≫ (Scheme.Modules.restrictFunctor.{u} j1).map mp ≫ e01.hom).app ⊤).hom
        ((S₀₁.presheaf.map (q1 ⁻¹ᵁ ⊤).leTop.op).hom (1 : Γ(S₀₁, ⊤))) =
      (M01.presheaf.map (q1 ⁻¹ᵁ ⊤).leTop.op).hom sc := by
  intro eC e01 mp
  have hstep : (((Scheme.Modules.restrictFunctor.{u} j1).map mp).app ⊤).hom
      ((M0.presheaf.map (j0 ⁻¹ᵁ (j1 ''ᵁ ⊤)).leTop.op).hom s0) =
      (((Scheme.Modules.pushforward.{u} j01).obj M01).presheaf.map
        (j1 ''ᵁ ⊤).leTop.op).hom ((mp.app ⊤).hom s0) :=
    ConcreteCategory.congr_hom
      (((Scheme.Modules.toPresheaf X).map mp).naturality (j1 ''ᵁ ⊤).leTop.op) s0
  have hmp : (mp.app ⊤).hom s0 =
      (((pushCompIso j0 q0 j01 h0).hom.app M01).app ⊤).hom
        ((M01.presheaf.map (q0 ⁻¹ᵁ (j0 ⁻¹ᵁ ⊤)).leTop.op).hom sc) :=
    congrArg (((pushCompIso j0 q0 j01 h0).hom.app M01).app ⊤).hom hrp
  exact (congrArg (fun z => (e01.hom.app ⊤).hom
      ((((Scheme.Modules.restrictFunctor.{u} j1).map mp).app ⊤).hom z)) h11).trans
    ((congrArg (e01.hom.app ⊤).hom
      (hstep.trans (congrArg (((Scheme.Modules.pushforward.{u} j01).obj M01).presheaf.map
        (j1 ''ᵁ ⊤).leTop.op).hom hmp))).trans
      (pushCompIso_restr_top j0 j1 q0 q1 j01 h0 h1 M01 sc))

lemma openBaseChangeIso_tilde_inv_top {R0 : Type u} [CommRing R0] {S₁ S₀₁ X : Scheme.{u}}
    (f₀ : Spec (CommRingCat.of R0) ⟶ X) (f₁ : S₁ ⟶ X)
    (q₀ : S₀₁ ⟶ Spec (CommRingCat.of R0)) (q₁ : S₀₁ ⟶ S₁)
    [IsOpenImmersion f₀] [IsOpenImmersion f₁] [IsOpenImmersion q₀]
    (hcomm : q₀ ≫ f₀ = q₁ ≫ f₁)
    (hop : ∀ W : S₁.Opens, f₀ ⁻¹ᵁ (f₁ ''ᵁ W) = q₀ ''ᵁ (q₁ ⁻¹ᵁ W)) :
    ((((openBaseChangeIso f₀ f₁ q₀ q₁ hcomm hop).app (tilde (freeMod R0)) ≪≫
      (Scheme.Modules.pushforward.{u} q₁).mapIso
        (Scheme.Modules.restrictUnitIso q₀)).inv).app ⊤).hom
        ((S₀₁.presheaf.map (q₁ ⁻¹ᵁ ⊤).leTop.op).hom (1 : Γ(S₀₁, ⊤))) =
      ((tilde (freeMod R0)).presheaf.map (f₀ ⁻¹ᵁ (f₁ ''ᵁ ⊤)).leTop.op).hom (sTopOf (1 : R0)) :=
by
  let S₀ := Spec (CommRingCat.of R0)
  let e := (openBaseChangeIso f₀ f₁ q₀ q₁ hcomm hop).app (tilde (freeMod R0)) ≪≫
    (Scheme.Modules.pushforward.{u} q₁).mapIso (Scheme.Modules.restrictUnitIso q₀)
  have h0 := (S₀₁.presheaf.map (q₁ ⁻¹ᵁ ⊤).leTop.op).hom.map_one
  have h1 : (e.inv.app ⊤).hom (1 : Γ(S₀₁, q₁ ⁻¹ᵁ ⊤)) =
      (S₀.presheaf.map (eqToHom (hop ⊤)).op).hom
        (((q₀.appIso (q₁ ⁻¹ᵁ ⊤)).inv).hom (1 : Γ(S₀₁, q₁ ⁻¹ᵁ ⊤))) := rfl
  have h2 : (S₀.presheaf.map (eqToHom (hop ⊤)).op).hom
      (((q₀.appIso (q₁ ⁻¹ᵁ ⊤)).inv).hom (1 : Γ(S₀₁, q₁ ⁻¹ᵁ ⊤))) =
      (S₀.presheaf.map (f₀ ⁻¹ᵁ (f₁ ''ᵁ ⊤)).leTop.op).hom (1 : Γ(S₀, ⊤)) := by
    rw [map_one, map_one, map_one]
  exact (congrArg (e.inv.app ⊤).hom h0).trans (h1.trans (h2.trans
    (congrArg ((tilde (freeMod R0)).presheaf.map (f₀ ⁻¹ᵁ (f₁ ''ᵁ ⊤)).leTop.op).hom
      (sTopOf_one (S := R0)).symm)))

lemma end_pushforward_open_tilde_one {S : Type u} [CommRing S] {Y : Scheme.{u}}
    (q : Spec (CommRingCat.of S) ⟶ Y) [IsOpenImmersion q]
    (φ : (Scheme.Modules.pushforward.{u} q).obj (tilde (freeMod S)) ⟶
         (Scheme.Modules.pushforward.{u} q).obj (tilde (freeMod S)))
    (x : S)
    (htop : (φ.app ⊤).hom
        (((Spec (CommRingCat.of S)).presheaf.map (q ⁻¹ᵁ ⊤).leTop.op).hom
          (1 : Γ(Spec (CommRingCat.of S), ⊤))) =
      ((tilde (freeMod S)).presheaf.map (q ⁻¹ᵁ ⊤).leTop.op).hom (sTopOf x)) :
    φ = (Scheme.Modules.pushforward.{u} q).map (tilde.map (mulHom x)) :=
  end_pushforward_open_tilde q φ x
    ((congrArg (fun z => (φ.app ⊤).hom
      (((tilde (freeMod S)).presheaf.map (q ⁻¹ᵁ ⊤).leTop.op).hom z))
      (sTopOf_one (S := S))).trans htop)

lemma cross_restr_cTo01_eq {R0 R1 R01 : Type u} [CommRing R0] [CommRing R1] [CommRing R01]
    {X : Scheme.{u}}
    (j0 : Spec (CommRingCat.of R0) ⟶ X) [IsOpenImmersion j0]
    (j1 : Spec (CommRingCat.of R1) ⟶ X) [IsOpenImmersion j1]
    (j01 : Spec (CommRingCat.of R01) ⟶ X)
    (φ0 : R0 →+* R01) (q1 : Spec (CommRingCat.of R01) ⟶ Spec (CommRingCat.of R1))
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom φ0))] [IsOpenImmersion q1]
    (h0 : Spec.map (CommRingCat.ofHom φ0) ≫ j0 = j01)
    (h1 : q1 ≫ j1 = j01)
    (hbc : ∀ W : (Spec (CommRingCat.of R1)).Opens,
      j0 ⁻¹ᵁ (j1 ''ᵁ W) = Spec.map (CommRingCat.ofHom φ0) ''ᵁ (q1 ⁻¹ᵁ W))
    (c : R01) :
    (((openBaseChangeIso j0 j1 (Spec.map (CommRingCat.ofHom φ0)) q1 (h0.trans h1.symm) hbc).app
        (tilde (freeMod R0)) ≪≫
      (Scheme.Modules.pushforward.{u} q1).mapIso
        (Scheme.Modules.restrictUnitIso (Spec.map (CommRingCat.ofHom φ0)))).inv ≫
      (Scheme.Modules.restrictFunctor.{u} j1).map
        ((Scheme.Modules.pushforward.{u} j0).map (ringPushTilde φ0 c) ≫
          (pushCompIso j0 (Spec.map (CommRingCat.ofHom φ0)) j01 h0).hom.app
            (tilde (freeMod R01))) ≫
      ((Scheme.Modules.restrictFunctor.{u} j1).mapIso
        ((pushCompIso j1 q1 j01 h1).symm.app (tilde (freeMod R01))) ≪≫
        (Scheme.Modules.restrictFunctorAdjCounitIso j1).app _).hom) =
      (Scheme.Modules.pushforward.{u} q1).map (tilde.map (mulHom c)) :=
  end_pushforward_open_tilde_one q1 _ c
    (cross_restr_general j0 j1 j01 (Spec.map (CommRingCat.ofHom φ0)) q1 h0 h1 hbc
      (tilde (freeMod R0)) (Scheme.Modules.restrictUnitIso (Spec.map (CommRingCat.ofHom φ0)))
      (tilde (freeMod R01)) (ringPushTilde φ0 c) (sTopOf (1 : R0)) (sTopOf c)
      (openBaseChangeIso_tilde_inv_top j0 j1 (Spec.map (CommRingCat.ofHom φ0)) q1
        (h0.trans h1.symm) hbc)
      (ringPushTilde_top_one φ0 c))

lemma tilde_mul_add {S : Type u} [CommRing S] (x y : S) :
    tilde.map (mulHom x) + tilde.map (mulHom y) = tilde.map (mulHom (x + y)) :=
  tilde_free_hom_ext (by
    change ((tilde.map (mulHom x)).app ⊤).hom (sTopOf 1) +
      ((tilde.map (mulHom y)).app ⊤).hom (sTopOf 1) = _
    rw [tilde_mul_top_one x, tilde_mul_top_one y, tilde_mul_top_one (x + y), sTopOf_add])

lemma tilde_map_neg_one {S : Type u} [CommRing S] :
    tilde.map (mulHom (-1 : S)) = -(𝟙 (tilde (freeMod S))) := by
  rw [eq_neg_iff_add_eq_zero]
  have h1 : tilde.map (mulHom (1 : S)) = 𝟙 (tilde (freeMod S)) := by
    rw [← tilde.map_id]; exact congrArg tilde.map (ModuleCat.hom_ext (LinearMap.ext one_mul))
  rw [← h1, tilde_mul_add, neg_add_cancel]
  exact (congrArg tilde.map (ModuleCat.hom_ext (LinearMap.ext fun r => zero_mul r))).trans
    (tilde_map_zero _ _)

lemma c1Restr0_c1To01_eq_neg_id :
    (c1Restr0Iso (D := D)).inv ≫ (Scheme.Modules.restrictFunctor.{u} D.j0).map (c1To01 (-1)) ≫
        c01Restr0Iso.hom =
      -(𝟙 ((Scheme.Modules.pushforward.{u} D.p0).obj (tilde (freeMod D.R01)))) := by
  exact (cross_restr_cTo01_eq D.j1 D.j0 D.j01 D.ι1Hom D.p0
    D.p1_comp_j1 D.p0_comp_j0 D.opens_bc_10 (-1)).trans
    ((congrArg (Scheme.Modules.pushforward.{u} D.p0).map (tilde_map_neg_one (S := D.R01))).trans
      ((Scheme.Modules.pushforward.{u} D.p0).map_neg.trans
        (congrArg Neg.neg ((Scheme.Modules.pushforward.{u} D.p0).map_id _))))

noncomputable def graphKernelIso {C : Type*} [Category* C] [Abelian C] {M N : C} (α : M ⟶ N) :
    M ≅ kernel (biprod.desc α (-(𝟙 N))) :=
  let liftM : M ⟶ kernel (biprod.desc α (-(𝟙 N))) :=
    kernel.lift (biprod.desc α (-(𝟙 N))) (biprod.lift (𝟙 M) α) (by simp)
  let projM : kernel (biprod.desc α (-(𝟙 N))) ⟶ M :=
    kernel.ι (biprod.desc α (-(𝟙 N))) ≫ biprod.fst
  { hom := liftM
    inv := projM
    hom_inv_id := by simp [liftM, projM]
    inv_hom_id := by
      rw [← cancel_mono (kernel.ι (biprod.desc α (-(𝟙 N))))]
      simp only [liftM, projM, Category.assoc, kernel.lift_ι, Category.id_comp]
      apply biprod.hom_ext
      · simp
      · have hcond : kernel.ι (biprod.desc α (-(𝟙 N))) ≫ biprod.desc α (-(𝟙 N)) = 0 :=
          kernel.condition _
        have hcond' : kernel.ι (biprod.desc α (-(𝟙 N))) ≫ biprod.fst ≫ α -
            kernel.ι (biprod.desc α (-(𝟙 N))) ≫ biprod.snd = 0 := by
          simpa [biprod.desc_eq, Preadditive.comp_add, Preadditive.comp_neg, sub_eq_add_neg]
            using hcond
        simp [sub_eq_zero.mp hcond'] }

noncomputable def graphKernelRightIso {C : Type*} [Category* C] [Abelian C] {M N : C}
    (u : N ⟶ N) [IsIso u] (β : M ⟶ N) :
    M ≅ kernel (biprod.desc u (-β)) :=
  let liftM : M ⟶ kernel (biprod.desc u (-β)) :=
    kernel.lift (biprod.desc u (-β)) (biprod.lift (β ≫ inv u) (𝟙 M)) (by simp)
  let projM : kernel (biprod.desc u (-β)) ⟶ M :=
    kernel.ι (biprod.desc u (-β)) ≫ biprod.snd
  { hom := liftM
    inv := projM
    hom_inv_id := by simp [liftM, projM]
    inv_hom_id := by
      rw [← cancel_mono (kernel.ι (biprod.desc u (-β)))]
      simp only [liftM, projM, Category.assoc, kernel.lift_ι, Category.id_comp]
      apply biprod.hom_ext
      · have hcond : kernel.ι (biprod.desc u (-β)) ≫ biprod.desc u (-β) = 0 :=
          kernel.condition _
        have hcond' : (kernel.ι (biprod.desc u (-β)) ≫ biprod.fst) ≫ u -
            (kernel.ι (biprod.desc u (-β)) ≫ biprod.snd) ≫ β = 0 := by
          simpa [biprod.desc_eq, Preadditive.comp_add, Preadditive.comp_neg, sub_eq_add_neg]
            using hcond
        have heq := sub_eq_zero.mp hcond'
        rw [Category.assoc, Category.assoc, biprod.lift_fst]
        have ha : kernel.ι (biprod.desc u (-β)) ≫ biprod.snd ≫ β ≫ inv u =
            ((kernel.ι (biprod.desc u (-β)) ≫ biprod.snd) ≫ β) ≫ inv u := by
          simp only [Category.assoc]
        rw [ha, ← heq, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
      · simp }

lemma lineModRestr0_sq (m : ℕ) :
    (Scheme.Modules.restrictFunctor.{u} D.j0).map (cechDiff m) ≫ c01Restr0Iso.hom =
      (mapBiprodIso (Scheme.Modules.restrictFunctor.{u} D.j0) C0 C1 ≪≫
        biprod.mapIso c0Restr0Iso c1Restr0Iso).hom ≫
      biprod.desc (ringPushTilde D.ι0Hom (D.t01 ^ m)) (-(𝟙 _)) := by
  let F := Scheme.Modules.restrictFunctor.{u} D.j0
  rw [← Iso.inv_comp_eq]
  apply biprod.hom_ext'
  · rw [Iso.trans_inv, biprod.mapIso_inv, Category.assoc, biprod.inl_map_assoc,
      biprod.inl_desc]
    have hi : biprod.inl ≫ (mapBiprodIso F C0 C1).inv = F.map biprod.inl :=
      biprod.inl_desc _ _
    rw [reassoc_of% hi, ← F.map_comp_assoc, cechDiff, biprod.inl_desc]
    exact c0To01_restr0 (D.t01 ^ m)
  · rw [Iso.trans_inv, biprod.mapIso_inv, Category.assoc, biprod.inr_map_assoc,
      biprod.inr_desc]
    have hi : biprod.inr ≫ (mapBiprodIso F C0 C1).inv = F.map biprod.inr :=
      biprod.inr_desc _ _
    rw [reassoc_of% hi, ← F.map_comp_assoc, cechDiff, biprod.inr_desc]
    exact c1Restr0_c1To01_eq_neg_id

noncomputable def lineModRestr0Iso (m : ℕ) :
    (lineMod m).restrict D.j0 ≅ tilde (freeMod D.R0) :=
  PreservesKernel.iso (Scheme.Modules.restrictFunctor.{u} D.j0) (cechDiff m) ≪≫
    kernel.mapIso _ _
      (mapBiprodIso (Scheme.Modules.restrictFunctor.{u} D.j0) C0 C1 ≪≫
        biprod.mapIso c0Restr0Iso c1Restr0Iso)
      c01Restr0Iso (lineModRestr0_sq m) ≪≫
    (graphKernelIso (ringPushTilde D.ι0Hom (D.t01 ^ m))).symm

lemma lineModRestr0Iso_hom (m : ℕ) :
    (lineModRestr0Iso (D := D) m).hom =
      (Scheme.Modules.restrictFunctor.{u} D.j0).map (kernel.ι (cechDiff m) ≫ biprod.fst) ≫
        c0Restr0Iso.hom := by
  let F := Scheme.Modules.restrictFunctor.{u} D.j0
  have hg : (graphKernelIso (ringPushTilde D.ι0Hom (D.t01 ^ m))).symm.hom =
      kernel.ι _ ≫ biprod.fst := rfl
  have hf : (mapBiprodIso F C0 C1).hom ≫ biprod.fst = F.map biprod.fst :=
    biprod.lift_fst _ _
  simp only [lineModRestr0Iso, Iso.trans_hom, hg, Category.assoc,
    kernel.mapIso_hom, kernel.lift_ι_assoc, biprod.mapIso_hom, biprod.map_fst,
    PreservesKernel.iso_hom, kernelComparison_comp_ι_assoc]
  rw [reassoc_of% hf, ← CategoryTheory.Functor.map_comp_assoc]

lemma lineMap_restr0 {m n : ℕ} (a : D.R0) (b : D.R1) (d : D.R01)
    (ha : D.ι0Hom a * D.t01 ^ n = d * D.t01 ^ m)
    (hb : D.ι1Hom b * (-1) = d * (-1)) :
    (lineModRestr0Iso m).inv ≫ (Scheme.Modules.restrictFunctor.{u} D.j0).map (lineMap a b d ha hb) ≫
      (lineModRestr0Iso n).hom = tilde.map (mulHom a) := by
  let F := Scheme.Modules.restrictFunctor.{u} D.j0
  have h1 : (lineModRestr0Iso m).hom ≫ tilde.map (mulHom a) =
      F.map (lineMap a b d ha hb) ≫ (lineModRestr0Iso n).hom := by
    rw [lineModRestr0Iso_hom m, lineModRestr0Iso_hom n, ← F.map_comp_assoc]
    have hlm : lineMap a b d ha hb ≫ kernel.ι (cechDiff n) ≫ biprod.fst =
        (kernel.ι (cechDiff m) ≫ biprod.fst) ≫ c0End a := by
      rw [← Category.assoc, lineMap, kernel.lift_ι, Category.assoc, biprod.map_fst, Category.assoc]
    rw [hlm, F.map_comp_assoc, Category.assoc]
    have hnat : F.map (c0End a) ≫ c0Restr0Iso.hom =
        c0Restr0Iso.hom ≫ tilde.map (mulHom a) :=
      (Scheme.Modules.restrictFunctorAdjCounitIso D.j0).hom.naturality (tilde.map (mulHom a))
    exact congrArg (F.map (kernel.ι (cechDiff m) ≫ biprod.fst) ≫ ·) hnat.symm
  rw [Iso.inv_comp_eq, h1]

noncomputable def c0Restr1Iso :
    C0.restrict D.j1 ≅ (Scheme.Modules.pushforward.{u} D.p1).obj (tilde (freeMod D.R01)) :=
  bc01.app (tilde (freeMod D.R0)) ≪≫
    (Scheme.Modules.pushforward.{u} D.p1).mapIso (Scheme.Modules.restrictUnitIso D.p0)

noncomputable def c01Restr1Iso :
    C01.restrict D.j1 ≅ (Scheme.Modules.pushforward.{u} D.p1).obj (tilde (freeMod D.R01)) :=
  (Scheme.Modules.restrictFunctor.{u} D.j1).mapIso (pushIso1.symm.app (tilde (freeMod D.R01))) ≪≫
    (Scheme.Modules.restrictFunctorAdjCounitIso D.j1).app _

noncomputable def c1Restr1Iso : C1.restrict D.j1 ≅ tilde (freeMod D.R1) :=
  (Scheme.Modules.restrictFunctorAdjCounitIso D.j1).app (tilde (freeMod D.R1))

lemma c1To01_restr1 (c : D.R01) :
    (c1Restr1Iso (D := D)).inv ≫ (Scheme.Modules.restrictFunctor.{u} D.j1).map (c1To01 c) ≫
        c01Restr1Iso.hom =
      ringPushTilde D.ι1Hom c :=
  same_restr_cTo01 D.j1 D.p1 D.j01 D.p1_comp_j1
    (tilde (freeMod D.R1)) (tilde (freeMod D.R01)) (ringPushTilde D.ι1Hom c)

lemma c0Restr1_c0To01_eq (m : ℕ) :
    (c0Restr1Iso (D := D)).inv ≫
        (Scheme.Modules.restrictFunctor.{u} D.j1).map (c0To01 (D.t01 ^ m)) ≫
      c01Restr1Iso.hom =
      (Scheme.Modules.pushforward.{u} D.p1).map (tilde.map (mulHom (D.t01 ^ m))) :=
  cross_restr_cTo01_eq D.j0 D.j1 D.j01 D.ι0Hom D.p1
    D.p0_comp_j0 D.p1_comp_j1 D.opens_bc_01 (D.t01 ^ m)

lemma isIso_push1_mul_t01_pow (m : ℕ) :
    IsIso ((Scheme.Modules.pushforward.{u} D.p1).map (tilde.map (mulHom (D.t01 ^ m)))) := by
  refine ⟨(Scheme.Modules.pushforward.{u} D.p1).map (tilde.map (mulHom (D.s01 ^ m))), ?_, ?_⟩
  · rw [← Functor.map_comp, ← tilde.map_comp]
    have : mulHom (D.t01 ^ m) ≫ mulHom (D.s01 ^ m) = 𝟙 (freeMod D.R01) :=
      ModuleCat.hom_ext (LinearMap.ext fun r => by
        change D.s01 ^ m * (D.t01 ^ m * r) = r
        rw [← mul_assoc, mul_comm (D.s01 ^ m), D.t01_pow_mul_s01_pow, one_mul])
    rw [this, tilde.map_id, CategoryTheory.Functor.map_id]
  · rw [← Functor.map_comp, ← tilde.map_comp]
    have : mulHom (D.s01 ^ m) ≫ mulHom (D.t01 ^ m) = 𝟙 (freeMod D.R01) :=
      ModuleCat.hom_ext (LinearMap.ext fun r => by
        change D.t01 ^ m * (D.s01 ^ m * r) = r
        rw [← mul_assoc, D.t01_pow_mul_s01_pow, one_mul])
    rw [this, tilde.map_id, CategoryTheory.Functor.map_id]

lemma lineModRestr1_sq (m : ℕ) :
    (Scheme.Modules.restrictFunctor.{u} D.j1).map (cechDiff m) ≫ c01Restr1Iso.hom =
      (mapBiprodIso (Scheme.Modules.restrictFunctor.{u} D.j1) C0 C1 ≪≫
        biprod.mapIso c0Restr1Iso c1Restr1Iso).hom ≫
      biprod.desc ((Scheme.Modules.pushforward.{u} D.p1).map (tilde.map (mulHom (D.t01 ^ m))))
        (-ringPushTilde D.ι1Hom 1) := by
  let F := Scheme.Modules.restrictFunctor.{u} D.j1
  have hneg : ringPushTilde D.ι1Hom (-1) = -ringPushTilde D.ι1Hom 1 := by
    rw [eq_neg_iff_add_eq_zero, ringPushTilde_add, neg_add_cancel, ringPushTilde_zero]
  rw [← Iso.inv_comp_eq]
  apply biprod.hom_ext'
  · rw [Iso.trans_inv, biprod.mapIso_inv, Category.assoc, biprod.inl_map_assoc,
      biprod.inl_desc]
    have hi : biprod.inl ≫ (mapBiprodIso F C0 C1).inv = F.map biprod.inl :=
      biprod.inl_desc _ _
    rw [reassoc_of% hi, ← F.map_comp_assoc, cechDiff, biprod.inl_desc]
    exact c0Restr1_c0To01_eq m
  · rw [Iso.trans_inv, biprod.mapIso_inv, Category.assoc, biprod.inr_map_assoc,
      biprod.inr_desc]
    have hi : biprod.inr ≫ (mapBiprodIso F C0 C1).inv = F.map biprod.inr :=
      biprod.inr_desc _ _
    rw [reassoc_of% hi, ← F.map_comp_assoc, cechDiff, biprod.inr_desc]
    exact (c1To01_restr1 (-1)).trans hneg

noncomputable def lineModRestr1Iso (m : ℕ) :
    (lineMod (D := D) m).restrict D.j1 ≅ tilde (freeMod D.R1) :=
  have := isIso_push1_mul_t01_pow (D := D) m
  PreservesKernel.iso (Scheme.Modules.restrictFunctor.{u} D.j1) (cechDiff m) ≪≫
    kernel.mapIso _ _
      (mapBiprodIso (Scheme.Modules.restrictFunctor.{u} D.j1) C0 C1 ≪≫
        biprod.mapIso c0Restr1Iso c1Restr1Iso)
      c01Restr1Iso (lineModRestr1_sq m) ≪≫
    (graphKernelRightIso
      ((Scheme.Modules.pushforward.{u} D.p1).map (tilde.map (mulHom (D.t01 ^ m))))
      (ringPushTilde D.ι1Hom 1)).symm

lemma lineModRestr1Iso_hom (m : ℕ) :
    (lineModRestr1Iso (D := D) m).hom =
      (Scheme.Modules.restrictFunctor.{u} D.j1).map (kernel.ι (cechDiff m) ≫ biprod.snd) ≫
        c1Restr1Iso.hom := by
  let F := Scheme.Modules.restrictFunctor.{u} D.j1
  have := isIso_push1_mul_t01_pow (D := D) m
  have hg : (graphKernelRightIso
      ((Scheme.Modules.pushforward.{u} D.p1).map (tilde.map (mulHom (D.t01 ^ m))))
      (ringPushTilde D.ι1Hom 1)).symm.hom = kernel.ι _ ≫ biprod.snd := rfl
  have hf : (mapBiprodIso F C0 C1).hom ≫ biprod.snd = F.map biprod.snd :=
    biprod.lift_snd _ _
  simp only [lineModRestr1Iso, Iso.trans_hom, hg, Category.assoc,
    kernel.mapIso_hom, kernel.lift_ι_assoc, biprod.mapIso_hom, biprod.map_snd,
    PreservesKernel.iso_hom, kernelComparison_comp_ι_assoc]
  rw [reassoc_of% hf, ← CategoryTheory.Functor.map_comp_assoc]

lemma lineMap_restr1 {m n : ℕ} (a : D.R0) (b : D.R1) (d : D.R01)
    (ha : D.ι0Hom a * D.t01 ^ n = d * D.t01 ^ m)
    (hb : D.ι1Hom b * (-1) = d * (-1)) :
    (lineModRestr1Iso m).inv ≫ (Scheme.Modules.restrictFunctor.{u} D.j1).map (lineMap a b d ha hb) ≫
      (lineModRestr1Iso n).hom = tilde.map (mulHom b) := by
  let F := Scheme.Modules.restrictFunctor.{u} D.j1
  have h1 : (lineModRestr1Iso m).hom ≫ tilde.map (mulHom b) =
      F.map (lineMap a b d ha hb) ≫ (lineModRestr1Iso n).hom := by
    rw [lineModRestr1Iso_hom m, lineModRestr1Iso_hom n, ← F.map_comp_assoc]
    have hlm : lineMap a b d ha hb ≫ kernel.ι (cechDiff n) ≫ biprod.snd =
        (kernel.ι (cechDiff m) ≫ biprod.snd) ≫ c1End b := by
      rw [← Category.assoc, lineMap, kernel.lift_ι, Category.assoc, biprod.map_snd, Category.assoc]
    rw [hlm, F.map_comp_assoc, Category.assoc]
    have hnat : F.map (c1End b) ≫ c1Restr1Iso.hom =
        c1Restr1Iso.hom ≫ tilde.map (mulHom b) :=
      (Scheme.Modules.restrictFunctorAdjCounitIso D.j1).hom.naturality (tilde.map (mulHom b))
    exact congrArg (F.map (kernel.ι (cechDiff m) ≫ biprod.snd) ≫ ·) hnat.symm
  rw [Iso.inv_comp_eq, h1]

def IsSplitPair {C : Type*} [Category* C] [Preadditive C] {A₁ A₂ A₃ : C}
    (f : A₁ ⟶ A₂) (g : A₂ ⟶ A₃) : Prop :=
  ∃ (r : A₂ ⟶ A₁) (s : A₃ ⟶ A₂),
    f ≫ g = 0 ∧ f ≫ r = 𝟙 A₁ ∧ s ≫ g = 𝟙 A₃ ∧ r ≫ f + g ≫ s = 𝟙 A₂

lemma isSplitPair_biprod {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]
    {A₁ A₂ A₃ B M : C} (eB : B ≅ A₂ ⊞ A₂)
    (e₁ : A₁ ≅ M) (e₂ : A₂ ≅ M) (e₃ : A₃ ≅ M)
    (f : A₁ ⟶ B) (g : B ⟶ A₃)
    (u₁ u₂ v₁ v₂ r₁ r₂ s₁ s₂ : M ⟶ M)
    (hu₁ : e₁.inv ≫ f ≫ eB.hom ≫ biprod.fst ≫ e₂.hom = u₁)
    (hu₂ : e₁.inv ≫ f ≫ eB.hom ≫ biprod.snd ≫ e₂.hom = u₂)
    (hv₁ : e₂.inv ≫ biprod.inl ≫ eB.inv ≫ g ≫ e₃.hom = v₁)
    (hv₂ : e₂.inv ≫ biprod.inr ≫ eB.inv ≫ g ≫ e₃.hom = v₂)
    (hz : u₁ ≫ v₁ + u₂ ≫ v₂ = 0)
    (hfr : u₁ ≫ r₁ + u₂ ≫ r₂ = 𝟙 M)
    (hsg : s₁ ≫ v₁ + s₂ ≫ v₂ = 𝟙 M)
    (h11 : r₁ ≫ u₁ + v₁ ≫ s₁ = 𝟙 M) (h12 : r₁ ≫ u₂ + v₁ ≫ s₂ = 0)
    (h21 : r₂ ≫ u₁ + v₂ ≫ s₁ = 0) (h22 : r₂ ≫ u₂ + v₂ ≫ s₂ = 𝟙 M) :
    IsSplitPair f g := by
  let eM : B ≅ M ⊞ M := eB ≪≫ biprod.mapIso e₂ e₂
  have hfe : f = e₁.hom ≫ biprod.lift u₁ u₂ ≫ eM.inv := by
    rw [← Iso.inv_comp_eq, Iso.eq_comp_inv]
    apply biprod.hom_ext
    · simpa [eM, Category.assoc] using hu₁
    · simpa [eM, Category.assoc] using hu₂
  have hge : g = eM.hom ≫ biprod.desc v₁ v₂ ≫ e₃.inv := by
    rw [← Iso.inv_comp_eq, Iso.eq_comp_inv]
    apply biprod.hom_ext'
    · simpa [eM, Category.assoc] using hv₁
    · simpa [eM, Category.assoc] using hv₂
  let r' : M ⊞ M ⟶ M := biprod.desc r₁ r₂
  let s' : M ⟶ M ⊞ M := biprod.lift s₁ s₂
  have hid' : r' ≫ biprod.lift u₁ u₂ + biprod.desc v₁ v₂ ≫ s' = 𝟙 (M ⊞ M) := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext
    · simpa [r', s', Preadditive.comp_add, Preadditive.add_comp, Category.assoc] using h11
    · simpa [r', s', Preadditive.comp_add, Preadditive.add_comp, Category.assoc] using h12
    · simpa [r', s', Preadditive.comp_add, Preadditive.add_comp, Category.assoc] using h21
    · simpa [r', s', Preadditive.comp_add, Preadditive.add_comp, Category.assoc] using h22
  refine ⟨eM.hom ≫ r' ≫ e₁.inv, e₃.hom ≫ s' ≫ eM.inv, ?_, ?_, ?_, ?_⟩
  · rw [hfe, hge]; simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [biprod.lift_desc_assoc, hz, zero_comp, comp_zero]
  · rw [hfe]; simp only [r', Category.assoc, Iso.inv_hom_id_assoc]
    rw [biprod.lift_desc_assoc, hfr, Category.id_comp, Iso.hom_inv_id]
  · rw [hge]; simp only [s', Category.assoc, Iso.inv_hom_id_assoc]
    rw [biprod.lift_desc_assoc, hsg, Category.id_comp, Iso.hom_inv_id]
  · rw [hfe, hge]
    have hcalc : (eM.hom ≫ r' ≫ e₁.inv) ≫ e₁.hom ≫ biprod.lift u₁ u₂ ≫ eM.inv +
        (eM.hom ≫ biprod.desc v₁ v₂ ≫ e₃.inv) ≫ e₃.hom ≫ s' ≫ eM.inv =
        eM.hom ≫ (r' ≫ biprod.lift u₁ u₂ + biprod.desc v₁ v₂ ≫ s') ≫ eM.inv := by
      simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc, Iso.inv_hom_id_assoc]
    rw [hcalc, hid', Category.id_comp, Iso.hom_inv_id]

lemma stalk_map_add {X : Scheme.{u}} (x : X) {M N : Scheme.Modules.{u} X} (u v : M ⟶ N) :
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      ((Scheme.Modules.toPresheaf X).map (u + v)) =
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map ((Scheme.Modules.toPresheaf X).map u) +
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      ((Scheme.Modules.toPresheaf X).map v) := by
  ext z
  obtain ⟨U, hxU, s, rfl⟩ := M.presheaf.exists_germ_eq z
  have h1 := TopCat.Presheaf.stalkFunctor_map_germ_apply U x hxU
    ((Scheme.Modules.toPresheaf X).map (u + v)) s
  have h2 := TopCat.Presheaf.stalkFunctor_map_germ_apply U x hxU
    ((Scheme.Modules.toPresheaf X).map u) s
  have h3 := TopCat.Presheaf.stalkFunctor_map_germ_apply U x hxU
    ((Scheme.Modules.toPresheaf X).map v) s
  have ha : (((Scheme.Modules.toPresheaf X).map (u + v)).app (op U)).hom s =
      (((Scheme.Modules.toPresheaf X).map u).app (op U)).hom s +
      (((Scheme.Modules.toPresheaf X).map v).app (op U)).hom s := rfl
  exact h1.trans ((congrArg (N.presheaf.germ U x hxU).hom ha).trans
    (((N.presheaf.germ U x hxU).hom.map_add _ _).trans (congrArg₂ (· + ·) h2.symm h3.symm)))

lemma stalk_exact_of_restrict_split {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    {A₁ A₂ A₃ : Scheme.Modules.{u} X} (f : A₁ ⟶ A₂) (g : A₂ ⟶ A₃)
    (hsp : IsSplitPair ((Scheme.Modules.restrictFunctor.{u} j).map f)
      ((Scheme.Modules.restrictFunctor.{u} j).map g)) (y : U) :
    let F := Scheme.Modules.toPresheaf X ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (j y)
    Function.Injective (F.map f).hom ∧
      Function.Exact (F.map f).hom (F.map g).hom ∧
      Function.Surjective (F.map g).hom := by
  intro F
  let G := Scheme.Modules.toPresheaf U ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y
  rcases hsp with ⟨r, s, hfg, hfr, hsg, hid⟩
  let η := Scheme.Modules.restrictStalkNatIso j y
  let fr := G.map r
  let fs := G.map s
  let ff := G.map ((Scheme.Modules.restrictFunctor.{u} j).map f)
  let fg := G.map ((Scheme.Modules.restrictFunctor.{u} j).map g)
  have hfg' : ff ≫ fg = 0 := by rw [← G.map_comp, hfg]; exact stalk_map_zero y
  have hfr' : ff ≫ fr = 𝟙 _ := by rw [← G.map_comp, hfr, G.map_id]
  have hsg' : fs ≫ fg = 𝟙 _ := by rw [← G.map_comp, hsg, G.map_id]
  have hid' : fr ≫ ff + fg ≫ fs = 𝟙 _ :=
    (congrArg₂ (· + ·) (G.map_comp _ _).symm (G.map_comp _ _).symm).trans
      ((stalk_map_add y _ _).symm.trans ((congrArg G.map hid).trans (G.map_id _)))
  let rX : F.obj A₂ ⟶ F.obj A₁ := (η.app A₂).inv ≫ fr ≫ (η.app A₁).hom
  let sX : F.obj A₃ ⟶ F.obj A₂ := (η.app A₃).inv ≫ fs ≫ (η.app A₂).hom
  have hfX : F.map f = (η.app A₁).inv ≫ ff ≫ (η.app A₂).hom := by
    rw [Iso.eq_inv_comp]; exact (η.hom.naturality f).symm
  have hgX : F.map g = (η.app A₂).inv ≫ fg ≫ (η.app A₃).hom := by
    rw [Iso.eq_inv_comp]; exact (η.hom.naturality g).symm
  have h1 : F.map f ≫ rX = 𝟙 _ := by
    rw [hfX]; simp only [rX, Category.assoc, Iso.hom_inv_id_assoc]
    rw [reassoc_of% hfr']; exact (η.app A₁).inv_hom_id
  have h2 : sX ≫ F.map g = 𝟙 _ := by
    rw [hgX]; simp only [sX, Category.assoc, Iso.hom_inv_id_assoc]
    rw [reassoc_of% hsg']; exact (η.app A₃).inv_hom_id
  have h0 : F.map f ≫ F.map g = 0 := by
    rw [hfX, hgX]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [reassoc_of% hfg', zero_comp, comp_zero]
  have h3 : rX ≫ F.map f + F.map g ≫ sX = 𝟙 _ := by
    rw [hfX, hgX]
    have hc : ((η.app A₂).inv ≫ fr ≫ (η.app A₁).hom) ≫ (η.app A₁).inv ≫ ff ≫ (η.app A₂).hom +
        ((η.app A₂).inv ≫ fg ≫ (η.app A₃).hom) ≫ (η.app A₃).inv ≫ fs ≫ (η.app A₂).hom =
        (η.app A₂).inv ≫ (fr ≫ ff + fg ≫ fs) ≫ (η.app A₂).hom := by
      simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc, Iso.hom_inv_id_assoc]
    exact hc.trans ((congrArg (fun k => (η.app A₂).inv ≫ k ≫ (η.app A₂).hom) hid').trans
      ((congrArg ((η.app A₂).inv ≫ ·) (Category.id_comp (η.app A₂).hom)).trans
        (η.app A₂).inv_hom_id))
  refine ⟨fun a b hab => ?_, fun b => ⟨fun hb => ⟨rX.hom b, ?_⟩, ?_⟩, fun c => ⟨sX.hom c, ?_⟩⟩
  · have := congrArg rX.hom hab
    rwa [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, h1] at this
  · have := ConcreteCategory.congr_hom h3 b
    change (F.map f).hom (rX.hom b) + sX.hom ((F.map g).hom b) = b at this
    rwa [hb, map_zero, add_zero] at this
  · rintro ⟨a, rfl⟩; exact ConcreteCategory.congr_hom h0 a
  · exact ConcreteCategory.congr_hom h2 c

lemma tilde_mul_comp {S : Type u} [CommRing S] (x y : S) :
    tilde.map (mulHom x) ≫ tilde.map (mulHom y) = tilde.map (mulHom (y * x)) := by
  rw [← tilde.map_comp]
  exact congrArg tilde.map (ModuleCat.hom_ext (LinearMap.ext fun r => by
    change y * (x * r) = y * x * r; exact (mul_assoc y x r).symm))

lemma tilde_mul_one {S : Type u} [CommRing S] :
    tilde.map (mulHom (1 : S)) = 𝟙 (tilde (freeMod S)) := by
  rw [← tilde.map_id]; exact congrArg tilde.map (ModuleCat.hom_ext (LinearMap.ext one_mul))

lemma tilde_mul_zero {S : Type u} [CommRing S] :
    tilde.map (mulHom (0 : S)) = 0 :=
  (congrArg tilde.map (ModuleCat.hom_ext (LinearMap.ext fun r => zero_mul r))).trans
    (tilde_map_zero _ _)

lemma tilde_mul_lin {S : Type u} [CommRing S] (a₁ b₁ a₂ b₂ c : S)
    (h : b₁ * a₁ + b₂ * a₂ = c) :
    tilde.map (mulHom a₁) ≫ tilde.map (mulHom b₁) +
      tilde.map (mulHom a₂) ≫ tilde.map (mulHom b₂) = tilde.map (mulHom c) := by
  rw [tilde_mul_comp, tilde_mul_comp, tilde_mul_add, h]

lemma lift_mapBiprod_fst {C E : Type*} [Category* C] [Category* E] [Preadditive C] [Preadditive E]
    [HasBinaryBiproducts C] [HasBinaryBiproducts E] (F : C ⥤ E) [F.Additive]
    {A B : C} {M : E} (e₁ : F.obj A ≅ M) (e₂ : F.obj B ≅ M) (f₁ f₂ : A ⟶ B) :
    e₁.inv ≫ F.map (biprod.lift f₁ f₂) ≫ (mapBiprodIso F B B).hom ≫ biprod.fst ≫ e₂.hom =
      e₁.inv ≫ F.map f₁ ≫ e₂.hom := by
  have hf : (mapBiprodIso F B B).hom ≫ biprod.fst = F.map biprod.fst := biprod.lift_fst _ _
  rw [reassoc_of% hf, ← F.map_comp_assoc, biprod.lift_fst]

lemma lift_mapBiprod_snd {C E : Type*} [Category* C] [Category* E] [Preadditive C] [Preadditive E]
    [HasBinaryBiproducts C] [HasBinaryBiproducts E] (F : C ⥤ E) [F.Additive]
    {A B : C} {M : E} (e₁ : F.obj A ≅ M) (e₂ : F.obj B ≅ M) (f₁ f₂ : A ⟶ B) :
    e₁.inv ≫ F.map (biprod.lift f₁ f₂) ≫ (mapBiprodIso F B B).hom ≫ biprod.snd ≫ e₂.hom =
      e₁.inv ≫ F.map f₂ ≫ e₂.hom := by
  have hf : (mapBiprodIso F B B).hom ≫ biprod.snd = F.map biprod.snd := biprod.lift_snd _ _
  rw [reassoc_of% hf, ← F.map_comp_assoc, biprod.lift_snd]

lemma inl_mapBiprod_desc {C E : Type*} [Category* C] [Category* E] [Preadditive C] [Preadditive E]
    [HasBinaryBiproducts C] [HasBinaryBiproducts E] (F : C ⥤ E) [F.Additive]
    {B A : C} {M : E} (e₂ : F.obj B ≅ M) (e₃ : F.obj A ≅ M) (g₁ g₂ : B ⟶ A) :
    e₂.inv ≫ biprod.inl ≫ (mapBiprodIso F B B).inv ≫ F.map (biprod.desc g₁ g₂) ≫ e₃.hom =
      e₂.inv ≫ F.map g₁ ≫ e₃.hom := by
  have hf : biprod.inl ≫ (mapBiprodIso F B B).inv = F.map biprod.inl := biprod.inl_desc _ _
  rw [reassoc_of% hf, ← F.map_comp_assoc, biprod.inl_desc]

lemma inr_mapBiprod_desc {C E : Type*} [Category* C] [Category* E] [Preadditive C] [Preadditive E]
    [HasBinaryBiproducts C] [HasBinaryBiproducts E] (F : C ⥤ E) [F.Additive]
    {B A : C} {M : E} (e₂ : F.obj B ≅ M) (e₃ : F.obj A ≅ M) (g₁ g₂ : B ⟶ A) :
    e₂.inv ≫ biprod.inr ≫ (mapBiprodIso F B B).inv ≫ F.map (biprod.desc g₁ g₂) ≫ e₃.hom =
      e₂.inv ≫ F.map g₂ ≫ e₃.hom := by
  have hf : biprod.inr ≫ (mapBiprodIso F B B).inv = F.map biprod.inr := biprod.inr_desc _ _
  rw [reassoc_of% hf, ← F.map_comp_assoc, biprod.inr_desc]

lemma isSplitPair_tilde0 {S : Type u} [CommRing S]
    {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]
    (F : C ⥤ Scheme.Modules.{u} (Spec (CommRingCat.of S))) [F.Additive]
    {L2 L1 L0 : C} (e2 : F.obj L2 ≅ tilde (freeMod S))
    (e1 : F.obj L1 ≅ tilde (freeMod S)) (e0 : F.obj L0 ≅ tilde (freeMod S))
    (f1 f2 : L2 ⟶ L1) (g1 g2 : L1 ⟶ L0) (t : S)
    (hf1 : e2.inv ≫ F.map f1 ≫ e1.hom = tilde.map (mulHom (-t)))
    (hf2 : e2.inv ≫ F.map f2 ≫ e1.hom = tilde.map (mulHom (1 : S)))
    (hg1 : e1.inv ≫ F.map g1 ≫ e0.hom = tilde.map (mulHom (1 : S)))
    (hg2 : e1.inv ≫ F.map g2 ≫ e0.hom = tilde.map (mulHom t)) :
    IsSplitPair (F.map (biprod.lift f1 f2)) (F.map (biprod.desc g1 g2)) :=
  isSplitPair_biprod (mapBiprodIso F L1 L1) e2 e1 e0
    (F.map (biprod.lift f1 f2)) (F.map (biprod.desc g1 g2))
    (tilde.map (mulHom (-t))) (tilde.map (mulHom (1 : S)))
    (tilde.map (mulHom (1 : S))) (tilde.map (mulHom t))
    (tilde.map (mulHom (0 : S))) (tilde.map (mulHom (1 : S)))
    (tilde.map (mulHom (1 : S))) (tilde.map (mulHom (0 : S)))
    ((lift_mapBiprod_fst F e2 e1 f1 f2).trans hf1)
    ((lift_mapBiprod_snd F e2 e1 f1 f2).trans hf2)
    ((inl_mapBiprod_desc F e1 e0 g1 g2).trans hg1)
    ((inr_mapBiprod_desc F e1 e0 g1 g2).trans hg2)
    ((tilde_mul_lin (-t) 1 1 t 0 (by ring)).trans tilde_mul_zero)
    ((tilde_mul_lin (-t) 0 1 1 1 (by ring)).trans tilde_mul_one)
    ((tilde_mul_lin 1 1 0 t 1 (by ring)).trans tilde_mul_one)
    ((tilde_mul_lin 0 (-t) 1 1 1 (by ring)).trans tilde_mul_one)
    ((tilde_mul_lin (0 : S) 1 1 0 0 (by ring)).trans tilde_mul_zero)
    ((tilde_mul_lin 1 (-t) t 1 0 (by ring)).trans tilde_mul_zero)
    ((tilde_mul_lin 1 1 t 0 1 (by ring)).trans tilde_mul_one)

lemma isSplitPair_tilde1 {S : Type u} [CommRing S]
    {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]
    (F : C ⥤ Scheme.Modules.{u} (Spec (CommRingCat.of S))) [F.Additive]
    {L2 L1 L0 : C} (e2 : F.obj L2 ≅ tilde (freeMod S))
    (e1 : F.obj L1 ≅ tilde (freeMod S)) (e0 : F.obj L0 ≅ tilde (freeMod S))
    (f1 f2 : L2 ⟶ L1) (g1 g2 : L1 ⟶ L0) (s : S)
    (hf1 : e2.inv ≫ F.map f1 ≫ e1.hom = tilde.map (mulHom (-1 : S)))
    (hf2 : e2.inv ≫ F.map f2 ≫ e1.hom = tilde.map (mulHom s))
    (hg1 : e1.inv ≫ F.map g1 ≫ e0.hom = tilde.map (mulHom s))
    (hg2 : e1.inv ≫ F.map g2 ≫ e0.hom = tilde.map (mulHom (1 : S))) :
    IsSplitPair (F.map (biprod.lift f1 f2)) (F.map (biprod.desc g1 g2)) :=
  isSplitPair_biprod (mapBiprodIso F L1 L1) e2 e1 e0
    (F.map (biprod.lift f1 f2)) (F.map (biprod.desc g1 g2))
    (tilde.map (mulHom (-1 : S))) (tilde.map (mulHom s))
    (tilde.map (mulHom s)) (tilde.map (mulHom (1 : S)))
    (tilde.map (mulHom (-1 : S))) (tilde.map (mulHom (0 : S)))
    (tilde.map (mulHom (0 : S))) (tilde.map (mulHom (1 : S)))
    ((lift_mapBiprod_fst F e2 e1 f1 f2).trans hf1)
    ((lift_mapBiprod_snd F e2 e1 f1 f2).trans hf2)
    ((inl_mapBiprod_desc F e1 e0 g1 g2).trans hg1)
    ((inr_mapBiprod_desc F e1 e0 g1 g2).trans hg2)
    ((tilde_mul_lin (-1) s s 1 0 (by ring)).trans tilde_mul_zero)
    ((tilde_mul_lin (-1) (-1) s 0 1 (by ring)).trans tilde_mul_one)
    ((tilde_mul_lin 0 s 1 1 1 (by ring)).trans tilde_mul_one)
    ((tilde_mul_lin (-1) (-1) s 0 1 (by ring)).trans tilde_mul_one)
    ((tilde_mul_lin (-1) s s 1 0 (by ring)).trans tilde_mul_zero)
    ((tilde_mul_lin (0 : S) (-1) 1 0 0 (by ring)).trans tilde_mul_zero)
    ((tilde_mul_lin 0 s 1 1 1 (by ring)).trans tilde_mul_one)

lemma euler_restr0_split :
    IsSplitPair ((Scheme.Modules.restrictFunctor.{u} D.j0).map (eulerU (D := D)))
      ((Scheme.Modules.restrictFunctor.{u} D.j0).map (eulerV (D := D))) :=
  isSplitPair_tilde0 (Scheme.Modules.restrictFunctor.{u} D.j0)
    (lineModRestr0Iso 2) (lineModRestr0Iso 1) (lineModRestr0Iso 0)
    eulerU1 eulerU2 eulerV1 eulerV2 D.tElem
    (lineMap_restr0 (-D.tElem) (-1) (-1) _ _) (lineMap_restr0 1 D.sElem D.s01 _ _)
    (lineMap_restr0 1 D.sElem D.s01 _ _) (lineMap_restr0 D.tElem 1 1 _ _)

lemma euler_restr1_split :
    IsSplitPair ((Scheme.Modules.restrictFunctor.{u} D.j1).map (eulerU (D := D)))
      ((Scheme.Modules.restrictFunctor.{u} D.j1).map (eulerV (D := D))) :=
  isSplitPair_tilde1 (Scheme.Modules.restrictFunctor.{u} D.j1)
    (lineModRestr1Iso 2) (lineModRestr1Iso 1) (lineModRestr1Iso 0)
    eulerU1 eulerU2 eulerV1 eulerV2 D.sElem
    (lineMap_restr1 (-D.tElem) (-1) (-1) _ _) (lineMap_restr1 1 D.sElem D.s01 _ _)
    (lineMap_restr1 1 D.sElem D.s01 _ _) (lineMap_restr1 D.tElem 1 1 _ _)

lemma euler_shortExact :
    (ShortComplex.mk (eulerU (D := D)) (eulerV (D := D)) eulerU_comp_eulerV).ShortExact := by
  have h0 := euler_restr0_split (D := D)
  have h1 := euler_restr1_split (D := D)
  refine shortExact_of_stalks (eulerU (D := D)) (eulerV (D := D)) eulerU_comp_eulerV fun x => ?_
  have hx : x ∈ D.U0 ∨ x ∈ D.U1 := by
    have : x ∈ (D.U0 ⊔ D.U1 : D.X.Opens) := by rw [D.cover]; trivial
    exact this
  rcases hx with hx0 | hx1
  · rcases (show x ∈ D.j0.opensRange by rwa [D.j0_range]) with ⟨y, rfl⟩
    exact stalk_exact_of_restrict_split D.j0 eulerU eulerV h0 y
  · rcases (show x ∈ D.j1.opensRange by rwa [D.j1_range]) with ⟨y, rfl⟩
    exact stalk_exact_of_restrict_split D.j1 eulerU eulerV h1 y

/-! ### Part 9: `lineMod 0 ≅ 𝒪_{ℙ¹}`, `Hom(𝒪_{ℙ¹}, 𝒪(-1)) = 0`, and main disproof -/

noncomputable def restrUnitIso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] :
    (unitMod Y).restrict f ≅ unitMod X :=
  { hom := (Scheme.Modules.restrictUnitIso f).hom
    inv := (Scheme.Modules.restrictUnitIso f).inv
    hom_inv_id := (Scheme.Modules.restrictUnitIso f).hom_inv_id
    inv_hom_id := (Scheme.Modules.restrictUnitIso f).inv_hom_id }

noncomputable def unitToC0 : unitMod D.X ⟶ C0 (D := D) :=
  ((Scheme.Modules.restrictAdjunction D.j0).homEquiv _ _) (restrUnitIso D.j0).hom

noncomputable def unitToC1 : unitMod D.X ⟶ C1 (D := D) :=
  ((Scheme.Modules.restrictAdjunction D.j1).homEquiv _ _) (restrUnitIso D.j1).hom

lemma unitToC_diff_zero : biprod.lift (unitToC0 (D := D)) unitToC1 ≫ cechDiff 0 = 0 := by
  apply unit_hom_eq_zero_top (X := D.X)
  have hup : ∀ {S : Type u} [CommRing S] (f : Spec (CommRingCat.of S) ⟶ D.X) [IsOpenImmersion f],
      ((((Scheme.Modules.restrictAdjunction f).homEquiv (unitMod D.X) (tilde (freeMod S)))
        (restrUnitIso f).hom).app ⊤).hom (1 : Γ(D.X, ⊤)) = pushTopSec f (1 : S) := by
    intro S _ f _
    have h1 : ((f.appIso ⊤).hom).hom ((D.X.presheaf.map (f ''ᵁ ⊤).leTop.op).hom (1 : Γ(D.X, ⊤))) =
        ((Spec (CommRingCat.of S)).presheaf.map (f ⁻¹ᵁ ⊤).leTop.op).hom
          (1 : Γ(Spec (CommRingCat.of S), ⊤)) := by rw [map_one, map_one, map_one]; rfl
    exact h1.trans (congrArg ((tilde (freeMod S)).presheaf.map (f ⁻¹ᵁ ⊤).leTop.op).hom
      (sTopOf_one (S := S)).symm)
  have hc0 : ((unitToC0 (D := D)).app ⊤).hom (1 : Γ(D.X, ⊤)) = pushTopSec D.j0 1 := hup D.j0
  have hc1 : ((unitToC1 (D := D)).app ⊤).hom (1 : Γ(D.X, ⊤)) = pushTopSec D.j1 1 := hup D.j1
  have ht0 : ((c0To01 (D := D) 1).app ⊤).hom (pushTopSec D.j0 1) = pushTopSec D.j01 1 :=
    (c0To01_top_eval (D := D) 1 1).trans (congrArg (pushTopSec D.j01) (by rw [map_one, one_mul]))
  have ht1 : ((c1To01 (D := D) (-1)).app ⊤).hom (pushTopSec D.j1 1) = pushTopSec D.j01 (-1) :=
    (c1To01_top_eval (D := D) (-1) 1).trans
      (congrArg (pushTopSec D.j01) (by rw [map_one, one_mul]))
  have heq : biprod.lift (unitToC0 (D := D)) unitToC1 ≫ cechDiff 0 =
      unitToC0 (D := D) ≫ c0To01 1 + unitToC1 (D := D) ≫ c1To01 (-1) := by
    have hd : cechDiff (D := D) 0 = biprod.desc (c0To01 1) (c1To01 (-1)) := by
      rw [cechDiff, pow_zero]
    rw [hd, biprod.lift_desc]
  have hsum : (((biprod.lift (unitToC0 (D := D)) unitToC1 ≫ cechDiff 0).app ⊤).hom
      (1 : Γ(D.X, ⊤))) =
      ((c0To01 (D := D) 1).app ⊤).hom (((unitToC0 (D := D)).app ⊤).hom (1 : Γ(D.X, ⊤))) +
      ((c1To01 (D := D) (-1)).app ⊤).hom (((unitToC1 (D := D)).app ⊤).hom (1 : Γ(D.X, ⊤))) :=
    (congrArg (fun k : unitMod D.X ⟶ C01 (D := D) => (k.app ⊤).hom (1 : Γ(D.X, ⊤))) heq).trans
      (hom_add_comp_top (unitToC0 (D := D)) (c0To01 1) unitToC1 (c1To01 (-1)) (1 : Γ(D.X, ⊤)))
  rw [hsum, hc0, ht0, hc1, ht1, pushTopSec_neg, add_neg_cancel]

noncomputable def unitToLine0 : unitMod D.X ⟶ lineMod (D := D) 0 :=
  kernel.lift (cechDiff (D := D) 0) (biprod.lift (unitToC0 (D := D)) unitToC1) unitToC_diff_zero

lemma isIso_of_comp_eq_hom {C : Type*} [Category* C] {A B T : C}
    (eL : A ≅ T) (eR : B ≅ T) (f : A ⟶ B) (h : f ≫ eR.hom = eL.hom) : IsIso f := by
  have hf : f = eL.hom ≫ eR.inv := (Iso.eq_comp_inv eR).mpr h
  rw [hf]; exact IsIso.comp_isIso

lemma isIso_stalk_of_restrict_iso {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    {A B : Scheme.Modules.{u} X} (f : A ⟶ B)
    (hf : IsIso ((Scheme.Modules.restrictFunctor.{u} j).map f)) (y : U) :
    IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (j y)).map
      ((Scheme.Modules.toPresheaf X).map f)) := by
  let eU := (Scheme.Modules.restrictStalkNatIso j y).app A
  let eL := (Scheme.Modules.restrictStalkNatIso j y).app B
  let eM := (Scheme.Modules.toPresheaf U ⋙
    TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y).mapIso (@asIso _ _ _ _ _ hf)
  have heq : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (j y)).map
      ((Scheme.Modules.toPresheaf X).map f) = (eU.symm ≪≫ eM ≪≫ eL).hom :=
    (eU.inv_hom_id_assoc _).symm.trans
      (congrArg (eU.inv ≫ ·) ((Scheme.Modules.restrictStalkNatIso j y).hom.naturality f).symm)
  rw [heq]; exact Iso.isIso_hom _

lemma isIso_unitToLine0 : IsIso (unitToLine0 (D := D)) := by
  have h0iso : IsIso ((Scheme.Modules.restrictFunctor.{u} D.j0).map (unitToLine0 (D := D))) := by
    let eL : (unitMod D.X).restrict D.j0 ≅ tilde (freeMod D.R0) := restrUnitIso D.j0
    let eR : (lineMod (D := D) 0).restrict D.j0 ≅ tilde (freeMod D.R0) :=
      lineModRestr0Iso (D := D) 0
    refine isIso_of_comp_eq_hom eL eR _ ?_
    have hadj : (Scheme.Modules.restrictFunctor.{u} D.j0).map (unitToC0 (D := D)) ≫
        c0Restr0Iso.hom = eL.hom :=
      ((Scheme.Modules.restrictAdjunction D.j0).homEquiv_counit _ _ _).symm.trans
        (Equiv.symm_apply_apply _ _)
    have hcomp : unitToLine0 (D := D) ≫ kernel.ι (cechDiff 0) ≫ biprod.fst = unitToC0 (D := D) := by
      rw [← Category.assoc, unitToLine0, kernel.lift_ι, biprod.lift_fst]
    exact (congrArg _ (lineModRestr0Iso_hom 0)).trans
      (((Scheme.Modules.restrictFunctor.{u} D.j0).map_comp_assoc _ _ _).symm.trans
        ((congrArg (fun k => (Scheme.Modules.restrictFunctor.{u} D.j0).map k ≫ c0Restr0Iso.hom)
          hcomp).trans hadj))
  have h1iso : IsIso ((Scheme.Modules.restrictFunctor.{u} D.j1).map (unitToLine0 (D := D))) := by
    let eL : (unitMod D.X).restrict D.j1 ≅ tilde (freeMod D.R1) := restrUnitIso D.j1
    let eR : (lineMod (D := D) 0).restrict D.j1 ≅ tilde (freeMod D.R1) :=
      lineModRestr1Iso (D := D) 0
    refine isIso_of_comp_eq_hom eL eR _ ?_
    have hadj : (Scheme.Modules.restrictFunctor.{u} D.j1).map (unitToC1 (D := D)) ≫
        c1Restr1Iso.hom = eL.hom :=
      ((Scheme.Modules.restrictAdjunction D.j1).homEquiv_counit _ _ _).symm.trans
        (Equiv.symm_apply_apply _ _)
    have hcomp : unitToLine0 (D := D) ≫ kernel.ι (cechDiff 0) ≫ biprod.snd = unitToC1 (D := D) := by
      rw [← Category.assoc, unitToLine0, kernel.lift_ι, biprod.lift_snd]
    exact (congrArg _ (lineModRestr1Iso_hom 0)).trans
      (((Scheme.Modules.restrictFunctor.{u} D.j1).map_comp_assoc _ _ _).symm.trans
        ((congrArg (fun k => (Scheme.Modules.restrictFunctor.{u} D.j1).map k ≫ c1Restr1Iso.hom)
          hcomp).trans hadj))
  refine isIso_of_stalk_iso unitToLine0 fun x => ?_
  have hx : x ∈ D.U0 ∨ x ∈ D.U1 := by
    have : x ∈ (D.U0 ⊔ D.U1 : D.X.Opens) := by rw [D.cover]; trivial
    exact this
  rcases hx with hx0' | hx1'
  · rcases (show x ∈ D.j0.opensRange by rwa [D.j0_range]) with ⟨y, rfl⟩
    exact isIso_stalk_of_restrict_iso D.j0 unitToLine0 h0iso y
  · rcases (show x ∈ D.j1.opensRange by rwa [D.j1_range]) with ⟨y, rfl⟩
    exact isIso_stalk_of_restrict_iso D.j1 unitToLine0 h1iso y

lemma hom_unit_lineMod1_eq_zero (φ : unitMod D.X ⟶ lineMod (D := D) 1) :
    φ = 0 := by
  let φ0 : unitMod D.X ⟶ C0 (D := D) := φ ≫ kernel.ι (cechDiff 1) ≫ biprod.fst
  let φ1 : unitMod D.X ⟶ C1 (D := D) := φ ≫ kernel.ι (cechDiff 1) ≫ biprod.snd
  obtain ⟨a, ha⟩ := pushTopSec_surj D.j0 ((φ0.app ⊤).hom (1 : Γ(D.X, ⊤)))
  obtain ⟨b, hb⟩ := pushTopSec_surj D.j1 ((φ1.app ⊤).hom (1 : Γ(D.X, ⊤)))
  have hcond : φ0 ≫ c0To01 D.t01 + φ1 ≫ c1To01 (-1) = 0 := by
    let ι1 : lineMod (D := D) 1 ⟶ C0 (D := D) ⊞ C1 (D := D) := kernel.ι (cechDiff (D := D) 1)
    have hd : cechDiff (D := D) 1 = biprod.desc (c0To01 D.t01) (c1To01 (-1)) := by
      rw [cechDiff, pow_one]
    have hk : ι1 ≫ cechDiff (D := D) 1 = 0 := kernel.condition (cechDiff (D := D) 1)
    rw [hd, biprod.desc_eq] at hk
    have hc := congrArg (φ ≫ ·) hk
    simpa only [φ0, φ1, ι1, Preadditive.comp_add, Category.assoc, comp_zero] using hc
  have hz01 : ((0 : unitMod D.X ⟶ C01 (D := D)).app ⊤).hom (1 : Γ(D.X, ⊤)) = 0 := rfl
  have htop0 : ((c0To01 (D := D) D.t01).app ⊤).hom ((φ0.app ⊤).hom (1 : Γ(D.X, ⊤))) +
      ((c1To01 (D := D) (-1)).app ⊤).hom ((φ1.app ⊤).hom (1 : Γ(D.X, ⊤))) = 0 :=
    (hom_add_comp_top φ0 (c0To01 D.t01) φ1 (c1To01 (-1)) (1 : Γ(D.X, ⊤))).symm.trans
      ((congrArg (fun k : unitMod D.X ⟶ C01 (D := D) =>
        (k.app ⊤).hom (1 : Γ(D.X, ⊤))) hcond).trans hz01)
  rw [← ha, ← hb, c0To01_top_eval, c1To01_top_eval, ← pushTopSec_add, ← pushTopSec_zero] at htop0
  have hab : D.t01 * D.ι0Hom a = D.ι1Hom b := by
    have h0 := pushTopSec_injective D.j01 htop0
    rw [mul_comm (D.ι0Hom a) D.t01, mul_neg, mul_one] at h0
    exact add_neg_eq_zero.mp h0
  obtain ⟨rfl, rfl⟩ := D.no_global_O_neg1 a b hab
  rw [pushTopSec_zero] at ha hb
  have hφ0 : φ0 = 0 := unit_hom_eq_zero_top ha.symm
  have hφ1 : φ1 = 0 := unit_hom_eq_zero_top hb.symm
  rw [← cancel_mono (kernel.ι (cechDiff 1)), zero_comp]
  apply biprod.hom_ext
  · simpa only [φ0, Category.assoc, zero_comp] using hφ0
  · simpa only [φ1, Category.assoc, zero_comp] using hφ1

lemma id_unitQcoh_ne_zero : (𝟙 (unitQcoh D.X) : unitQcoh D.X ⟶ unitQcoh D.X) ≠ 0 := by
  intro h
  have h1 := congrArg (fun k : unitQcoh D.X ⟶ unitQcoh D.X =>
    (((Scheme.Modules.restrictFunctor.{u} D.j0).map k.hom).app ⊤).hom
      (1 : Γ(D.X, D.j0 ''ᵁ ⊤))) h
  have h10 : (1 : Γ(D.X, D.j0 ''ᵁ ⊤)) = 0 := h1
  have : Nontrivial D.R0 := D.nontrivial_R0
  have : Nontrivial (Γ(Spec (CommRingCat.of D.R0), ⊤) : Type u) :=
    (Scheme.ΓSpecIso (CommRingCat.of D.R0)).commRingCatIsoToRingEquiv.toEquiv.nontrivial
  have : Nontrivial (Γ(D.X, D.j0 ''ᵁ ⊤) : Type u) :=
    (D.j0.appIso ⊤).commRingCatIsoToRingEquiv.toEquiv.nontrivial
  exact one_ne_zero h10

lemma not_isCategoricalFlat_unitQcoh : ¬ IsCategoricalFlat (unitQcoh D.X) := by
  intro hflat
  have hq2 := lineMod_isQuasicoherent (D := D) 2
  have := lineMod_isQuasicoherent (D := D) 1
  have hq11 : (lineMod (D := D) 1 ⊞ lineMod (D := D) 1).IsQuasicoherent :=
    D.hqcoh_biprod (lineMod (D := D) 1) (lineMod (D := D) 1)
  let e0 : lineMod (D := D) 0 ≅ (unitQcoh D.X).obj :=
    (@asIso _ _ _ _ (unitToLine0 (D := D)) (isIso_unitToLine0 (D := D))).symm
  let A : Qcoh D.X := ⟨lineMod (D := D) 2, hq2⟩
  let l11 : Scheme.Modules.{u} D.X := lineMod (D := D) 1 ⊞ lineMod (D := D) 1
  let B : Qcoh D.X := ⟨l11, hq11⟩
  let f : A ⟶ B := ObjectProperty.homMk (eulerU (D := D))
  let g : B ⟶ unitQcoh D.X := ObjectProperty.homMk (eulerV (D := D) ≫ e0.hom)
  have hfg : f.hom ≫ g.hom = 0 :=
    ((Category.assoc (eulerU (D := D)) (eulerV (D := D)) e0.hom).symm.trans
      ((congrArg (· ≫ e0.hom) (eulerU_comp_eulerV (D := D))).trans zero_comp))
  let e0' : (lineMod (D := D) 0 : SheafOfModules.{u} D.X.ringCatSheaf) ≅ (unitQcoh D.X).obj :=
    { hom := e0.hom, inv := e0.inv, hom_inv_id := e0.hom_inv_id, inv_hom_id := e0.inv_hom_id }
  let S0 : ShortComplex (SheafOfModules.{u} D.X.ringCatSheaf) :=
    ShortComplex.mk (eulerU (D := D) : A.obj ⟶ B.obj)
      (eulerV (D := D) : B.obj ⟶ (lineMod (D := D) 0 : SheafOfModules.{u} D.X.ringCatSheaf))
      (eulerU_comp_eulerV (D := D))
  have hse0 : S0.ShortExact := euler_shortExact (D := D)
  have hse : (ShortComplex.mk f.hom g.hom hfg).ShortExact :=
    ShortComplex.shortExact_of_iso
      (ShortComplex.isoMk (S₁ := S0) (S₂ := ShortComplex.mk f.hom g.hom hfg)
        (Iso.refl _) (Iso.refl _) e0'
        (Category.id_comp _) (Category.id_comp _))
      hse0
  have hpure := hflat f g ⟨hfg, hse⟩
  have hsurj := (hpure.2 (unitQcoh D.X) (unit_isFinitePresentation D.X)).2.2
  obtain ⟨β, hβ⟩ := hsurj (𝟙 (unitQcoh D.X))
  have hβ0 : β = 0 := by
    apply ObjectProperty.hom_ext
    let β' : unitMod D.X ⟶ l11 := β.hom
    show β' = (0 : unitMod D.X ⟶ l11)
    apply biprod.hom_ext
    · exact (hom_unit_lineMod1_eq_zero (β' ≫ biprod.fst)).trans zero_comp.symm
    · exact (hom_unit_lineMod1_eq_zero (β' ≫ biprod.snd)).trans zero_comp.symm
  have h0g : (0 : unitQcoh D.X ⟶ B) ≫ g = 0 := ObjectProperty.hom_ext _ zero_comp
  exact id_unitQcoh_ne_zero (hβ.symm.trans ((congrArg (· ≫ g) hβ0).trans h0g))

end AbstractChartProof

noncomputable def p1Setup : ChartSetup.{u} where
  K := BaseField.{u}
  fieldK := inferInstance
  X := P1.{u}
  R0 := R0.{u}
  ring0 := inferInstance
  alg0 := inferInstance
  nontrivial_R0 := nontrivial_R0
  R1 := R1.{u}
  ring1 := inferInstance
  alg1 := inferInstance
  R01 := R01.{u}
  ring01 := inferInstance
  U0 := U0.{u}
  U1 := U1.{u}
  cover := p1_cover
  j0 := j0.{u}
  open_j0 := inferInstance
  j0_range := Proj.opensRange_awayι Grading2 x0 hx0 Nat.one_pos
  j1 := j1.{u}
  open_j1 := inferInstance
  j1_range := Proj.opensRange_awayι Grading2 x1 hx1 Nat.one_pos
  j01 := j01.{u}
  open_j01 := inferInstance
  ι0Hom := ι0Hom.{u}
  ι1Hom := ι1Hom.{u}
  open_p0 := inferInstance
  open_p1 := inferInstance
  p0_comp_j0 := p0_comp_j0
  p1_comp_j1 := p1_comp_j1
  opens_bc_01 := opens_bc_01
  opens_bc_10 := opens_bc_10
  hqcoh_of_restr := isQuasicoherent_of_restrict_j0_j1
  hqcoh_kernel := fun g => isQuasicoherent_kernel_p1 g
  hqcoh_biprod := fun A B => isQuasicoherent_biprod_p1 A B
  tElem := tElem.{u}
  sElem := sElem.{u}
  t01_mul_s01 := t01_mul_s01
  no_global_O_neg1 := no_global_O_neg1

end MO165722Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_165722.main) := by
  intro hmain
  have : CompactSpace MO165722Disproof.P1 := MO165722Disproof.p1_compactSpace
  let E := MO165722Disproof.Eqcoh (D := MO165722Disproof.p1Setup)
  have hE := MO165722Disproof.Eqcoh_isInjectiveCogenerator (D := MO165722Disproof.p1Setup)
  have hiff := hmain MO165722Disproof.P1 MO165722Disproof.p1_isSemiSeparated
    E hE (MO165722Disproof.unitQcoh MO165722Disproof.P1) E
    (MO165722Disproof.unitQcoh_isInternalHom MO165722Disproof.P1 E)
  have hfp : OMA.S_mo_165722.IsFpInjective E :=
    MO165722Disproof.isFpInjective_of_injective E hE.1
  exact MO165722Disproof.not_isCategoricalFlat_unitQcoh
    (D := MO165722Disproof.p1Setup) (hiff.mpr hfp)
