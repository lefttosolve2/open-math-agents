import OMAStatements.S_mo_446795
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.QuasiIso
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.Away.Basic

open CategoryTheory Limits

namespace Mo446795Proof

/-! ### 1. General homological helpers in `ModuleCat R` -/

lemma projective_of_basis {R N ι : Type} [CommRing R] [AddCommGroup N] [Module R N]
    (b : Module.Basis ι R N) : Projective (ModuleCat.of R N) := by
  exact ModuleCat.projective_of_free b

lemma isZero_punit (R : Type) [CommRing R] : Limits.IsZero (ModuleCat.of R PUnit) := by
  rw [Limits.IsZero.iff_id_eq_zero]; ext ⟨⟩

lemma isZero_elem {R : Type} [CommRing R] {N : ModuleCat R} (hN : Limits.IsZero N) (y : N) :
    y = 0 := by
  have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (hN.eq_of_src (𝟙 N) 0)) y
  simpa using h

lemma projective_punit (R : Type) [CommRing R] : Projective (ModuleCat.of R PUnit) :=
  ⟨fun _ _ => ⟨0, (isZero_punit R).eq_of_src _ _⟩⟩

lemma projective_finsupp (R : Type) [CommRing R] : Projective (ModuleCat.of R (ℕ →₀ R)) :=
  projective_of_basis (Finsupp.basisSingleOne (ι := ℕ) (R := R))

lemma projective_self (R : Type) [CommRing R] : Projective (ModuleCat.of R R) :=
  projective_of_basis (Module.Basis.singleton PUnit R)

lemma projective_prod (R : Type) [CommRing R] : Projective (ModuleCat.of R (R × R)) :=
  projective_of_basis (Module.Basis.ofEquivFun
    { toFun := fun (p : R × R) (i : Fin 2) => if i = 0 then p.1 else p.2
      invFun := fun f => (f 0, f 1)
      map_add' := fun _ _ => funext fun i => by fin_cases i <;> rfl
      map_smul' := fun _ _ => funext fun i => by fin_cases i <;> rfl
      left_inv := fun _ => rfl
      right_inv := fun f => funext fun i => by fin_cases i <;> rfl })

/-- Elementwise criterion for `QuasiIso` of a morphism of cochain complexes of `R`-modules. -/
lemma moduleCat_quasiIso_of_cycles {R : Type} [CommRing R]
    {K L : CochainComplex (ModuleCat R) ℤ} (φ : K ⟶ L)
    (hsurj : ∀ (i : ℤ) (y : L.X i), L.d i (i + 1) y = 0 →
      ∃ x : K.X i, K.d i (i + 1) x = 0 ∧ ∃ z : L.X (i - 1), L.d (i - 1) i z = φ.f i x - y)
    (hinj : ∀ (i : ℤ) (x : K.X i), K.d i (i + 1) x = 0 →
      (∃ z : L.X (i - 1), L.d (i - 1) i z = φ.f i x) →
      ∃ w : K.X (i - 1), K.d (i - 1) i w = x) :
    QuasiIso φ := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff' φ (i - 1) i (i + 1) (by simp) (by simp)]
  set S₁ := K.sc' (i - 1) i (i + 1)
  set S₂ := L.sc' (i - 1) i (i + 1)
  set ψ : S₁ ⟶ S₂ := (HomologicalComplex.shortComplexFunctor' _ _ (i - 1) i (i + 1)).map φ
  let d₁ := S₁.moduleCatLeftHomologyData
  let d₂ := S₂.moduleCatLeftHomologyData
  rw [ShortComplex.quasiIso_iff_isIso_leftHomologyMap' ψ d₁ d₂,
    ConcreteCategory.isIso_iff_bijective]
  constructor
  · intro a b hab
    obtain ⟨⟨xa, hxa⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨⟨xb, hxb⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    have h1 : (ShortComplex.leftHomologyMap' ψ d₁ d₂).hom
        (Submodule.Quotient.mk (⟨xa, hxa⟩ - ⟨xb, hxb⟩)) = 0 :=
      (congrArg (ShortComplex.leftHomologyMap' ψ d₁ d₂).hom
        (Submodule.Quotient.mk_sub (p := S₁.moduleCatToCycles.range) (x := ⟨xa, hxa⟩) (y := ⟨xb, hxb⟩))).trans
        ((map_sub (ShortComplex.leftHomologyMap' ψ d₁ d₂).hom
          (Submodule.Quotient.mk ⟨xa, hxa⟩) (Submodule.Quotient.mk ⟨xb, hxb⟩)).trans
          (sub_eq_zero.mpr hab))
    obtain ⟨z, hz⟩ := (Submodule.Quotient.mk_eq_zero _).mp h1
    have hxab : (K.d i (i + 1)).hom (xa - xb) = 0 :=
      (map_sub (K.d i (i + 1)).hom xa xb).trans
        (sub_eq_zero.mpr ((show (K.d i (i + 1)).hom xa = 0 from hxa).trans
          (show (K.d i (i + 1)).hom xb = 0 from hxb).symm))
    obtain ⟨w, hw⟩ := hinj i (xa - xb) hxab ⟨z, congrArg Subtype.val hz⟩
    apply (Submodule.Quotient.eq _).mpr
    exact ⟨w, Subtype.ext hw⟩
  · intro ybar
    obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ ybar
    obtain ⟨x, hx, z, hz⟩ := hsurj i y hy
    refine ⟨Submodule.Quotient.mk ⟨x, hx⟩, ?_⟩
    apply (Submodule.Quotient.eq _).mpr
    exact ⟨z, Subtype.ext hz⟩

/-- Coproduct of K-projective cochain complexes is K-projective. -/
lemma isKProjective_sigma {R : Type} [CommRing R]
    (F : ℕ → CochainComplex (ModuleCat R) ℤ) [∀ m, (F m).IsKProjective] :
    (∐ F).IsKProjective := by
  rw [CochainComplex.isKProjective_iff_leftOrthogonal]
  intro Y fh hY
  obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map_surjective fh
  suffices hhom : Nonempty (Homotopy f 0) by
    rcases hhom with ⟨H⟩
    exact (HomotopyCategory.eq_of_homotopy f 0 H).trans (Functor.map_zero _ _ _)
  have h0 : ∀ m, Nonempty (Homotopy (Sigma.ι F m ≫ f) 0) := fun m => by
    have hmap0 : (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map
        (Sigma.ι F m ≫ f) =
        (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map 0 := by
      rw [Functor.map_zero]
      exact ((CochainComplex.isKProjective_iff_leftOrthogonal (F m)).mp inferInstance) _ hY
    exact ⟨HomotopyCategory.homotopyOfEq _ 0 hmap0⟩
  let hFn : ∀ m, Homotopy (Sigma.ι F m ≫ f) 0 := fun m => (h0 m).some
  let ev := fun i : ℤ => HomologicalComplex.eval (ModuleCat R) (ComplexShape.up ℤ) i
  let hc := fun i : ℤ => isColimitOfPreserves (ev i) (coproductIsCoproduct F)
  let sCoc : ∀ i j : ℤ, Cocone (Discrete.functor F ⋙ ev i) := fun i j =>
    Cocone.mk (Y.as.X j)
      { app := fun ⟨m⟩ => (hFn m).hom i j
        naturality := fun ⟨a⟩ ⟨b⟩ g => by
          cases Discrete.eq_of_hom g
          rw [Subsingleton.elim g (𝟙 _)]
          exact (Category.id_comp _).trans (Category.comp_id _).symm }
  let sHom : ∀ i j : ℤ, (∐ F).X i ⟶ Y.as.X j := fun i j => (hc i).desc (sCoc i j)
  have hs_fac : ∀ (m : ℕ) (i j : ℤ), (Sigma.ι F m).f i ≫ sHom i j = (hFn m).hom i j :=
    fun m i j => (hc i).fac (sCoc i j) ⟨m⟩
  refine ⟨{
    hom := sHom
    zero := fun i j hij => (hc i).hom_ext fun ⟨m⟩ => by
      change (Sigma.ι F m).f i ≫ sHom i j = (Sigma.ι F m).f i ≫ 0
      rw [comp_zero, hs_fac, (hFn m).zero i j hij]
    comm := fun i => (hc i).hom_ext fun ⟨m⟩ => by
      have hm := (hFn m).comm i
      rw [HomologicalComplex.comp_f, HomologicalComplex.zero_f, add_zero,
        dNext_eq _ (show (ComplexShape.up ℤ).Rel i (i + 1) by simp),
        prevD_eq _ (show (ComplexShape.up ℤ).Rel (i - 1) i by simp)] at hm
      change (Sigma.ι F m).f i ≫ f.f i =
        (Sigma.ι F m).f i ≫ (dNext i sHom + prevD i sHom + (0 : ∐ F ⟶ Y.as).f i)
      rw [HomologicalComplex.zero_f, add_zero, hm,
        dNext_eq _ (show (ComplexShape.up ℤ).Rel i (i + 1) by simp),
        prevD_eq _ (show (ComplexShape.up ℤ).Rel (i - 1) i by simp),
        Preadditive.comp_add, ← Category.assoc, (Sigma.ι F m).comm i (i + 1),
        Category.assoc, hs_fac, ← Category.assoc ((Sigma.ι F m).f i), hs_fac]
  }⟩

/-- If `K` is K-projective and `DerivedCategory.Q.map f = 0`, then `f` is null-homotopic. -/
lemma nonempty_homotopy_zero_of_Q_map_eq_zero {R : Type} [CommRing R]
    [HasDerivedCategory.{1} (ModuleCat R)]
    {K L : CochainComplex (ModuleCat R) ℤ} [K.IsKProjective] (f : K ⟶ L)
    (hf : DerivedCategory.Q.map f = 0) : Nonempty (Homotopy f 0) := by
  have hbij := CochainComplex.IsKProjective.Qh_map_bijective K
    ((HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).obj L)
  have hq : (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map f =
      (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map 0 := by
    apply hbij.1
    rw [Functor.map_zero, Functor.map_zero]
    exact hf
  exact ⟨HomotopyCategory.homotopyOfEq f 0 hq⟩

/-- Direct sum cofan isomorphism `(∐ G).X i ≅ ⨁ m, (G m).X i`. -/
noncomputable def sigmaXIso {R : Type} [CommRing R]
    (F : ℕ → CochainComplex (ModuleCat R) ℤ) (i : ℤ) :
    (∐ F).X i ≅ ModuleCat.of R (Π₀ m : ℕ, (F m).X i) := by
  let ev := HomologicalComplex.eval (ModuleCat R) (ComplexShape.up ℤ) i
  let hc := isColimitOfPreserves ev (coproductIsCoproduct F)
  classical
  let cf : Cocone (Discrete.functor F ⋙ ev) :=
    Cocone.mk (ModuleCat.of R (Π₀ m : ℕ, (F m).X i))
      { app := fun ⟨m⟩ => ModuleCat.ofHom
          (DFinsupp.lsingle (ι := ℕ) (R := R) (M := fun k => (F k).X i) m)
        naturality := fun ⟨a⟩ ⟨b⟩ g => by
          cases Discrete.eq_of_hom g
          rw [Subsingleton.elim g (𝟙 _)]
          exact (Category.id_comp _).trans (Category.comp_id _).symm }
  let hm : (∐ F).X i ⟶ ModuleCat.of R (Π₀ m : ℕ, (F m).X i) := hc.desc cf
  let iv : ModuleCat.of R (Π₀ m : ℕ, (F m).X i) ⟶ (∐ F).X i :=
    ModuleCat.ofHom (DFinsupp.lsum R (M := fun k => (F k).X i) (N := (∐ F).X i)
      fun m => ((Sigma.ι F m).f i).hom)
  have hfac : ∀ m, (Sigma.ι F m).f i ≫ hm =
      ModuleCat.ofHom (DFinsupp.lsingle (ι := ℕ) (R := R) (M := fun k => (F k).X i) m) :=
    fun m => hc.fac cf ⟨m⟩
  refine {
    hom := hm
    inv := iv
    hom_inv_id := hc.hom_ext fun ⟨m⟩ => by
      change ((Sigma.ι F m).f i ≫ hm) ≫ iv = (Sigma.ι F m).f i
      rw [hfac m]; ext x; exact DFinsupp.sumAddHom_single (fun l => ((Sigma.ι F l).f i).hom.toAddMonoidHom) m x
    inv_hom_id := by
      apply ModuleCat.hom_ext; refine LinearMap.ext fun v => ?_
      refine @DFinsupp.induction ℕ (fun l => (F l).X i) _ _
        (fun w => (iv ≫ hm).hom w = w) v (map_zero _) fun m x w _ _ hw => ?_
      rw [map_add, hw]; congr 1
      have h1 : iv.hom (DFinsupp.single m x) = ((Sigma.ι F m).f i) x :=
        DFinsupp.sumAddHom_single (fun l => ((Sigma.ι F l).f i).hom.toAddMonoidHom) m x
      change hm.hom (iv.hom (DFinsupp.single m x)) = DFinsupp.single m x
      rw [h1]
      exact DFunLike.congr_fun (congrArg ConcreteCategory.hom (hfac m)) x
  }

lemma sigmaXIso_d {R : Type} [CommRing R]
    (F : ℕ → CochainComplex (ModuleCat R) ℤ) (i j : ℤ) (v : (∐ F).X i) (m : ℕ) :
    ((sigmaXIso F j).hom ((∐ F).d i j v)) m = (F m).d i j (((sigmaXIso F i).hom v) m) := by
  obtain ⟨u, rfl⟩ : ∃ u, (sigmaXIso F i).inv u = v := ⟨(sigmaXIso F i).hom v, by simp⟩
  rw [Iso.inv_hom_id_apply]
  classical
  refine @DFinsupp.induction ℕ (fun l => (F l).X i) _ _ (fun w => ((sigmaXIso F j).hom ((∐ F).d i j ((sigmaXIso F i).inv w))) m = (F m).d i j (w m)) u (by simp only [map_zero]; exact (DFinsupp.zero_apply (i := m)).trans (map_zero ((F m).d i j).hom).symm) fun k x w _ _ hw => ?_
  simp only [map_add, DFinsupp.add_apply, hw]; congr 1
  have h1 : (sigmaXIso F i).inv (DFinsupp.single k x) = ((Sigma.ι F k).f i) x :=
    DFinsupp.sumAddHom_single (fun l => ((Sigma.ι F l).f i).hom.toAddMonoidHom) k x
  have h2 : ∀ (n : ℤ) (y : (F k).X n),
      (sigmaXIso F n).hom (((Sigma.ι F k).f n) y) = DFinsupp.single k y := fun n y => by
    let ev := HomologicalComplex.eval (ModuleCat R) (ComplexShape.up ℤ) n
    let hc := isColimitOfPreserves ev (coproductIsCoproduct F)
    have hf : (Sigma.ι F k).f n ≫ (sigmaXIso F n).hom =
        ModuleCat.ofHom (DFinsupp.lsingle (ι := ℕ) (R := R) (M := fun j => (F j).X n) k) :=
      hc.fac _ ⟨k⟩
    exact DFunLike.congr_fun (congrArg ConcreteCategory.hom hf) y
  have hcm := DFunLike.congr_fun (congrArg ConcreteCategory.hom ((Sigma.ι F k).comm i j)) x
  have h1' : ((∐ F).d i j) (((sigmaXIso F i).inv) (DFinsupp.single k x)) = ((Sigma.ι F k).f j) (((F k).d i j) x) := by rw [h1]; exact hcm
  rw [h1', h2]
  by_cases hkm : k = m
  · subst hkm; simp
  · rw [DFinsupp.single_eq_of_ne (Ne.symm hkm), DFinsupp.single_eq_of_ne (Ne.symm hkm), map_zero]

lemma sigmaXIso_map {R : Type} [CommRing R]
    {F G : ℕ → CochainComplex (ModuleCat R) ℤ} (α : ∀ m, F m ⟶ G m)
    (i : ℤ) (v : (∐ F).X i) (m : ℕ) :
    ((sigmaXIso G i).hom (((Limits.Sigma.map α).f i) v)) m =
      (α m).f i (((sigmaXIso F i).hom v) m) := by
  obtain ⟨u, rfl⟩ : ∃ u, (sigmaXIso F i).inv u = v := ⟨(sigmaXIso F i).hom v, by simp⟩
  rw [Iso.inv_hom_id_apply]
  classical
  refine @DFinsupp.induction ℕ (fun l => (F l).X i) _ _ (fun w => ((sigmaXIso G i).hom (((Limits.Sigma.map α).f i) ((sigmaXIso F i).inv w))) m = (α m).f i (w m)) u (by simp only [map_zero]; exact (DFinsupp.zero_apply (i := m)).trans (map_zero ((α m).f i).hom).symm) fun k x w _ _ hw => ?_
  simp only [map_add, DFinsupp.add_apply, hw]; congr 1
  have h1 : (sigmaXIso F i).inv (DFinsupp.single k x) = ((Sigma.ι F k).f i) x :=
    DFinsupp.sumAddHom_single (fun l => ((Sigma.ι F l).f i).hom.toAddMonoidHom) k x
  have h2 : (sigmaXIso G i).hom (((Sigma.ι G k).f i) (((α k).f i) x)) =
      DFinsupp.single k (((α k).f i) x) := by
    let ev := HomologicalComplex.eval (ModuleCat R) (ComplexShape.up ℤ) i
    let hc := isColimitOfPreserves ev (coproductIsCoproduct G)
    have hf : (Sigma.ι G k).f i ≫ (sigmaXIso G i).hom =
        ModuleCat.ofHom (DFinsupp.lsingle (ι := ℕ) (R := R) (M := fun j => (G j).X i) k) :=
      hc.fac _ ⟨k⟩
    exact DFunLike.congr_fun (congrArg ConcreteCategory.hom hf) _
  have hcm : (Sigma.ι F k).f i ≫ (Limits.Sigma.map α).f i = (α k).f i ≫ (Sigma.ι G k).f i :=
    HomologicalComplex.congr_hom (Limits.Sigma.ι_desc (fun l => α l ≫ Sigma.ι G l) k) i
  have hcm' := DFunLike.congr_fun (congrArg ConcreteCategory.hom hcm) x
  have h1' : (((Limits.Sigma.map α).f i) ((sigmaXIso F i).inv (DFinsupp.single k x))) = ((Sigma.ι G k).f i) (((α k).f i) x) := by rw [h1]; exact hcm'
  rw [h1', h2]
  by_cases hkm : k = m
  · subst hkm; simp
  · rw [DFinsupp.single_eq_of_ne (Ne.symm hkm), DFinsupp.single_eq_of_ne (Ne.symm hkm), map_zero]

/-- Coproduct of cycle-level quasi-isomorphisms is a quasi-isomorphism! -/
lemma quasiIso_sigma_map_of_cycles {R : Type} [CommRing R]
    {F G : ℕ → CochainComplex (ModuleCat R) ℤ} (α : ∀ m, F m ⟶ G m)
    (hsurj : ∀ m (i : ℤ) (y : (G m).X i), (G m).d i (i + 1) y = 0 →
      ∃ x : (F m).X i, (F m).d i (i + 1) x = 0 ∧
        ∃ z : (G m).X (i - 1), (G m).d (i - 1) i z = (α m).f i x - y)
    (hinj : ∀ m (i : ℤ) (x : (F m).X i), (F m).d i (i + 1) x = 0 →
      (∃ z : (G m).X (i - 1), (G m).d (i - 1) i z = (α m).f i x) →
      ∃ w : (F m).X (i - 1), (F m).d (i - 1) i w = x) :
    QuasiIso (Limits.Sigma.map α) := by
  refine moduleCat_quasiIso_of_cycles (Limits.Sigma.map α) ?_ ?_
  · intro i y hy
    classical
    let yv := (sigmaXIso G i).hom y
    have hch : ∀ m, ∃ (x : (F m).X i) (z : (G m).X (i - 1)),
        (F m).d i (i + 1) x = 0 ∧ (G m).d (i - 1) i z = (α m).f i x - yv m := fun m => by
      have hym : (G m).d i (i + 1) (yv m) = 0 := by
        rw [← sigmaXIso_d G i (i + 1) y m, hy, map_zero, DFinsupp.zero_apply]
      obtain ⟨x, hx, z, hz⟩ := hsurj m i (yv m) hym
      exact ⟨x, z, hx, hz⟩
    choose xFn zFn hxFn hzFn using hch
    let S := yv.support
    let xv : Π₀ m : ℕ, (F m).X i := ∑ m ∈ S, DFinsupp.single m (xFn m)
    let zv : Π₀ m : ℕ, (G m).X (i - 1) := ∑ m ∈ S, DFinsupp.single m (zFn m)
    refine ⟨(sigmaXIso F i).inv xv, ?_, (sigmaXIso G (i - 1)).inv zv, ?_⟩
    · apply (ModuleCat.mono_iff_injective (sigmaXIso F (i + 1)).hom).mp inferInstance
      ext m; rw [map_zero, DFinsupp.zero_apply, sigmaXIso_d, Iso.inv_hom_id_apply]
      rw [DFinsupp.finsetSum_apply, map_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hkm : k = m
      · subst hkm; rw [DFinsupp.single_eq_same, hxFn]
      · rw [DFinsupp.single_eq_of_ne (Ne.symm hkm), map_zero]
    · apply (ModuleCat.mono_iff_injective (sigmaXIso G i).hom).mp inferInstance
      ext m
      rw [sigmaXIso_d, map_sub, DFinsupp.sub_apply, sigmaXIso_map, Iso.inv_hom_id_apply,
        Iso.inv_hom_id_apply]
      change (G m).d (i - 1) i (zv m) = (α m).f i (xv m) - yv m
      by_cases hm : m ∈ S
      · have hxm : xv m = xFn m := by rw [DFinsupp.finsetSum_apply]; exact (Finset.sum_eq_single m (fun k _ hk => DFinsupp.single_eq_of_ne (Ne.symm hk)) (fun h => absurd hm h)).trans DFinsupp.single_eq_same
        have hzm : zv m = zFn m := by rw [DFinsupp.finsetSum_apply]; exact (Finset.sum_eq_single m (fun k _ hk => DFinsupp.single_eq_of_ne (Ne.symm hk)) (fun h => absurd hm h)).trans DFinsupp.single_eq_same
        rw [hxm, hzm, hzFn m]
      · have hym : yv m = 0 := Classical.not_not.mp fun h => hm (DFinsupp.mem_support_iff.mpr h)
        have hxm : xv m = 0 := by rw [DFinsupp.finsetSum_apply]; exact Finset.sum_eq_zero fun k hk => DFinsupp.single_eq_of_ne (fun h => hm (h.symm ▸ hk))
        have hzm : zv m = 0 := by rw [DFinsupp.finsetSum_apply]; exact Finset.sum_eq_zero fun k hk => DFinsupp.single_eq_of_ne (fun h => hm (h.symm ▸ hk))
        simp [hym, hxm, hzm]
  · intro i x hx ⟨z, hz⟩
    classical
    let xv := (sigmaXIso F i).hom x
    let zv := (sigmaXIso G (i - 1)).hom z
    have hch : ∀ m, ∃ w : (F m).X (i - 1), (F m).d (i - 1) i w = xv m := fun m => by
      have hxm : (F m).d i (i + 1) (xv m) = 0 := by
        rw [← sigmaXIso_d F i (i + 1) x m, hx, map_zero, DFinsupp.zero_apply]
      have hzm : (G m).d (i - 1) i (zv m) = (α m).f i (xv m) := by
        rw [← sigmaXIso_d G (i - 1) i z m, hz, sigmaXIso_map]
      exact hinj m i (xv m) hxm ⟨zv m, hzm⟩
    choose wFn hwFn using hch
    let S := xv.support
    let wv : Π₀ m : ℕ, (F m).X (i - 1) := ∑ m ∈ S, DFinsupp.single m (wFn m)
    refine ⟨(sigmaXIso F (i - 1)).inv wv, ?_⟩
    apply (ModuleCat.mono_iff_injective (sigmaXIso F i).hom).mp inferInstance
    ext m; rw [sigmaXIso_d, Iso.inv_hom_id_apply]
    change (F m).d (i - 1) i (wv m) = xv m
    by_cases hm : m ∈ S
    · have hwm : wv m = wFn m := by rw [DFinsupp.finsetSum_apply]; exact (Finset.sum_eq_single m (fun k _ hk => DFinsupp.single_eq_of_ne (Ne.symm hk)) (fun h => absurd hm h)).trans DFinsupp.single_eq_same
      rw [hwm, hwFn m]
    · have hxm : xv m = 0 := Classical.not_not.mp fun h => hm (DFinsupp.mem_support_iff.mpr h)
      have hwm : wv m = 0 := by rw [DFinsupp.finsetSum_apply]; exact Finset.sum_eq_zero fun k hk => DFinsupp.single_eq_of_ne (fun h => hm (h.symm ▸ hk))
      simp [hxm, hwm]

/-! ### 2. Two-term free K-projective resolution of `Localization.Away f` -/

noncomputable def shiftDiff (R : Type) [CommRing R] (f : R) : (ℕ →₀ R) →ₗ[R] (ℕ →₀ R) :=
  Finsupp.linearCombination R fun m : ℕ =>
    Finsupp.single m (1 : R) - Finsupp.single (m + 1) f

lemma shiftDiff_single (R : Type) [CommRing R] (f : R) (m : ℕ) :
    shiftDiff R f (Finsupp.single m (1 : R)) =
      Finsupp.single m (1 : R) - Finsupp.single (m + 1) f := by
  simp [shiftDiff]

lemma shiftDiff_injective (R : Type) [CommRing R] (f : R) :
    Function.Injective (shiftDiff R f) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  have hrec : ∀ m : ℕ, u m = 0 := by
    intro m
    induction m with
    | zero =>
      have h0 := DFunLike.congr_fun hu 0
      have : ∀ w : ℕ →₀ R, (shiftDiff R f w) 0 = w 0 := fun w => by
        induction w using Finsupp.induction_linear with
        | zero => simp
        | add a b ha hb => rw [LinearMap.map_add, Finsupp.add_apply, Finsupp.add_apply, ha, hb]
        | single k r =>
          rw [show Finsupp.single k r = r • Finsupp.single k (1 : R) by simp,
            map_smul, shiftDiff_single]
          rcases k with _ | k <;> simp
      have := this u
      simpa [this] using h0
    | succ m ih =>
      have hm := DFunLike.congr_fun hu (m + 1)
      have : ∀ w : ℕ →₀ R, (shiftDiff R f w) (m + 1) = w (m + 1) - w m * f := fun w => by
        induction w using Finsupp.induction_linear with
        | zero => simp
        | add a b ha hb =>
          rw [LinearMap.map_add, Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply, ha, hb]; ring
        | single k r =>
          rw [show Finsupp.single k r = r • Finsupp.single k (1 : R) by simp,
            map_smul, shiftDiff_single]
          by_cases h1 : k = m + 1
          · subst h1; simp
          · by_cases h2 : k = m
            · subst h2; simp
            · simp [h1, h2]
      have := this u
      rw [this, ih, zero_mul, sub_zero] at hm
      exact hm
  ext m; exact hrec m

lemma single_sub_pow_mem_range_shiftDiff (R : Type) [CommRing R] (f : R) :
    ∀ (m d : ℕ), Finsupp.single m (1 : R) - Finsupp.single (m + d) (f ^ d) ∈
      LinearMap.range (shiftDiff R f)
  | m, 0 => by simp
  | m, d + 1 => by
    have h1 := single_sub_pow_mem_range_shiftDiff R f m d
    have h2 : (f ^ d) • (Finsupp.single (m + d) (1 : R) - Finsupp.single (m + d + 1) f) ∈
        LinearMap.range (shiftDiff R f) :=
      ⟨(f ^ d) • Finsupp.single (m + d) (1 : R), by rw [map_smul, shiftDiff_single]⟩
    have hsum := Submodule.add_mem _ h1 h2
    convert hsum using 1
    simp [smul_sub, pow_succ, add_assoc]

noncomputable def locAugMap (R : Type) [CommRing R] (f : R) :
    (ℕ →₀ R) →ₗ[R] Localization.Away f :=
  Finsupp.linearCombination R fun m : ℕ =>
    IsLocalization.mk' (Localization.Away f) (1 : R) (⟨f ^ m, ⟨m, rfl⟩⟩ : Submonoid.powers f)

lemma locAugMap_single (R : Type) [CommRing R] (f : R) (m : ℕ) :
    locAugMap R f (Finsupp.single m (1 : R)) =
      IsLocalization.mk' (Localization.Away f) (1 : R) (⟨f ^ m, ⟨m, rfl⟩⟩ : Submonoid.powers f) := by
  simp [locAugMap]

lemma locAugMap_comp_shiftDiff (R : Type) [CommRing R] (f : R) :
    (locAugMap R f).comp (shiftDiff R f) = 0 := by
  refine Finsupp.lhom_ext' fun m => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.lsingle_apply,
    shiftDiff_single, map_sub, locAugMap_single]
  have h1 : (f : R) • IsLocalization.mk' (Localization.Away f) (1 : R) (⟨f ^ (m + 1), ⟨m + 1, rfl⟩⟩ : Submonoid.powers f) =
      IsLocalization.mk' (Localization.Away f) (1 : R) (⟨f ^ m, ⟨m, rfl⟩⟩ : Submonoid.powers f) := by
    rw [Algebra.smul_def, IsLocalization.mul_mk'_eq_mk'_of_mul, mul_one, IsLocalization.mk'_eq_iff_eq]
    simp [pow_succ, mul_comm]
  rw [show Finsupp.single (m + 1) f = f • Finsupp.single (m + 1) (1 : R) by simp,
    map_smul, locAugMap_single, h1, sub_self]

lemma locAugMap_surjective (R : Type) [CommRing R] (f : R) :
    Function.Surjective (locAugMap R f) := by
  intro y
  obtain ⟨⟨r, ⟨_, m, rfl⟩⟩, hy⟩ := IsLocalization.surj (Submonoid.powers f) y
  refine ⟨r • Finsupp.single m (1 : R), ?_⟩
  rw [map_smul, locAugMap_single, Algebra.smul_def, IsLocalization.mul_mk'_eq_mk'_of_mul,
    mul_one, IsLocalization.mk'_eq_iff_eq_mul, hy]

lemma ker_locAugMap_le_range (R : Type) [CommRing R] (f : R) (v : ℕ →₀ R)
    (hv : locAugMap R f v = 0) : ∃ u, shiftDiff R f u = v := by
  have hred : ∀ w : ℕ →₀ R, ∃ (N : ℕ) (c : R),
      w - c • Finsupp.single N (1 : R) ∈ LinearMap.range (shiftDiff R f) := by
    intro w
    let N := w.support.sup id
    refine ⟨N, w.sum (fun m r => r * f ^ (N - m)), ?_⟩
    have hmem : ∀ m ∈ w.support,
        w m • Finsupp.single m (1 : R) - (w m * f ^ (N - m)) • Finsupp.single N (1 : R) ∈
          LinearMap.range (shiftDiff R f) := by
      intro m hm
      have hle : m ≤ N := Finset.le_sup (f := id) hm
      have h0 := Submodule.smul_mem _ (w m) (single_sub_pow_mem_range_shiftDiff R f m (N - m))
      simpa [smul_sub, Nat.add_sub_of_le hle, mul_comm, mul_smul] using h0
    have hsum := Submodule.sum_mem _ hmem
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul] at hsum
    have hw_eq : ∑ m ∈ w.support, w m • Finsupp.single m (1 : R) = w := by
      ext j; simp [Finsupp.single_apply]
    rwa [hw_eq] at hsum
  obtain ⟨N, c, u₁, hu₁⟩ := hred v
  have hc0 : locAugMap R f (c • Finsupp.single N (1 : R)) = 0 := by
    have : locAugMap R f (v - c • Finsupp.single N (1 : R)) = 0 := by
      rw [← hu₁]; exact LinearMap.congr_fun (locAugMap_comp_shiftDiff R f) u₁
    rw [map_sub, hv, zero_sub, neg_eq_zero] at this; exact this
  rw [map_smul, locAugMap_single, Algebra.smul_def, IsLocalization.mul_mk'_eq_mk'_of_mul,
    mul_one, IsLocalization.mk'_eq_zero_iff] at hc0
  obtain ⟨⟨_, k, rfl⟩, hkc⟩ := hc0
  obtain ⟨u₂, hu₂⟩ := Submodule.smul_mem _ c (single_sub_pow_mem_range_shiftDiff R f N k)
  refine ⟨u₁ + u₂, ?_⟩
  rw [map_add, hu₁, hu₂]
  have hzero : c • Finsupp.single (N + k) (f ^ k) = 0 := by
    ext j; simp [mul_comm c (f ^ k), hkc]
  simp [smul_sub, hzero]

noncomputable def locRes (R : Type) [CommRing R] (f : R) : CochainComplex (ModuleCat R) ℤ where
  X i := if i = -1 then ModuleCat.of R (ℕ →₀ R)
    else if i = 0 then ModuleCat.of R (ℕ →₀ R)
    else ModuleCat.of R PUnit
  d i j :=
    if hi : i = -1 then
      if hj : j = 0 then
        eqToHom (by simp [hi]) ≫ ModuleCat.ofHom (shiftDiff R f) ≫ eqToHom (by simp [hj])
      else 0
    else 0
  shape i j hij := by
    change ¬ i + 1 = j at hij
    by_cases hi : i = -1
    · by_cases hj : j = 0
      · exfalso; omega
      · simp [hi, hj]
    · simp [hi]
  d_comp_d' i j k hij hjk := by
    change i + 1 = j at hij; change j + 1 = k at hjk; subst hij hjk
    by_cases hi : i = -1
    · subst hi; simp
    · simp [hi]

instance locRes_isStrictlyLE (R : Type) [CommRing R] (f : R) :
    (locRes R f).IsStrictlyLE 0 := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro i hi
  have h1 : i ≠ -1 := by omega
  have h2 : i ≠ 0 := by omega
  exact (isZero_punit R).of_iso (eqToIso (show (locRes R f).X i = ModuleCat.of R PUnit by
    dsimp [locRes]; rw [if_neg h1, if_neg h2]))

instance locRes_projective (R : Type) [CommRing R] (f : R) (i : ℤ) :
    Projective ((locRes R f).X i) := by
  dsimp [locRes]
  split_ifs
  · exact projective_finsupp R
  · exact projective_finsupp R
  · exact projective_punit R

instance locRes_isKProjective (R : Type) [CommRing R] (f : R) :
    (locRes R f).IsKProjective :=
  CochainComplex.isKProjective_of_projective (locRes R f) 0

noncomputable def singleZero (R : Type) [CommRing R] (N : ModuleCat R) :
    CochainComplex (ModuleCat R) ℤ :=
  (CochainComplex.singleFunctor (ModuleCat R) 0).obj N

noncomputable def locAug (R : Type) [CommRing R] (f : R) :
    locRes R f ⟶ singleZero R (ModuleCat.of R (Localization.Away f)) where
  f i :=
    if hi : i = 0 then
      eqToHom (by dsimp [locRes]; rw [if_neg (by omega), if_pos hi]) ≫
        ModuleCat.ofHom (locAugMap R f) ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ)
          (ModuleCat.of R (Localization.Away f))).inv ≫
        eqToHom (by subst hi; rfl)
    else 0
  comm' i j hij := by
    change i + 1 = j at hij
    by_cases hj : j = 0
    · have hi : i = -1 := by omega
      subst hi hj
      rw [dif_neg (show (-1 : ℤ) ≠ 0 by omega), dif_pos rfl, zero_comp]
      symm
      ext x
      have h0 : locAugMap R f (shiftDiff R f x) = 0 :=
        LinearMap.congr_fun (locAugMap_comp_shiftDiff R f) x
      change ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ)
        (ModuleCat.of R (Localization.Away f))).inv) (locAugMap R f (shiftDiff R f x)) = 0
      rw [h0, map_zero]
    · simp only [dif_neg hj, comp_zero]
      by_cases hi : i = 0
      · have hne : j ≠ 0 := hj
        exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hne).eq_of_tgt _ _
      · simp [dif_neg hi]

lemma locAug_quasiIso (R : Type) [CommRing R] (f : R) : QuasiIso (locAug R f) := by
  set L := singleZero R (ModuleCat.of R (Localization.Away f))
  set e0 := (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ)
    (ModuleCat.of R (Localization.Away f)))
  refine moduleCat_quasiIso_of_cycles (locAug R f) ?_ ?_
  · intro i y hy
    by_cases hi : i = 0
    · subst hi
      obtain ⟨x, hx⟩ := locAugMap_surjective R f (e0.hom y)
      have eq0 : (locRes R f).X 0 = ModuleCat.of R (ℕ →₀ R) := rfl
      refine ⟨eqToHom eq0.symm x, rfl, 0, ?_⟩
      simp only [map_zero]; symm; rw [sub_eq_zero]
      apply (ModuleCat.mono_iff_injective e0.hom).mp inferInstance
      have h1 : e0.hom (((locAug R f).f 0) (eqToHom eq0.symm x)) = locAugMap R f x := by
        change e0.hom (e0.inv (locAugMap R f x)) = locAugMap R f x
        exact e0.inv_hom_id_apply _
      rw [h1, hx]
    · have hy0 : y = 0 := isZero_elem (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi) y
      exact ⟨0, by simp, 0, by simp [hy0]⟩
  · intro i x hx ⟨z, hz⟩
    by_cases hi0 : i = 0
    · subst hi0
      have hz0 : z = 0 := isZero_elem
        (HomologicalComplex.isZero_single_obj_X _ _ _ _ (show (0 : ℤ) - 1 ≠ 0 by omega)) z
      rw [hz0, map_zero] at hz
      have hmap0 : locAugMap R f x = 0 := by
        have h1 : e0.hom (((locAug R f).f 0) x) = 0 := by rw [← hz]; exact map_zero e0.hom.hom
        have h2 : e0.hom (((locAug R f).f 0) x) = locAugMap R f x := e0.inv_hom_id_apply _
        exact h2.symm.trans h1
      obtain ⟨u, hu⟩ := ker_locAugMap_le_range R f x hmap0
      exact ⟨u, hu⟩
    · by_cases hi1 : i = -1
      · subst hi1
        have hsd : shiftDiff R f x = 0 := hx
        have hx0 : x = 0 := shiftDiff_injective R f (hsd.trans (map_zero _).symm)
        exact ⟨0, by simp [hx0]⟩
      · have eqi : (locRes R f).X i = ModuleCat.of R PUnit := by
          dsimp [locRes]; rw [if_neg hi1, if_neg hi0]
        have hx0 : x = 0 := by
          apply (ModuleCat.mono_iff_injective (eqToHom eqi)).mp inferInstance
          cases eqToHom eqi x; rfl
        exact ⟨0, by simp [hx0]⟩

/-- Any zero-differential complex whose terms are each annihilated by some power of every
`f ∈ K` is derived `K`-complete! -/
lemma isDerivedComplete_of_pow_annihilated (R : Type) [CommRing R]
    [HasDerivedCategory.{1} (ModuleCat R)] (K : Ideal R)
    (M : CochainComplex (ModuleCat R) ℤ)
    (hd : ∀ i j, M.d i j = 0)
    (hann : ∀ f ∈ K, ∀ i : ℤ, ∃ r : ℕ, ∀ x : M.X i, (f ^ r) • x = 0) :
    OMA.S_mo_446795.IsDerivedComplete R K (DerivedCategory.Q.obj M) := by
  intro f hf n φ
  have : QuasiIso (locAug R f) := locAug_quasiIso R f
  have : IsIso (DerivedCategory.Q.map (locAug R f)) := by
    rw [DerivedCategory.isIso_Q_map_iff_quasiIso]; infer_instance
  let eS : (DerivedCategory.singleFunctor (ModuleCat R) 0).obj
      (ModuleCat.of R (Localization.Away f)) ≅
      DerivedCategory.Q.obj (singleZero R (ModuleCat.of R (Localization.Away f))) :=
    (DerivedCategory.singleFunctorIsoCompQ (ModuleCat R) 0).app _
  let eM : (DerivedCategory.Q.obj M)⟦n⟧ ≅ DerivedCategory.Q.obj (M⟦n⟧) :=
    ((DerivedCategory.Q (C := ModuleCat R)).commShiftIso n).symm.app M
  suffices h0 : DerivedCategory.Q.map (locAug R f) ≫ eS.inv ≫ φ ≫ eM.hom = 0 by
    have h1 : eS.inv ≫ φ ≫ eM.hom = 0 := (cancel_epi (DerivedCategory.Q.map (locAug R f))).mp
      (by simpa using h0)
    have h2 : φ ≫ eM.hom = 0 := (cancel_epi eS.inv).mp (by simpa using h1)
    exact (cancel_mono eM.hom).mp (by simpa using h2)
  have hbij := CochainComplex.IsKProjective.Qh_map_bijective (locRes R f)
    ((HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).obj (M⟦n⟧))
  obtain ⟨gh, hgh⟩ := hbij.2 (DerivedCategory.Q.map (locAug R f) ≫ eS.inv ≫ φ ≫ eM.hom)
  obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map_surjective gh
  suffices hhom : Nonempty (Homotopy g 0) by
    rcases hhom with ⟨H⟩
    refine hgh.symm.trans ?_
    rw [HomotopyCategory.eq_of_homotopy g 0 H]; change DerivedCategory.Qh.map ((HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map 0) = 0; rw [Functor.map_zero, Functor.map_zero]
  have hd_sh : ∀ i j, (M⟦n⟧).d i j = 0 := fun i j => by
    change _ • M.d _ _ = 0; rw [hd, smul_zero]
  obtain ⟨r₀, hr₀⟩ := hann f hf (0 + n)
  have hr₀' : ∀ x : (M⟦n⟧).X 0, (f ^ r₀) • x = 0 := hr₀
  have hg0 : g.f 0 = 0 := by
    let g0Lin : (ℕ →₀ R) →ₗ[R] (M⟦n⟧).X 0 := (g.f 0).hom
    have hcomm := g.comm (-1) 0
    rw [hd_sh, comp_zero] at hcomm
    have hstep : ∀ m : ℕ, g0Lin (Finsupp.single m 1) =
        f • g0Lin (Finsupp.single (m + 1) 1) := fun m => by
      have hm : g0Lin (shiftDiff R f (Finsupp.single m 1)) = 0 :=
        DFunLike.congr_fun (congrArg ConcreteCategory.hom hcomm.symm) (Finsupp.single m 1)
      rw [shiftDiff_single, map_sub,
        show Finsupp.single (m + 1) f = f • Finsupp.single (m + 1) (1 : R) by simp,
        map_smul, sub_eq_zero] at hm
      exact hm
    have hpow : ∀ (k m : ℕ), g0Lin (Finsupp.single m (1 : R)) =
        (f ^ k) • g0Lin (Finsupp.single (m + k) (1 : R)) := by
      intro k
      induction k with
      | zero => intro m; rw [pow_zero, one_smul, add_zero]
      | succ k ih =>
        intro m; rw [ih m, hstep (m + k), smul_smul, pow_succ, add_assoc]
    have hg0z : g0Lin = 0 := Finsupp.lhom_ext' fun m => LinearMap.ext_ring <| by
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply,
        hpow r₀ m, hr₀']
    exact ModuleCat.hom_ext hg0z
  obtain ⟨r₁, hr₁⟩ := hann f hf (-1 + n)
  have hr₁' : ∀ x : (M⟦n⟧).X (-1), (f ^ r₁) • x = 0 := hr₁
  let gm1Lin : (ℕ →₀ R) →ₗ[R] (M⟦n⟧).X (-1) :=
    (eqToHom (show ModuleCat.of R (ℕ →₀ R) = (locRes R f).X (-1) from rfl) ≫ g.f (-1)).hom
  let hval : ℕ → (M⟦n⟧).X (-1) := fun m => gm1Lin (Finsupp.single m (1 : R))
  let sLin : (ℕ →₀ R) →ₗ[R] (M⟦n⟧).X (-1) :=
    Finsupp.linearCombination R fun m : ℕ =>
      ∑ j ∈ Finset.range r₁, (f ^ j) • hval (m + j)
  have hs_tel : ∀ m : ℕ, sLin (shiftDiff R f (Finsupp.single m (1 : R))) = hval m := fun m => by
    rw [shiftDiff_single, map_sub,
      show Finsupp.single (m + 1) f = f • Finsupp.single (m + 1) (1 : R) by simp, map_smul]
    simp only [sLin, Finsupp.linearCombination_single, one_smul, Finset.smul_sum]
    have hsh : ∑ x ∈ Finset.range r₁, f • (f ^ x) • hval (m + 1 + x) =
        ∑ x ∈ Finset.range r₁, (f ^ (x + 1)) • hval (m + (x + 1)) :=
      Finset.sum_congr rfl fun x _ => by rw [smul_smul, pow_succ', show m + 1 + x = m + (x + 1) by omega]
    rw [hsh]
    have htel : ∀ k : ℕ,
        (∑ j ∈ Finset.range k, (f ^ j) • hval (m + j)) -
        (∑ j ∈ Finset.range k, (f ^ (j + 1)) • hval (m + (j + 1))) =
        hval m - (f ^ k) • hval (m + k) := by
      intro k
      induction k with
      | zero => rw [Finset.range_zero, Finset.sum_empty, Finset.sum_empty, sub_self, pow_zero, one_smul, add_zero, sub_self]
      | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ]; calc _ = ((∑ j ∈ Finset.range k, (f ^ j) • hval (m + j)) - (∑ j ∈ Finset.range k, (f ^ (j + 1)) • hval (m + (j + 1)))) + ((f ^ k) • hval (m + k) - (f ^ (k + 1)) • hval (m + (k + 1))) := by abel
          _ = hval m - (f ^ (k + 1)) • hval (m + (k + 1)) := by rw [ih]; abel
    rw [htel r₁, hr₁', sub_zero]
  refine ⟨{
    hom := fun i j =>
      if hi : i = 0 then
        if hj : j = -1 then
          eqToHom (by dsimp [locRes]; rw [if_neg (by omega), if_pos hi]) ≫
            ModuleCat.ofHom sLin ≫ eqToHom (by subst hj; rfl)
        else 0
      else 0
    zero := fun i j hij => by
      change ¬ j + 1 = i at hij
      by_cases hi : i = 0
      · by_cases hj : j = -1
        · exfalso; omega
        · rw [dif_pos hi, dif_neg hj]
      · rw [dif_neg hi]
    comm := fun i => by
      rw [HomologicalComplex.zero_f, add_zero,
        dNext_eq _ (show (ComplexShape.up ℤ).Rel i (i + 1) by simp),
        prevD_eq _ (show (ComplexShape.up ℤ).Rel (i - 1) i by simp),
        hd_sh, comp_zero, add_zero]
      by_cases hi1 : i = -1
      · subst hi1
        have hlin : gm1Lin = sLin.comp (shiftDiff R f) :=
          Finsupp.lhom_ext' fun m => LinearMap.ext_ring (hs_tel m).symm
        ext x
        exact LinearMap.congr_fun hlin x
      · by_cases hi0 : i = 0
        · subst hi0; rw [hg0, dif_neg (show (0 : ℤ) + 1 ≠ 0 by omega), comp_zero]
        · have hz : Limits.IsZero ((locRes R f).X i) :=
            (isZero_punit R).of_iso (eqToIso (show (locRes R f).X i = ModuleCat.of R PUnit by
              dsimp [locRes]; rw [if_neg hi1, if_neg hi0]))
          exact hz.eq_of_src _ _
  }⟩

/-! ### 3. Counterexample over `A = DualNumber ℤ = ℤ[ε]/(ε²)` with `I = (ε)`, `J = (2)` -/

abbrev A : Type := DualNumber ℤ

def epsA : A := DualNumber.eps

@[local simp] lemma epsA_fst : epsA.fst = 0 := rfl
@[local simp] lemma epsA_snd : epsA.snd = 1 := rfl

lemma epsA_mul (x : A) : epsA * x = (0, x.fst) := by
  ext <;> simp [epsA, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul]

lemma epsA_sq : epsA * epsA = 0 := by
  apply TrivSqZeroExt.ext; · rfl
  · change (0 : ℤ) * 1 + 1 * 0 = 0; ring

@[local simp] lemma intCast_fst (c : ℤ) : (c : A).fst = c := TrivSqZeroExt.fst_intCast c
@[local simp] lemma intCast_snd (c : ℤ) : (c : A).snd = 0 := TrivSqZeroExt.snd_intCast c
@[local simp] lemma mk_pair_fst (a b : ℤ) : ((a, b) : A).fst = a := rfl
@[local simp] lemma mk_pair_snd (a b : ℤ) : ((a, b) : A).snd = b := rfl
@[local simp] lemma epsA_mul_fst (x : A) : (epsA * x).fst = 0 := by simp [epsA_mul]
@[local simp] lemma epsA_mul_snd (x : A) : (epsA * x).snd = x.fst := by simp [epsA_mul]

def idealI : Ideal A := Ideal.span {epsA}
def idealJ : Ideal A := Ideal.span {(2 : A)}

lemma mem_idealI_add_idealJ_even {f : A} (hf : f ∈ idealI + idealJ) : 2 ∣ f.fst := by
  rw [Submodule.add_eq_sup, Submodule.mem_sup] at hf
  rcases hf with ⟨x, hx, y, hy, rfl⟩
  rw [idealI, Ideal.mem_span_singleton] at hx
  rw [idealJ, Ideal.mem_span_singleton] at hy
  rcases hx with ⟨a, rfl⟩
  rcases hy with ⟨b, rfl⟩
  refine ⟨b.fst, ?_⟩
  change (epsA * a).fst + ((2 : A) * b).fst = 2 * b.fst
  rw [epsA_mul_fst, zero_add, TrivSqZeroExt.fst_mul]; rfl

def fstRingHom : A →+* ℤ where
  toFun x := x.fst
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- `ZMod (2 ^ k)` as an `A`-module via `fstRingHom : A →+* ℤ` (`ε` acts by `0`). -/
abbrev ZModA (k : ℕ) : Type := ZMod (2 ^ k)

instance instModuleAZModA (k : ℕ) : Module A (ZModA k) :=
  Module.compHom (ZMod (2 ^ k)) fstRingHom

def modZMod (k : ℕ) : ModuleCat A := ModuleCat.of A (ZModA k)

lemma modZMod_smul (k : ℕ) (a : A) (x : ZModA k) :
    a • x = (a.fst : ZMod (2 ^ k)) * x := by
  change (fstRingHom a) • x = _
  exact zsmul_eq_mul x a.fst

lemma modZMod_pow_ann {f : A} (hf : f ∈ idealI + idealJ) (k : ℕ) (x : ZModA k) :
    (f ^ k) • x = 0 := by
  obtain ⟨t, ht⟩ := mem_idealI_add_idealJ_even hf
  rw [modZMod_smul]
  have hfst : (f ^ k).fst = f.fst ^ k := map_pow fstRingHom f k
  rw [hfst, ht, mul_pow]
  push_cast
  have h0 : ((2 : ZMod (2 ^ k)) ^ k) = 0 := by
    norm_cast; exact ZMod.natCast_self (2 ^ k)
  rw [h0, zero_mul, zero_mul]

/-- Augmentation `A →ₗ[A] modZMod k` sending `a + b ε ↦ (a : ZMod (2 ^ k))`. -/
def augZMod (k : ℕ) : A →ₗ[A] ZModA k where
  toFun a := (a.fst : ZMod (2 ^ k))
  map_add' a b := by change ((a.fst + b.fst : ℤ) : ZMod (2 ^ k)) = _; push_cast; rfl
  map_smul' r a := by
    rw [smul_eq_mul, RingHom.id_apply, modZMod_smul]
    change ((r.fst * a.fst : ℤ) : ZMod (2 ^ k)) = _; push_cast; rfl

/-- Top differential `A × A →ₗ[A] A`, `(u, v) ↦ 2^k * u + ε * v`. -/
def topDiff (k : ℕ) : (A × A) →ₗ[A] A where
  toFun p := ((2 : ℤ) ^ k : A) * p.1 + epsA * p.2
  map_add' p q := by dsimp; ring
  map_smul' r p := by dsimp; ring

/-- Periodic differential `D_c : A × A →ₗ[A] A × A`, `(p, q) ↦ (ε * p, c * p + ε * q)`. -/
def perDiff (c : ℤ) : (A × A) →ₗ[A] (A × A) where
  toFun p := (epsA * p.1, (c : A) * p.1 + epsA * p.2)
  map_add' p q := by ext <;> (dsimp; ring)
  map_smul' r p := by ext <;> (dsimp; ring)

lemma topDiff_comp_perDiff (k : ℕ) (p : A × A) :
    topDiff k (perDiff (-((2 : ℤ) ^ k)) p) = 0 := by
  dsimp [topDiff, perDiff]
  push_cast
  calc ((2 : A) ^ k) * (epsA * p.1) + epsA * (-(2 : A) ^ k * p.1 + epsA * p.2)
      = (epsA * epsA) * p.2 := by ring
    _ = 0 := by rw [epsA_sq, zero_mul]

lemma perDiff_comp_neg (c : ℤ) (p : A × A) :
    perDiff c (perDiff (-c) p) = 0 := by
  apply Prod.ext
  · dsimp [perDiff]; rw [← mul_assoc, epsA_sq, zero_mul]
  · dsimp [perDiff]; push_cast
    calc (c : A) * (epsA * p.1) + epsA * (-(c : A) * p.1 + epsA * p.2)
        = (epsA * epsA) * p.2 := by ring
      _ = 0 := by rw [epsA_sq, zero_mul]

@[local simp] lemma ofNat2_pow_fst (k : ℕ) : (((2 : A) ^ k)).fst = (2 : ℤ) ^ k :=
  map_pow fstRingHom 2 k
@[local simp] lemma ofNat2_pow_snd (k : ℕ) : (((2 : A) ^ k)).snd = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, TrivSqZeroExt.snd_mul, ih, show (2 : A).snd = 0 from rfl, smul_zero, smul_zero, add_zero]

lemma perDiff_val (c : ℤ) (p : A × A) :
    (perDiff c p).1.fst = 0 ∧ (perDiff c p).1.snd = p.1.fst ∧
    (perDiff c p).2.fst = c * p.1.fst ∧ (perDiff c p).2.snd = c * p.1.snd + p.2.fst := by
  refine ⟨by simp [perDiff], by simp [perDiff], ?_, ?_⟩
  · change ((c : A) * p.1).fst + (epsA * p.2).fst = c * p.1.fst
    rw [TrivSqZeroExt.fst_mul, intCast_fst, epsA_mul_fst, add_zero]
  · change ((c : A) * p.1).snd + (epsA * p.2).snd = c * p.1.snd + p.2.fst
    rw [TrivSqZeroExt.snd_mul, intCast_fst, intCast_snd, smul_zero, add_zero, smul_eq_mul,
      epsA_mul_snd]

lemma topDiff_val (k : ℕ) (p : A × A) :
    (topDiff k p).fst = (2 : ℤ) ^ k * p.1.fst ∧
    (topDiff k p).snd = (2 : ℤ) ^ k * p.1.snd + p.2.fst := by
  have htd : topDiff k p = (((2 : ℤ) ^ k : ℤ) : A) * p.1 + epsA * p.2 := by
    dsimp [topDiff]; push_cast; rfl
  constructor
  · rw [htd, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul, intCast_fst, epsA_mul_fst, add_zero]
  · rw [htd, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul, intCast_fst, intCast_snd,
      smul_zero, add_zero, smul_eq_mul, epsA_mul_snd]

lemma ker_perDiff {c : ℤ} (p : A × A) (hp : perDiff c p = 0) :
    ∃ q : A × A, perDiff (-c) q = p := by
  have hv := perDiff_val c p
  have h1 : p.1.fst = 0 := hv.2.1.symm.trans (by rw [hp]; rfl)
  have h2 : c * p.1.snd + p.2.fst = 0 := hv.2.2.2.symm.trans (by rw [hp]; rfl)
  let q : A × A := ((p.1.snd, 0), (p.2.snd, 0))
  have hq := perDiff_val (-c) q
  exact ⟨q, Prod.ext (TrivSqZeroExt.ext (hq.1.trans h1.symm) hq.2.1)
    (TrivSqZeroExt.ext (hq.2.2.1.trans (by change -c * p.1.snd = p.2.fst; linarith))
      (hq.2.2.2.trans (by change -c * 0 + p.2.snd = p.2.snd; ring)))⟩

lemma ker_topDiff (k : ℕ) (p : A × A) (hp : topDiff k p = 0) :
    ∃ q : A × A, perDiff (-((2 : ℤ) ^ k)) q = p := by
  have hv := topDiff_val k p
  have h1 : p.1.fst = 0 :=
    (mul_eq_zero.mp (hv.1.symm.trans (by rw [hp]; rfl))).resolve_left (pow_ne_zero k (by norm_num))
  have h2 : (2 : ℤ) ^ k * p.1.snd + p.2.fst = 0 := hv.2.symm.trans (by rw [hp]; rfl)
  let q : A × A := ((p.1.snd, 0), (p.2.snd, 0))
  have hq := perDiff_val (-((2 : ℤ) ^ k)) q
  exact ⟨q, Prod.ext (TrivSqZeroExt.ext (hq.1.trans h1.symm) hq.2.1)
    (TrivSqZeroExt.ext (hq.2.2.1.trans (by change -((2 : ℤ) ^ k) * p.1.snd = p.2.fst; linarith))
      (hq.2.2.2.trans (by change -((2 : ℤ) ^ k) * 0 + p.2.snd = p.2.snd; ring)))⟩

lemma ker_augZMod (k : ℕ) (a : A) (ha : augZMod k a = 0) :
    ∃ p : A × A, topDiff k p = a := by
  have hdvd : ((2 : ℤ) ^ k) ∣ a.fst := by
    change (a.fst : ZMod (2 ^ k)) = 0 at ha
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at ha; simpa using ha
  rcases hdvd with ⟨u, hu⟩
  let p : A × A := ((u, 0), (a.snd, 0))
  have hv := topDiff_val k p
  exact ⟨p, TrivSqZeroExt.ext (hv.1.trans hu.symm)
    (hv.2.trans (by change (2 : ℤ) ^ k * 0 + a.snd = a.snd; ring))⟩

def signCoeff (k : ℕ) (i : ℤ) : ℤ :=
  (-1 : ℤ) ^ ((k : ℤ) - 1 - i).toNat * (2 : ℤ) ^ k

lemma signCoeff_top (k : ℕ) : signCoeff k ((k : ℤ) - 2) = -((2 : ℤ) ^ k) := by
  rw [signCoeff, show ((k : ℤ) - 1 - ((k : ℤ) - 2)).toNat = 1 by omega]; ring

lemma signCoeff_step (k : ℕ) {i : ℤ} (hi : i + 1 < (k : ℤ) - 1) :
    signCoeff k i = -signCoeff k (i + 1) := by
  have h1 : ((k : ℤ) - 1 - i).toNat = ((k : ℤ) - 1 - (i + 1)).toNat + 1 := by omega
  simp [signCoeff, h1, pow_succ]

/-- Bounded-above free K-projective resolution `resQ k` of `(modZMod k)[-k]`. -/
def resQX (k : ℕ) (i : ℤ) : ModuleCat A :=
  if i < (k : ℤ) then ModuleCat.of A (A × A)
  else if i = (k : ℤ) then ModuleCat.of A A
  else ModuleCat.of A PUnit

noncomputable def resQ (k : ℕ) : CochainComplex (ModuleCat A) ℤ where
  X := resQX k
  d i j :=
    if h : i + 1 = j then
      if hj : j < (k : ℤ) then
        eqToHom (show resQX k i = ModuleCat.of A (A × A) from if_pos (by omega)) ≫
          ModuleCat.ofHom (perDiff (signCoeff k i)) ≫
          eqToHom (show ModuleCat.of A (A × A) = resQX k j from (if_pos hj).symm)
      else if hjk : j = (k : ℤ) then
        eqToHom (show resQX k i = ModuleCat.of A (A × A) from if_pos (by omega)) ≫
          ModuleCat.ofHom (topDiff k) ≫
          eqToHom (show ModuleCat.of A A = resQX k j by
            dsimp [resQX]; rw [if_neg hj, if_pos hjk])
      else 0
    else 0
  shape i j hij := dif_neg hij
  d_comp_d' i j l hij hjl := by
    change i + 1 = j at hij
    change j + 1 = l at hjl
    subst hij hjl
    by_cases hl1 : i + 1 + 1 < (k : ℤ)
    · have hj1 : i + 1 < (k : ℤ) := by omega
      simp only [↓reduceDIte, hj1, hl1, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp]
      have h0 : ModuleCat.ofHom (perDiff (signCoeff k i)) ≫
          ModuleCat.ofHom (perDiff (signCoeff k (i + 1))) = 0 :=
        ModuleCat.hom_ext (LinearMap.ext fun p => by
          change perDiff (signCoeff k (i + 1)) (perDiff (signCoeff k i) p) = 0
          have hst : signCoeff k i = -signCoeff k (i + 1) := signCoeff_step k (by omega)
          rw [hst]; exact perDiff_comp_neg _ p)
      rw [← Category.assoc (ModuleCat.ofHom _), h0, zero_comp, comp_zero]
    · by_cases hl2 : i + 1 + 1 = (k : ℤ)
      · have hj1 : i + 1 < (k : ℤ) := by omega
        rw [dif_pos rfl, dif_pos hj1, dif_pos rfl, dif_neg hl1, dif_pos hl2]
        have h0 : ModuleCat.ofHom (perDiff (signCoeff k i)) ≫ ModuleCat.ofHom (topDiff k) = 0 := by
          have hsc : signCoeff k i = -((2 : ℤ) ^ k) := by
            rw [show i = (k : ℤ) - 2 by omega, signCoeff_top]
          rw [hsc]
          exact ModuleCat.hom_ext (LinearMap.ext fun p => topDiff_comp_perDiff k p)
        simp only [Category.assoc, eqToHom_trans_assoc]
        rw [eqToHom_refl, Category.id_comp, ← Category.assoc (ModuleCat.ofHom _),
          h0, zero_comp, comp_zero]
      · simp [hl1, hl2]

instance resQ_isStrictlyLE (k : ℕ) : (resQ k).IsStrictlyLE (k : ℤ) := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro i hi
  exact (isZero_punit A).of_iso (eqToIso (show (resQ k).X i = ModuleCat.of A PUnit by
    dsimp [resQ, resQX]; rw [if_neg (by omega), if_neg (by omega)]))

instance resQ_projective (k : ℕ) (i : ℤ) : Projective ((resQ k).X i) := by
  dsimp [resQ, resQX]; split_ifs
  · exact projective_prod A
  · exact projective_self A
  · exact projective_punit A

instance resQ_isKProjective (k : ℕ) : (resQ k).IsKProjective :=
  CochainComplex.isKProjective_of_projective (resQ k) (k : ℤ)

noncomputable def singleK (k : ℕ) : CochainComplex (ModuleCat A) ℤ :=
  (CochainComplex.singleFunctor (ModuleCat A) (k : ℤ)).obj (modZMod k)

noncomputable def resAug (k : ℕ) : resQ k ⟶ singleK k where
  f i :=
    if hi : i = (k : ℤ) then
      eqToHom (by dsimp [resQ, resQX]; rw [if_neg (by omega), if_pos hi]) ≫
        ModuleCat.ofHom (augZMod k) ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (k : ℤ) (modZMod k)).inv ≫
        eqToHom (by subst hi; rfl)
    else 0
  comm' i j hij := by
    change i + 1 = j at hij; subst hij
    by_cases hjk : i + 1 = (k : ℤ)
    · rw [dif_neg (show i ≠ (k : ℤ) by omega), dif_pos hjk, zero_comp]
      symm
      have hdr : (resQ k).d i (i + 1) =
          eqToHom (show (resQ k).X i = ModuleCat.of A (A × A) from if_pos (by omega)) ≫
            ModuleCat.ofHom (topDiff k) ≫
            eqToHom (show ModuleCat.of A A = (resQ k).X (i + 1) by
              dsimp only [resQ, resQX]; rw [if_neg (by omega), if_pos hjk]) := by
        dsimp only [resQ]; rw [dif_pos rfl, dif_neg (by omega), dif_pos hjk]
      rw [hdr]
      have h0 : ModuleCat.ofHom (topDiff k) ≫ ModuleCat.ofHom (augZMod k) = 0 :=
        ModuleCat.hom_ext (LinearMap.ext fun p => by
          change (((topDiff k p).fst : ℤ) : ZMod (2 ^ k)) = 0
          rw [(topDiff_val k p).1]; push_cast
          have hz : ((2 : ZMod (2 ^ k)) ^ k) = 0 := by norm_cast; exact ZMod.natCast_self (2 ^ k)
          rw [hz, zero_mul])
      simp only [Category.assoc, eqToHom_trans_assoc]
      rw [eqToHom_refl, Category.id_comp, ← Category.assoc (ModuleCat.ofHom (topDiff k)),
        h0, zero_comp, comp_zero]
    · simp only [dif_neg hjk, comp_zero]
      exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hjk).eq_of_tgt _ _

lemma resQ_d_lt (k : ℕ) {i j : ℤ} (hij : i + 1 = j) (h1 : j < (k : ℤ)) :
    (resQ k).d i j =
      eqToHom (show (resQ k).X i = ModuleCat.of A (A × A) from if_pos (by omega)) ≫
        ModuleCat.ofHom (perDiff (signCoeff k i)) ≫
        eqToHom (show ModuleCat.of A (A × A) = (resQ k).X j from (if_pos h1).symm) := by
  dsimp only [resQ]; rw [dif_pos hij, dif_pos h1]

lemma resQ_d_top (k : ℕ) {i j : ℤ} (hij : i + 1 = j) (h1k : j = (k : ℤ))
    (eq1 : (resQ k).X j = ModuleCat.of A A) :
    (resQ k).d i j =
      eqToHom (show (resQ k).X i = ModuleCat.of A (A × A) from if_pos (by omega)) ≫
        ModuleCat.ofHom (topDiff k) ≫ eqToHom eq1.symm := by
  dsimp only [resQ]; rw [dif_pos hij, dif_neg (by omega), dif_pos h1k]

lemma resQ_d_ge (k : ℕ) {i j : ℤ} (hij : i + 1 = j) (hi : (k : ℤ) ≤ i) : (resQ k).d i j = 0 := by
  have hj1 : ¬ j < (k : ℤ) := by omega
  have hj2 : j ≠ (k : ℤ) := by omega
  dsimp only [resQ]
  rw [dif_pos hij, dif_neg hj1, dif_neg hj2]; rfl

lemma resAug_f_self (k : ℕ) (eqk : (resQ k).X (k : ℤ) = ModuleCat.of A A) :
    (resAug k).f (k : ℤ) ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (k : ℤ) (modZMod k)).hom =
      eqToHom eqk ≫ ModuleCat.ofHom (augZMod k) := by
  have h1 : (resAug k).f (k : ℤ) =
      eqToHom eqk ≫ ModuleCat.ofHom (augZMod k) ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (k : ℤ) (modZMod k)).inv ≫
        eqToHom rfl := dif_pos rfl
  ext x
  rw [h1]
  exact (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (k : ℤ)
    (modZMod k)).inv_hom_id_apply (augZMod k (eqToHom eqk x))

lemma resAug_cycles (k : ℕ) :
    (∀ (i : ℤ) (y : (singleK k).X i), (singleK k).d i (i + 1) y = 0 →
      ∃ x : (resQ k).X i, (resQ k).d i (i + 1) x = 0 ∧
        ∃ z : (singleK k).X (i - 1), (singleK k).d (i - 1) i z = (resAug k).f i x - y) ∧
    (∀ (i : ℤ) (x : (resQ k).X i), (resQ k).d i (i + 1) x = 0 →
      (∃ z : (singleK k).X (i - 1), (singleK k).d (i - 1) i z = (resAug k).f i x) →
      ∃ w : (resQ k).X (i - 1), (resQ k).d (i - 1) i w = x) := by
  set ek := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (k : ℤ) (modZMod k)
  refine ⟨?_, ?_⟩
  · intro i y hy
    by_cases hik : i = (k : ℤ)
    · subst hik
      obtain ⟨n, hn⟩ := ZMod.intCast_surjective (ek.hom y)
      have eqk : (resQ k).X (k : ℤ) = ModuleCat.of A A := by
        dsimp [resQ, resQX]; rw [if_neg (by omega), if_pos rfl]
      refine ⟨eqToHom eqk.symm ((n, 0) : A), by rw [resQ_d_ge k rfl le_rfl]; exact rfl, 0, ?_⟩
      simp only [map_zero]; symm; rw [sub_eq_zero]
      apply (ModuleCat.mono_iff_injective ek.hom).mp inferInstance
      have h1 := DFunLike.congr_fun (congrArg ConcreteCategory.hom (resAug_f_self k eqk))
        (eqToHom eqk.symm ((n, 0) : A))
      have h2 : eqToHom eqk (eqToHom eqk.symm ((n, 0) : A)) = ((n, 0) : A) := DFunLike.congr_fun (congrArg ConcreteCategory.hom (eqToHom_trans eqk.symm eqk)) ((n, 0) : A)
      exact (h1.trans (congrArg (augZMod k) h2)).trans hn
    · have hy0 : y = 0 := isZero_elem (HomologicalComplex.isZero_single_obj_X _ _ _ _ hik) y
      exact ⟨0, by simp, 0, by simp [hy0]⟩
  · intro i x hx ⟨z, hz⟩
    by_cases hil : i < (k : ℤ)
    · have hi1 : i - 1 < (k : ℤ) := by omega
      have eqi : (resQ k).X i = ModuleCat.of A (A × A) := if_pos hil
      have eqi1 : (resQ k).X (i - 1) = ModuleCat.of A (A × A) := if_pos hi1
      let p : A × A := eqToHom eqi x
      have hback : ∀ q : A × A,
          eqToHom eqi (((resQ k).d (i - 1) i) (eqToHom eqi1.symm q)) =
            perDiff (signCoeff k (i - 1)) q := fun q => by
        have hd : eqToHom eqi1.symm ≫ (resQ k).d (i - 1) i ≫ eqToHom eqi =
            ModuleCat.ofHom (perDiff (signCoeff k (i - 1))) := by
          rw [resQ_d_lt k (by omega) hil, Category.assoc, Category.assoc,
            eqToHom_trans, eqToHom_refl, Category.comp_id,
            eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        exact DFunLike.congr_fun (congrArg ConcreteCategory.hom hd) q
      by_cases h1 : i + 1 < (k : ℤ)
      · have hp : perDiff (signCoeff k i) p = 0 := by
          have eq1 : (resQ k).X (i + 1) = ModuleCat.of A (A × A) := if_pos h1
          have h0 : eqToHom eq1 (((resQ k).d i (i + 1)) x) = 0 := by rw [hx, map_zero]
          have hd : (resQ k).d i (i + 1) ≫ eqToHom eq1 =
              eqToHom eqi ≫ ModuleCat.ofHom (perDiff (signCoeff k i)) := by
            rw [resQ_d_lt k rfl h1, Category.assoc, Category.assoc,
              eqToHom_trans, eqToHom_refl, Category.comp_id]
          have h2 := DFunLike.congr_fun (congrArg ConcreteCategory.hom hd) x
          exact h2.symm.trans h0
        obtain ⟨q, hq⟩ := ker_perDiff p hp
        have hsc : signCoeff k (i - 1) = -signCoeff k i := by
          have := signCoeff_step k (i := i - 1) (by omega)
          simpa [show i - 1 + 1 = i by omega] using this
        refine ⟨eqToHom eqi1.symm q, ?_⟩
        apply (ModuleCat.mono_iff_injective (eqToHom eqi)).mp inferInstance
        rw [hback q, hsc, hq]
      · have h1k : i + 1 = (k : ℤ) := by omega
        have eq1 : (resQ k).X (i + 1) = ModuleCat.of A A := by
          dsimp [resQ, resQX]; rw [if_neg h1, if_pos h1k]
        have hp : topDiff k p = 0 := by
          have h0 : eqToHom eq1 (((resQ k).d i (i + 1)) x) = 0 := by rw [hx, map_zero]
          have hd : (resQ k).d i (i + 1) ≫ eqToHom eq1 =
              eqToHom eqi ≫ ModuleCat.ofHom (topDiff k) := by
            rw [resQ_d_top k rfl h1k eq1, Category.assoc, Category.assoc,
              eqToHom_trans, eqToHom_refl, Category.comp_id]
          have h2 := DFunLike.congr_fun (congrArg ConcreteCategory.hom hd) x
          exact h2.symm.trans h0
        obtain ⟨q, hq⟩ := ker_topDiff k p hp
        have hsc : signCoeff k (i - 1) = -((2 : ℤ) ^ k) := by
          rw [show i - 1 = (k : ℤ) - 2 by omega, signCoeff_top]
        refine ⟨eqToHom eqi1.symm q, ?_⟩
        apply (ModuleCat.mono_iff_injective (eqToHom eqi)).mp inferInstance
        rw [hback q, hsc, hq]
    · by_cases hik : i = (k : ℤ)
      · subst hik
        have hz0 : z = 0 := isZero_elem
          (HomologicalComplex.isZero_single_obj_X _ _ _ _
            (show (k : ℤ) - 1 ≠ (k : ℤ) by omega)) z
        rw [hz0, map_zero] at hz
        have eqi : (resQ k).X (k : ℤ) = ModuleCat.of A A := by
          dsimp [resQ, resQX]; rw [if_neg (by omega), if_pos rfl]
        have eqi1 : (resQ k).X ((k : ℤ) - 1) = ModuleCat.of A (A × A) := if_pos (by omega)
        let a : A := eqToHom eqi x
        have ha : augZMod k a = 0 := by
          have hfn := resAug_f_self k eqi
          have h0 : ek.hom (((resAug k).f (k : ℤ)) x) = 0 := by rw [← hz]; exact map_zero ek.hom.hom
          have h1 := DFunLike.congr_fun (congrArg ConcreteCategory.hom hfn) x
          exact h1.symm.trans h0
        obtain ⟨p, hp⟩ := ker_augZMod k a ha
        refine ⟨eqToHom eqi1.symm p, ?_⟩
        apply (ModuleCat.mono_iff_injective (eqToHom eqi)).mp inferInstance
        have hd : eqToHom eqi1.symm ≫ (resQ k).d ((k : ℤ) - 1) (k : ℤ) ≫ eqToHom eqi =
            ModuleCat.ofHom (topDiff k) := by
          rw [resQ_d_top k (by omega) rfl eqi, Category.assoc, Category.assoc,
            eqToHom_trans, eqToHom_refl, Category.comp_id,
            eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        exact (DFunLike.congr_fun (congrArg ConcreteCategory.hom hd) p).trans hp
      · have eqi : (resQ k).X i = ModuleCat.of A PUnit := by
          dsimp [resQ, resQX]; rw [if_neg hil, if_neg hik]
        have hx0 : x = 0 := by
          apply (ModuleCat.mono_iff_injective (eqToHom eqi)).mp inferInstance
          cases eqToHom eqi x; rfl
        exact ⟨0, by simp [hx0]⟩

/-- Total complex `compM = ∐_{m : ℕ} (modZMod (m + 1))[-(m + 1)]` and resolution `compP`. -/
noncomputable def compM : CochainComplex (ModuleCat A) ℤ :=
  ∐ fun m : ℕ => singleK (m + 1)

noncomputable def compP : CochainComplex (ModuleCat A) ℤ :=
  ∐ fun m : ℕ => resQ (m + 1)

instance compP_isKProjective : compP.IsKProjective :=
  isKProjective_sigma fun m => resQ (m + 1)

noncomputable def totalAug : compP ⟶ compM :=
  Limits.Sigma.map fun m : ℕ => resAug (m + 1)

instance totalAug_quasiIso : QuasiIso totalAug :=
  quasiIso_sigma_map_of_cycles (fun m : ℕ => resAug (m + 1))
    (fun m => (resAug_cycles (m + 1)).1) (fun m => (resAug_cycles (m + 1)).2)

lemma compM_isDerivedComplete [HasDerivedCategory.{1} (ModuleCat A)] :
    OMA.S_mo_446795.IsDerivedComplete A (idealI + idealJ) (DerivedCategory.Q.obj compM) := by
  refine isDerivedComplete_of_pow_annihilated A (idealI + idealJ) compM ?_ ?_
  · intro i j
    let ev := HomologicalComplex.eval (ModuleCat A) (ComplexShape.up ℤ) i
    let hc := isColimitOfPreserves ev (coproductIsCoproduct fun m : ℕ => singleK (m + 1))
    refine hc.hom_ext fun ⟨m⟩ => ?_
    change (Sigma.ι (fun k : ℕ => singleK (k + 1)) m).f i ≫ compM.d i j = 0
    change (Sigma.ι (fun k : ℕ => singleK (k + 1)) m).f i ≫ compM.d i j =
      (Sigma.ι (fun k : ℕ => singleK (k + 1)) m).f i ≫ 0
    rw [comp_zero]
    refine ((Sigma.ι (fun k : ℕ => singleK (k + 1)) m).comm i j).trans ?_
    have hd0 : (singleK (m + 1)).d i j = 0 := by
      by_cases hi : i = ((m + 1 : ℕ) : ℤ)
      · by_cases hj : j = ((m + 1 : ℕ) : ℤ)
        · exact (singleK (m + 1)).shape i j (by change ¬ i + 1 = j; omega)
        · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hj).eq_of_tgt _ _
      · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi).eq_of_src _ _
    exact (congrArg (· ≫ (Sigma.ι (fun k : ℕ => singleK (k + 1)) m).f j) hd0).trans zero_comp
  · intro f hf i
    let ev := HomologicalComplex.eval (ModuleCat A) (ComplexShape.up ℤ) i
    let hc := isColimitOfPreserves ev (coproductIsCoproduct fun m : ℕ => singleK (m + 1))
    refine ⟨i.toNat + 1, ?_⟩
    suffices hhom : (f ^ (i.toNat + 1)) • 𝟙 (compM.X i) = 0 by
      intro x
      have := DFunLike.congr_fun (congrArg ConcreteCategory.hom hhom) x
      simpa using this
    refine hc.hom_ext fun ⟨m⟩ => ?_
    change (Sigma.ι (fun k : ℕ => singleK (k + 1)) m).f i ≫
      ((f ^ (i.toNat + 1)) • 𝟙 (compM.X i)) =
      (Sigma.ι (fun k : ℕ => singleK (k + 1)) m).f i ≫ 0
    rw [comp_zero]
    have hcs : (Sigma.ι (fun k : ℕ => singleK (k + 1)) m).f i ≫
        ((f ^ (i.toNat + 1)) • 𝟙 (compM.X i)) =
        (f ^ (i.toNat + 1)) • (Sigma.ι (fun k : ℕ => singleK (k + 1)) m).f i :=
      ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
    rw [hcs]
    by_cases him : i = ((m + 1 : ℕ) : ℤ)
    · set N := i.toNat + 1
      have hpow : N = (m + 1) + 1 := by omega
      have hkill : (f ^ N) • 𝟙 ((singleK (m + 1)).X i) = 0 := by
        subst him
        set ek := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ)
          ((m + 1 : ℕ) : ℤ) (modZMod (m + 1))
        ext x
        apply (ModuleCat.mono_iff_injective ek.hom).mp inferInstance
        have h1 : ek.hom.hom ((f ^ N) • x) = (f ^ N) • ek.hom.hom x := map_smul ek.hom.hom _ _
        have h2 : ek.hom.hom 0 = 0 := map_zero ek.hom.hom
        have hann : (f ^ (m + 1)) • (ek.hom.hom x : ZModA (m + 1)) = 0 :=
          modZMod_pow_ann hf (m + 1) (ek.hom.hom x)
        exact h1.trans (by
          rw [hpow, pow_succ, mul_comm, mul_smul, hann, smul_zero]
          exact h2.symm)
      have hsc : (f ^ N) • (Sigma.ι (fun k : ℕ => singleK (k + 1)) m).f i =
          ((f ^ N) • 𝟙 ((singleK (m + 1)).X i)) ≫
            (Sigma.ι (fun k : ℕ => singleK (k + 1)) m).f i :=
        ModuleCat.hom_ext (LinearMap.ext fun x => (map_smul _ _ _).symm)
      exact hsc.trans ((congrArg (· ≫ (Sigma.ι (fun k : ℕ => singleK (k + 1)) m).f i) hkill).trans
        zero_comp)
    · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ him).eq_of_src _ _

/-! ### 4. Failure of derived `J`-completeness for `compP ⊗_A (A ⧸ I)` in `D(A ⧸ I)` -/

abbrev Abar : Type := A ⧸ idealI

def quotToInt : Abar →+* ℤ :=
  Ideal.Quotient.lift idealI fstRingHom fun x hx => by
    rw [idealI, Ideal.mem_span_singleton] at hx
    rcases hx with ⟨a, rfl⟩
    change (epsA * a).fst = 0
    simp [epsA_mul]

@[local simp] lemma quotToInt_mk (a : A) : quotToInt (Ideal.Quotient.mk idealI a) = a.fst := rfl

lemma mk_epsA : Ideal.Quotient.mk idealI epsA = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)

def fbar : Abar := Ideal.Quotient.mk idealI (2 : A)

lemma fbar_mem : fbar ∈ Ideal.map (Ideal.Quotient.mk idealI) idealJ :=
  Ideal.mem_map_of_mem _ (Ideal.subset_span rfl)

/-- Direct sum `S = ⨁_{m : ℕ} ZMod (2 ^ (m + 1))` as an `Abar`-module via `quotToInt : Abar →+* ℤ`. -/
abbrev SType : Type := Π₀ m : ℕ, ZMod (2 ^ (m + 1))

noncomputable instance instModuleAbarS : Module Abar SType :=
  Module.compHom SType quotToInt

lemma abar_smul_S (r : Abar) (s : SType) : r • s = quotToInt r • s := rfl

lemma fbar_smul_S_apply (s : SType) (m : ℕ) : (fbar • s) m = 2 * s m := by
  change (quotToInt fbar • s) m = _
  have hf : quotToInt fbar = 2 := rfl
  rw [hf, DFinsupp.zsmul_apply, zsmul_eq_mul]; push_cast; rfl

noncomputable def modS : ModuleCat Abar := ModuleCat.of Abar SType

noncomputable def extF : CochainComplex (ModuleCat A) ℤ ⥤ CochainComplex (ModuleCat Abar) ℤ :=
  (ModuleCat.extendScalars (Ideal.Quotient.mk idealI)).mapHomologicalComplex (ComplexShape.up ℤ)

noncomputable def extP : CochainComplex (ModuleCat Abar) ℤ := extF.obj compP

/-- Degree-`0` cocycle `wCocycle m ∈ extP.X 0` from `(0, 1) ∈ (resQ (m + 1)).X 0`. -/
noncomputable def wCocycle (m : ℕ) : extP.X 0 :=
  have h0 : (0 : ℤ) < ((m + 1 : ℕ) : ℤ) := by omega
  let e0 : (resQ (m + 1)).X 0 = ModuleCat.of A (A × A) := if_pos h0
  let v0 : (extF.obj (resQ (m + 1))).X 0 :=
    ((ModuleCat.extendScalars (Ideal.Quotient.mk idealI)).map (eqToHom e0.symm))
      ((1 : Abar) ⊗ₜ[A] ((0 : A), (1 : A)))
  ((extF.map (Sigma.ι (fun k : ℕ => resQ (k + 1)) m)).f 0) v0

lemma wCocycle_closed (m : ℕ) : extP.d 0 1 (wCocycle m) = 0 := by
  have h0 : (0 : ℤ) < ((m + 1 : ℕ) : ℤ) := by omega
  have e0 : (resQ (m + 1)).X 0 = ModuleCat.of A (A × A) := if_pos h0
  suffices hloc : ((extF.obj (resQ (m + 1))).d 0 1)
      (((ModuleCat.extendScalars (Ideal.Quotient.mk idealI)).map (eqToHom e0.symm))
        ((1 : Abar) ⊗ₜ[A] ((0 : A), (1 : A)))) = 0 by
    dsimp only [wCocycle]
    have hcm := DFunLike.congr_fun (congrArg ConcreteCategory.hom
      ((extF.map (Sigma.ι (fun k : ℕ => resQ (k + 1)) m)).comm 0 1))
      (((ModuleCat.extendScalars (Ideal.Quotient.mk idealI)).map (eqToHom e0.symm))
        ((1 : Abar) ⊗ₜ[A] ((0 : A), (1 : A))))
    have h0' : ((extF.map (Sigma.ι (fun k : ℕ => resQ (k + 1)) m)).f 1)
        (((extF.obj (resQ (m + 1))).d 0 1)
          (((ModuleCat.extendScalars (Ideal.Quotient.mk idealI)).map (eqToHom e0.symm))
            ((1 : Abar) ⊗ₜ[A] ((0 : A), (1 : A))))) = 0 := by
      rw [hloc, map_zero]
    exact hcm.trans h0'
  let ES := ModuleCat.extendScalars (Ideal.Quotient.mk idealI)
  have hstep : ((extF.obj (resQ (m + 1))).d 0 1)
      ((ES.map (eqToHom e0.symm)) ((1 : Abar) ⊗ₜ[A] ((0 : A), (1 : A)))) =
      (ES.map (eqToHom e0.symm ≫ (resQ (m + 1)).d 0 1))
        ((1 : Abar) ⊗ₜ[A] ((0 : A), (1 : A))) := by
    rw [Functor.map_comp]; rfl
  rw [hstep]
  by_cases h1 : (1 : ℤ) < ((m + 1 : ℕ) : ℤ)
  · have hd : eqToHom e0.symm ≫ (resQ (m + 1)).d 0 1 =
        ModuleCat.ofHom (perDiff (signCoeff (m + 1) 0)) ≫
          eqToHom (show ModuleCat.of A (A × A) = (resQ (m + 1)).X 1 from (if_pos h1).symm) := by
      have hd0 := resQ_d_lt (m + 1) (i := 0) (j := 1) rfl h1
      rw [hd0, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [hd, Functor.map_comp]; change (ES.map _) ((ES.map (ModuleCat.ofHom (perDiff (signCoeff (m + 1) 0)))) ((1 : Abar) ⊗ₜ[A] ((0 : A), (1 : A)))) = 0
    have hz : (ES.map (ModuleCat.ofHom (perDiff (signCoeff (m + 1) 0))))
        ((1 : Abar) ⊗ₜ[A] ((0 : A), (1 : A))) = 0 := by
      change (1 : Abar) ⊗ₜ[A] (perDiff (signCoeff (m + 1) 0) (0, 1)) = 0
      have hp : perDiff (signCoeff (m + 1) 0) (0, 1) = epsA • ((0 : A), (1 : A)) := by
        simp [perDiff]
      rw [hp, ← TensorProduct.smul_tmul]
      have hs0 : epsA • (1 : Abar) = 0 := by
        change Ideal.Quotient.mk idealI epsA * 1 = 0; rw [mk_epsA, zero_mul]
      rw [hs0, TensorProduct.zero_tmul]
    rw [hz]; exact map_zero _
  · have h1k : (1 : ℤ) = ((m + 1 : ℕ) : ℤ) := by omega
    have e1 : (resQ (m + 1)).X 1 = ModuleCat.of A A := by
      change resQX (m + 1) 1 = _; unfold resQX; rw [if_neg h1, if_pos h1k]
    have hd : eqToHom e0.symm ≫ (resQ (m + 1)).d 0 1 =
        ModuleCat.ofHom (topDiff (m + 1)) ≫ eqToHom e1.symm := by
      have hd0 := resQ_d_top (m + 1) (i := 0) (j := 1) rfl h1k e1
      rw [hd0, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [hd, Functor.map_comp]; change (ES.map _) ((ES.map (ModuleCat.ofHom (topDiff (m + 1)))) ((1 : Abar) ⊗ₜ[A] ((0 : A), (1 : A)))) = 0
    have hz : (ES.map (ModuleCat.ofHom (topDiff (m + 1))))
        ((1 : Abar) ⊗ₜ[A] ((0 : A), (1 : A))) = 0 := by
      change (1 : Abar) ⊗ₜ[A] (topDiff (m + 1) (0, 1)) = 0
      have hp : topDiff (m + 1) (0, 1) = epsA • (1 : A) := by simp [topDiff]
      rw [hp, ← TensorProduct.smul_tmul]
      have hs0 : epsA • (1 : Abar) = 0 := by
        change Ideal.Quotient.mk idealI epsA * 1 = 0; rw [mk_epsA, zero_mul]
      rw [hs0, TensorProduct.zero_tmul]
    rw [hz]; exact map_zero _

/-- Chain map `betaMap : locRes Abar fbar ⟶ extP⟦1⟧` sending `e_m ∈ X (-1)` to `wCocycle m`. -/
noncomputable def betaMap : locRes Abar fbar ⟶ extP⟦(1 : ℤ)⟧ where
  f i :=
    if hi : i = -1 then
      eqToHom (show (locRes Abar fbar).X i = ModuleCat.of Abar (ℕ →₀ Abar) by dsimp only [locRes]; rw [if_pos hi]) ≫
        ModuleCat.ofHom (Finsupp.linearCombination Abar wCocycle) ≫
        eqToHom (show extP.X 0 = (extP⟦(1 : ℤ)⟧).X i by change extP.X 0 = extP.X (i + 1); rw [hi]; simp)
    else 0
  comm' i j hij := by
    change i + 1 = j at hij; subst hij
    by_cases hi : i = -1
    · subst hi
      rw [dif_pos rfl, dif_neg (show (-1 : ℤ) + 1 ≠ -1 by omega), comp_zero]
      have hkill : ∀ v : ℕ →₀ Abar,
          extP.d 0 1 (Finsupp.linearCombination Abar wCocycle v) = 0 := by
        have hl : (extP.d 0 1).hom.comp (Finsupp.linearCombination Abar wCocycle) = 0 :=
          Finsupp.lhom_ext' fun m => LinearMap.ext_ring (by
            simp only [LinearMap.comp_apply, Finsupp.lsingle_apply,
              Finsupp.linearCombination_single, one_smul, LinearMap.zero_apply, wCocycle_closed])
        exact fun v => LinearMap.congr_fun hl v
      ext v
      have hdv : ((extP⟦(1 : ℤ)⟧).d (-1) (-1 + 1))
          (Finsupp.linearCombination Abar wCocycle v) =
          (1 : ℤ).negOnePow • (extP.d 0 1 (Finsupp.linearCombination Abar wCocycle v)) := rfl
      exact hdv.trans (by rw [hkill v, smul_zero]; rfl)
    · rw [dif_neg hi, zero_comp]; symm
      have hd0 : (locRes Abar fbar).d i (i + 1) = 0 := dif_neg hi
      rw [hd0, zero_comp]

/-- `A`-linear map `(A × A) → restrictScalars modS` sending `(u, v) ↦ single m v.fst`,
and its adjoint `Abar`-linear morphism `projHom m : extendScalars (A × A) ⟶ modS`. -/
noncomputable def projBase (m : ℕ) :
    ModuleCat.of A (A × A) ⟶
      (ModuleCat.restrictScalars (Ideal.Quotient.mk idealI)).obj modS :=
  let RS : ModuleCat A := (ModuleCat.restrictScalars (Ideal.Quotient.mk idealI)).obj modS
  ModuleCat.ofHom (X := A × A) (Y := RS)
    { toFun := fun (p : A × A) =>
        (DFinsupp.single m (p.2.fst : ZMod (2 ^ (m + 1))) : SType)
      map_add' := fun p q => by
        change (DFinsupp.single m (((p.2.fst + q.2.fst : ℤ) : ZMod (2 ^ (m + 1)))) : SType) = _
        push_cast; exact DFinsupp.single_add m _ _
      map_smul' := fun a p => by
        simp only [RingHom.id_apply]
        change (DFinsupp.single m (((a.fst * p.2.fst : ℤ) : ZMod (2 ^ (m + 1)))) : SType) =
          (Ideal.Quotient.mk idealI a) •
            (DFinsupp.single m (p.2.fst : ZMod (2 ^ (m + 1))) : SType)
        rw [abar_smul_S, quotToInt_mk, ← DFinsupp.single_smul, zsmul_eq_mul]
        push_cast; rfl }

noncomputable def projHom (m : ℕ) :
    (ModuleCat.extendScalars (Ideal.Quotient.mk idealI)).obj (ModuleCat.of A (A × A)) ⟶ modS :=
  ((ModuleCat.extendRestrictScalarsAdj (Ideal.Quotient.mk idealI)).homEquiv _ _).symm (projBase m)

lemma projHom_comp_perDiff (m : ℕ) :
    (ModuleCat.extendScalars (Ideal.Quotient.mk idealI)).map
        (ModuleCat.ofHom (perDiff (signCoeff (m + 1) (-1)))) ≫
      projHom m = 0 := by
  let adj := ModuleCat.extendRestrictScalarsAdj (Ideal.Quotient.mk idealI)
  apply (adj.homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_zero, comp_zero,
    Functor.map_comp, ← Category.assoc]
  have hnat := (adj.unit.naturality (ModuleCat.ofHom (perDiff (signCoeff (m + 1) (-1))))).symm
  exact (congrArg (· ≫ (ModuleCat.restrictScalars (Ideal.Quotient.mk idealI)).map (projHom m))
    hnat).trans (by
      have hpr : adj.unit.app (ModuleCat.of A (A × A)) ≫ (ModuleCat.restrictScalars (Ideal.Quotient.mk idealI)).map (projHom m) = projBase m := (adj.homEquiv _ _).apply_symm_apply (projBase m)
      rw [Category.assoc, hpr]
      apply ModuleCat.hom_ext; refine LinearMap.ext fun p => ?_
      change (DFinsupp.single m
        (((perDiff (signCoeff (m + 1) (-1)) p).2.fst : ℤ) : ZMod (2 ^ (m + 1))) : SType) = 0
      rw [(perDiff_val _ p).2.2.1]
      have hz : ((2 : ZMod (2 ^ (m + 1))) ^ (m + 1)) = 0 := by
        norm_cast; exact ZMod.natCast_self (2 ^ (m + 1))
      have hval : ((signCoeff (m + 1) (-1) * p.1.fst : ℤ) : ZMod (2 ^ (m + 1))) = 0 := by
        dsimp [signCoeff]; push_cast; rw [hz]; ring
      rw [hval, DFinsupp.single_zero])

lemma projHom_tmul_01 (m : ℕ) :
    (projHom m) ((1 : Abar) ⊗ₜ[A] ((0 : A), (1 : A))) =
      DFinsupp.single m (1 : ZMod (2 ^ (m + 1))) := by
  let adj := ModuleCat.extendRestrictScalarsAdj (Ideal.Quotient.mk idealI)
  have hu : (projBase m) ((0 : A), (1 : A)) =
      (projHom m) ((1 : Abar) ⊗ₜ[A] ((0 : A), (1 : A))) := by
    have h1 : adj.unit.app (ModuleCat.of A (A × A)) ≫
        (ModuleCat.restrictScalars (Ideal.Quotient.mk idealI)).map (projHom m) = projBase m :=
      (adj.homEquiv _ _).apply_symm_apply (projBase m)
    exact (DFunLike.congr_fun (congrArg ConcreteCategory.hom h1) ((0 : A), (1 : A))).symm
  rw [← hu]
  change (DFinsupp.single m (((1 : ℤ) : ZMod (2 ^ (m + 1)))) : SType) = _
  simp

/-- Degree-`0` morphism `rho0 : extP.X 0 ⟶ modS` glued via the left adjoint `extendScalars`. -/
noncomputable def rho0 : extP.X 0 ⟶ modS :=
  let adj := ModuleCat.extendRestrictScalarsAdj (Ideal.Quotient.mk idealI)
  let ev0 := HomologicalComplex.eval (ModuleCat A) (ComplexShape.up ℤ) 0
  let hc0 := isColimitOfPreserves ev0 (coproductIsCoproduct fun k : ℕ => resQ (k + 1))
  let RS := (ModuleCat.restrictScalars (Ideal.Quotient.mk idealI)).obj modS
  let cf : Cocone (Discrete.functor (fun k : ℕ => resQ (k + 1)) ⋙ ev0) :=
    Cocone.mk RS
      { app := fun ⟨m⟩ =>
          eqToHom (show (resQ (m + 1)).X 0 = ModuleCat.of A (A × A) from if_pos (by omega)) ≫
            projBase m
        naturality := fun ⟨a⟩ ⟨b⟩ g => by
          cases Discrete.eq_of_hom g
          rw [Subsingleton.elim g (𝟙 _)]
          exact (Category.id_comp _).trans (Category.comp_id _).symm }
  (adj.homEquiv (compP.X 0) modS).symm (hc0.desc cf)

lemma rho0_fac (m : ℕ) :
    (ModuleCat.extendScalars (Ideal.Quotient.mk idealI)).map
        ((Sigma.ι (fun k : ℕ => resQ (k + 1)) m).f 0) ≫ rho0 =
      (ModuleCat.extendScalars (Ideal.Quotient.mk idealI)).map
        (eqToHom (show (resQ (m + 1)).X 0 = ModuleCat.of A (A × A) from if_pos (by omega))) ≫
        projHom m := by
  let adj := ModuleCat.extendRestrictScalarsAdj (Ideal.Quotient.mk idealI)
  let ev0 := HomologicalComplex.eval (ModuleCat A) (ComplexShape.up ℤ) 0
  let hc0 := isColimitOfPreserves ev0 (coproductIsCoproduct fun k : ℕ => resQ (k + 1))
  apply (adj.homEquiv ((resQ (m + 1)).X 0) modS).injective
  have hL : (adj.homEquiv _ _)
      ((ModuleCat.extendScalars (Ideal.Quotient.mk idealI)).map
        ((Sigma.ι (fun k : ℕ => resQ (k + 1)) m).f 0) ≫ rho0) =
      ((Sigma.ι (fun k : ℕ => resQ (k + 1)) m).f 0) ≫ (adj.homEquiv _ _) rho0 :=
    Adjunction.homEquiv_naturality_left adj _ _
  have hR : (adj.homEquiv _ _)
      ((ModuleCat.extendScalars (Ideal.Quotient.mk idealI)).map
        (eqToHom (show (resQ (m + 1)).X 0 = ModuleCat.of A (A × A) from if_pos (by omega))) ≫
        projHom m) =
      eqToHom (show (resQ (m + 1)).X 0 = ModuleCat.of A (A × A) from if_pos (by omega)) ≫
        (adj.homEquiv _ _) (projHom m) :=
    Adjunction.homEquiv_naturality_left adj _ _
  let cf : Cocone (Discrete.functor (fun k : ℕ => resQ (k + 1)) ⋙ ev0) :=
    Cocone.mk ((ModuleCat.restrictScalars (Ideal.Quotient.mk idealI)).obj modS)
      { app := fun ⟨l⟩ =>
          eqToHom (show (resQ (l + 1)).X 0 = ModuleCat.of A (A × A) from if_pos (by omega)) ≫
            projBase l
        naturality := fun ⟨a⟩ ⟨b⟩ g => by
          cases Discrete.eq_of_hom g
          rw [Subsingleton.elim g (𝟙 _)]
          exact (Category.id_comp _).trans (Category.comp_id _).symm }
  have hr1 : (adj.homEquiv (compP.X 0) modS) rho0 = hc0.desc cf :=
    (adj.homEquiv (compP.X 0) modS).apply_symm_apply (hc0.desc cf)
  have hr2 : (adj.homEquiv (ModuleCat.of A (A × A)) modS) (projHom m) = projBase m :=
    (adj.homEquiv (ModuleCat.of A (A × A)) modS).apply_symm_apply (projBase m)
  refine hL.trans (Eq.trans ?_ hR.symm)
  rw [hr2]
  exact (congrArg ((Sigma.ι (fun k : ℕ => resQ (k + 1)) m).f 0 ≫ ·) hr1).trans (hc0.fac cf ⟨m⟩)

lemma d_comp_rho0 : extP.d (-1) 0 ≫ rho0 = 0 := by
  let adj := ModuleCat.extendRestrictScalarsAdj (Ideal.Quotient.mk idealI)
  let ES := ModuleCat.extendScalars (Ideal.Quotient.mk idealI)
  let evm := HomologicalComplex.eval (ModuleCat A) (ComplexShape.up ℤ) (-1)
  let hcm := isColimitOfPreserves evm (coproductIsCoproduct fun k : ℕ => resQ (k + 1))
  apply (adj.homEquiv (compP.X (-1)) modS).injective
  have hz : (adj.homEquiv (compP.X (-1)) modS) 0 = 0 := by
    rw [Adjunction.homEquiv_unit, Functor.map_zero, comp_zero]
  have hL : (adj.homEquiv (compP.X (-1)) modS) (ES.map (compP.d (-1) 0) ≫ rho0) =
      compP.d (-1) 0 ≫ (adj.homEquiv (compP.X 0) modS) rho0 :=
    Adjunction.homEquiv_naturality_left adj _ _
  refine hL.trans (Eq.trans ?_ hz.symm)
  refine hcm.hom_ext fun ⟨m⟩ => ?_
  change (Sigma.ι (fun k : ℕ => resQ (k + 1)) m).f (-1) ≫
    (compP.d (-1) 0 ≫ (adj.homEquiv (compP.X 0) modS) rho0) =
    (Sigma.ι (fun k : ℕ => resQ (k + 1)) m).f (-1) ≫ 0
  rw [comp_zero]
  have hcm0 : (Sigma.ι (fun k : ℕ => resQ (k + 1)) m).f (-1) ≫ compP.d (-1) 0 =
      (resQ (m + 1)).d (-1) 0 ≫ (Sigma.ι (fun k : ℕ => resQ (k + 1)) m).f 0 :=
    (Sigma.ι (fun k : ℕ => resQ (k + 1)) m).comm (-1) 0
  refine (Category.assoc ((Sigma.ι (fun k : ℕ => resQ (k + 1)) m).f (-1))
    (compP.d (-1) 0) _).symm.trans
    (((congrArg (· ≫ (adj.homEquiv (compP.X 0) modS) rho0) hcm0).trans
      (Category.assoc _ _ _)).trans ?_)
  have h1a : (adj.homEquiv ((resQ (m + 1)).X 0) modS)
      (ES.map ((Sigma.ι (fun k : ℕ => resQ (k + 1)) m).f 0) ≫ rho0) =
      (Sigma.ι (fun k : ℕ => resQ (k + 1)) m).f 0 ≫ (adj.homEquiv (compP.X 0) modS) rho0 :=
    Adjunction.homEquiv_naturality_left adj _ _
  have h1 : (adj.homEquiv ((resQ (m + 1)).X (-1)) modS)
      (ES.map ((resQ (m + 1)).d (-1) 0) ≫
        (ES.map ((Sigma.ι (fun k : ℕ => resQ (k + 1)) m).f 0) ≫ rho0)) =
      (resQ (m + 1)).d (-1) 0 ≫
        ((Sigma.ι (fun k : ℕ => resQ (k + 1)) m).f 0 ≫ (adj.homEquiv (compP.X 0) modS) rho0) :=
    (Adjunction.homEquiv_naturality_left adj _ _).trans
      (congrArg ((resQ (m + 1)).d (-1) 0 ≫ ·) h1a)
  refine h1.symm.trans ?_
  have h0 : (0 : ℤ) < ((m + 1 : ℕ) : ℤ) := by omega
  have hm1 : (-1 : ℤ) < ((m + 1 : ℕ) : ℤ) := by omega
  have eqm1 : (resQ (m + 1)).X (-1) = ModuleCat.of A (A × A) := by
    change resQX (m + 1) (-1) = _; unfold resQX; rw [if_pos hm1]
  have hd : (resQ (m + 1)).d (-1) 0 ≫
        eqToHom (show (resQ (m + 1)).X 0 = ModuleCat.of A (A × A) from if_pos h0) =
      eqToHom eqm1 ≫ ModuleCat.ofHom (perDiff (signCoeff (m + 1) (-1))) := by
    rw [resQ_d_lt (m + 1) (by omega) h0, Category.assoc, Category.assoc,
      eqToHom_trans, eqToHom_refl, Category.comp_id]
  have hkill0 : ES.map ((resQ (m + 1)).d (-1) 0) ≫
      (ES.map ((Sigma.ι (fun k : ℕ => resQ (k + 1)) m).f 0) ≫ rho0) = 0 := by
    rw [rho0_fac m, ← Category.assoc, ← ES.map_comp, hd, ES.map_comp,
      Category.assoc, projHom_comp_perDiff m, comp_zero]
  rw [hkill0, Adjunction.homEquiv_unit, Functor.map_zero, comp_zero]

noncomputable def rhoMap : extP ⟶ singleZero Abar modS where
  f i :=
    if hi : i = 0 then
      eqToHom (by subst hi; rfl) ≫ rho0 ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) modS).inv ≫
        eqToHom (by subst hi; rfl)
    else 0
  comm' i j hij := by
    change i + 1 = j at hij; subst hij
    by_cases hj : i + 1 = 0
    · have hi : i = -1 := by omega
      subst hi
      rw [dif_neg (show (-1 : ℤ) ≠ 0 by omega), zero_comp,
        dif_pos (show (-1 : ℤ) + 1 = 0 by omega)]; symm
      have hd : extP.d (-1) (-1 + 1) ≫
          eqToHom (show extP.X (-1 + 1) = extP.X 0 from rfl) ≫ rho0 = 0 := d_comp_rho0
      rw [← Category.assoc (eqToHom _), ← Category.assoc (extP.d (-1) (-1 + 1)), hd, zero_comp]
    · rw [dif_neg hj, comp_zero]
      exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hj).eq_of_tgt _ _

lemma rhoMap_wCocycle (m : ℕ) :
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) modS).hom
      ((rhoMap.f 0) (wCocycle m)) =
      DFinsupp.single m (1 : ZMod (2 ^ (m + 1))) := by
  have h0 : (0 : ℤ) < ((m + 1 : ℕ) : ℤ) := by omega
  let e0 : (resQ (m + 1)).X 0 = ModuleCat.of A (A × A) := if_pos h0
  let ES := ModuleCat.extendScalars (Ideal.Quotient.mk idealI)
  let sIso := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) modS
  have hrf : ∀ y : extP.X 0, sIso.hom ((rhoMap.f 0) y) = rho0 y := fun y =>
    sIso.inv_hom_id_apply (rho0 y)
  rw [hrf]
  have hcomp : ES.map (eqToHom e0.symm) ≫
      (ES.map ((Sigma.ι (fun k : ℕ => resQ (k + 1)) m).f 0) ≫ rho0) = projHom m := by
    rw [rho0_fac m, ← Category.assoc, ← ES.map_comp,
      eqToHom_trans, eqToHom_refl, ES.map_id, Category.id_comp]
  exact (DFunLike.congr_fun (congrArg ConcreteCategory.hom hcomp)
    ((1 : Abar) ⊗ₜ[A] ((0 : A), (1 : A)))).trans (projHom_tmul_01 m)

/-- No sequence `s : ℕ → ⨁_{m : ℕ} ZMod (2 ^ (m + 1))` solves `s m - 2 s (m + 1) = single m 1`. -/
lemma no_telescoping_seq (s : ℕ → SType)
    (hs : ∀ m : ℕ, s m - fbar • s (m + 1) = DFinsupp.single m (1 : ZMod (2 ^ (m + 1)))) :
    False := by
  obtain ⟨M, hM⟩ := Infinite.exists_notMem_finset (s 0).support
  have hs0 : s 0 M = 0 := Classical.not_not.mp fun h => hM (DFinsupp.mem_support_iff.mpr h)
  have hpow : ∀ j ≤ M, (2 : ZMod (2 ^ (M + 1))) ^ j * s j M = 0 := by
    intro j
    induction j with
    | zero => intro _; simpa using hs0
    | succ j ih =>
      intro hj
      have hstep := DFunLike.congr_fun (hs j) M
      rw [DFinsupp.sub_apply, fbar_smul_S_apply,
        DFinsupp.single_eq_of_ne (show M ≠ j by omega), sub_eq_zero] at hstep
      have hprev := ih (by omega)
      rw [hstep] at hprev
      simpa [pow_succ, mul_assoc] using hprev
  have hzero : (2 : ZMod (2 ^ (M + 1))) ^ M * s M M = 0 := hpow M le_rfl
  have hM_eq : s M M = 1 + 2 * s (M + 1) M := by
    have := DFunLike.congr_fun (hs M) M
    rw [DFinsupp.sub_apply, fbar_smul_S_apply, DFinsupp.single_eq_same, sub_eq_iff_eq_add] at this
    exact this
  rw [hM_eq, mul_add, mul_one, ← mul_assoc, ← pow_succ] at hzero
  have h2pow0 : (2 : ZMod (2 ^ (M + 1))) ^ (M + 1) = 0 := by
    norm_cast; exact ZMod.natCast_self (2 ^ (M + 1))
  rw [h2pow0, zero_mul, add_zero] at hzero
  have hval : ((2 ^ M : ℕ) : ZMod (2 ^ (M + 1))).val = 2 ^ M :=
    ZMod.val_natCast_of_lt (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self M))
  have hcast : ((2 ^ M : ℕ) : ZMod (2 ^ (M + 1))) = 0 := by push_cast; exact hzero
  rw [hcast, ZMod.val_zero] at hval
  exact absurd hval.symm (Nat.pos_of_ne_zero (pow_ne_zero M (by norm_num))).ne'

lemma extP_not_isDerivedComplete [HasDerivedCategory.{1} (ModuleCat Abar)] :
    ¬ OMA.S_mo_446795.IsDerivedComplete Abar
      (Ideal.map (Ideal.Quotient.mk idealI) idealJ)
      (OMA.S_mo_446795.derivedQuotientBaseChange idealI compP) := by
  intro hcomp
  have : QuasiIso (locAug Abar fbar) := locAug_quasiIso Abar fbar
  have : IsIso (DerivedCategory.Q.map (locAug Abar fbar)) := by
    rw [DerivedCategory.isIso_Q_map_iff_quasiIso]; infer_instance
  let eS : (DerivedCategory.singleFunctor (ModuleCat Abar) 0).obj
      (ModuleCat.of Abar (Localization.Away fbar)) ≅
      DerivedCategory.Q.obj (singleZero Abar (ModuleCat.of Abar (Localization.Away fbar))) :=
    (DerivedCategory.singleFunctorIsoCompQ (ModuleCat Abar) 0).app _
  let eP : DerivedCategory.Q.obj (extP⟦(1 : ℤ)⟧) ≅ (DerivedCategory.Q.obj extP)⟦(1 : ℤ)⟧ :=
    ((DerivedCategory.Q (C := ModuleCat Abar)).commShiftIso (1 : ℤ)).app extP
  let φ : (DerivedCategory.singleFunctor (ModuleCat Abar) 0).obj
      (ModuleCat.of Abar (Localization.Away fbar)) ⟶
      (DerivedCategory.Q.obj extP)⟦(1 : ℤ)⟧ :=
    eS.hom ≫ inv (DerivedCategory.Q.map (locAug Abar fbar)) ≫
      DerivedCategory.Q.map betaMap ≫ eP.hom
  have hφ0 : φ = 0 := hcomp fbar fbar_mem 1 φ
  have hbeta0 : DerivedCategory.Q.map betaMap = 0 := by
    have h1 : DerivedCategory.Q.map (locAug Abar fbar) ≫ eS.inv ≫ φ ≫ eP.inv =
        DerivedCategory.Q.map betaMap := by simp [φ]
    rw [hφ0] at h1; simpa using h1.symm
  have hcomp0 : DerivedCategory.Q.map (betaMap ≫ (rhoMap⟦(1 : ℤ)⟧')) = 0 := by
    rw [Functor.map_comp, hbeta0, zero_comp]
  obtain ⟨H⟩ := nonempty_homotopy_zero_of_Q_map_eq_zero (betaMap ≫ (rhoMap⟦(1 : ℤ)⟧')) hcomp0
  have hcomm := H.comm (-1)
  rw [HomologicalComplex.zero_f, add_zero,
    dNext_eq _ (show (ComplexShape.up ℤ).Rel (-1) 0 by simp),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel (-2) (-1) by simp)] at hcomm
  have hdS : ((singleZero Abar modS)⟦(1 : ℤ)⟧).d (-2) (-1) = 0 := by
    change _ • (singleZero Abar modS).d _ _ = 0
    have h0 : (singleZero Abar modS).d (-2 + 1) (-1 + 1) = 0 :=
      (HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)).eq_of_src _ _
    rw [h0, smul_zero]
  rw [hdS, comp_zero, add_zero] at hcomm
  set e0 := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) modS
  let eqS : ((singleZero Abar modS)⟦(1 : ℤ)⟧).X (-1) = (singleZero Abar modS).X 0 := rfl
  let hLin : (ℕ →₀ Abar) →ₗ[Abar] SType :=
    (eqToHom (show ModuleCat.of Abar (ℕ →₀ Abar) = (locRes Abar fbar).X 0 from rfl) ≫
      H.hom 0 (-1) ≫ eqToHom eqS ≫ e0.hom).hom
  let s : ℕ → SType := fun m => hLin (Finsupp.single m (1 : Abar))
  refine no_telescoping_seq s fun m => ?_
  have hce : (betaMap ≫ (rhoMap⟦(1 : ℤ)⟧')).f (-1) ≫ eqToHom eqS ≫ e0.hom =
      (locRes Abar fbar).d (-1) 0 ≫ H.hom 0 (-1) ≫ eqToHom eqS ≫ e0.hom := by
    rw [← Category.assoc, hcomm, Category.assoc]
  have hm := DFunLike.congr_fun (congrArg ConcreteCategory.hom hce) (Finsupp.single m (1 : Abar))
  have hlhs : (((betaMap ≫ (rhoMap⟦(1 : ℤ)⟧')).f (-1) ≫ eqToHom eqS ≫ e0.hom))
      (Finsupp.single m (1 : Abar)) = DFinsupp.single m (1 : ZMod (2 ^ (m + 1))) := by
    have h1 : (((betaMap ≫ (rhoMap⟦(1 : ℤ)⟧')).f (-1) ≫ eqToHom eqS ≫ e0.hom))
        (Finsupp.single m (1 : Abar)) = e0.hom ((rhoMap.f 0) (wCocycle m)) := by
      change e0.hom ((rhoMap.f 0) (Finsupp.linearCombination Abar wCocycle
        (Finsupp.single m (1 : Abar)))) = _
      rw [Finsupp.linearCombination_single, one_smul]
    exact h1.trans (rhoMap_wCocycle m)
  have hrhs : (((locRes Abar fbar).d (-1) 0 ≫ H.hom 0 (-1) ≫ eqToHom eqS ≫ e0.hom))
      (Finsupp.single m (1 : Abar)) = s m - fbar • s (m + 1) := by
    change hLin (shiftDiff Abar fbar (Finsupp.single m (1 : Abar))) = _
    rw [shiftDiff_single, map_sub,
      show Finsupp.single (m + 1) fbar = fbar • Finsupp.single (m + 1) (1 : Abar) by simp,
      map_smul]
  exact hrhs.symm.trans (hm.symm.trans hlhs)

end Mo446795Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_446795.main) := by
  intro h
  have : HasDerivedCategory.{1} (ModuleCat Mo446795Proof.A) :=
    HasDerivedCategory.standard (ModuleCat Mo446795Proof.A)
  have : HasDerivedCategory.{1} (ModuleCat Mo446795Proof.Abar) :=
    HasDerivedCategory.standard (ModuleCat Mo446795Proof.Abar)
  exact Mo446795Proof.extP_not_isDerivedComplete
    (h Mo446795Proof.A Mo446795Proof.idealI Mo446795Proof.idealJ
      (Submodule.fg_span_singleton _) (Submodule.fg_span_singleton _)
      (DerivedCategory.Q.obj Mo446795Proof.compM)
      Mo446795Proof.compM_isDerivedComplete
      Mo446795Proof.compP
      Mo446795Proof.compP_isKProjective
      (by
        have : IsIso (DerivedCategory.Q.map Mo446795Proof.totalAug) := by
          rw [DerivedCategory.isIso_Q_map_iff_quasiIso]; infer_instance
        exact ⟨asIso (DerivedCategory.Q.map Mo446795Proof.totalAug)⟩))
