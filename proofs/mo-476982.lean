import OMAStatements.S_mo_476982
import Mathlib

universe u

namespace MO476982Proof

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open OMA.S_mo_476982

/-! ### Part A: Derived sheaf cohomology, Cartan-Serre affine vanishing, and Mayer-Vietoris -/

abbrev AbSh (T : Type u) [TopologicalSpace T] :=
  Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}

lemma ab_isZero_iff (A : AddCommGrpCat.{u}) : IsZero A ↔ ∀ x : A, x = 0 := by
  rw [IsZero.iff_id_eq_zero]
  exact ⟨fun h x => by simpa using congr_arg (fun k : A ⟶ A => k x) h,
    fun h => by ext x; exact h x⟩

noncomputable abbrev evalSh {T : Type u} [TopologicalSpace T] (U : Opens T) :
    AbSh T ⥤ AddCommGrpCat.{u} :=
  sheafToPresheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u} ⋙
    (evaluation (Opens T)ᵒᵖ AddCommGrpCat.{u}).obj (op U)

noncomputable instance evalSh_additive {T : Type u} [TopologicalSpace T] (U : Opens T) :
    (evalSh U).Additive where
  map_add := rfl

noncomputable instance abPushforward_additive {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (abPushforward f).Additive where
  map_add := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ => rfl))

noncomputable abbrev openH {T : Type u} [TopologicalSpace T] (F : AbSh T) (U : Opens T) (i : ℕ) :
    AddCommGrpCat.{u} :=
  ((evalSh U).rightDerived i).obj F

noncomputable abbrev evalCpx {T : Type u} [TopologicalSpace T] {F : AbSh T}
    (I : InjectiveResolution F) (U : Opens T) : CochainComplex AddCommGrpCat.{u} ℕ :=
  ((evalSh U).mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex

/-- Elementwise vanishing criterion for `openH F U i` on an injective resolution `I` of `F`. -/
lemma isZero_homology_iff (C : CochainComplex AddCommGrpCat.{u} ℕ) (i : ℕ) :
    IsZero (C.homology i) ↔
      (match i with
       | 0 => ∀ x : C.X 0, C.d 0 1 x = 0 → x = 0
       | p + 1 => ∀ x : C.X (p + 1), C.d (p + 1) (p + 2) x = 0 →
           ∃ y : C.X p, C.d p (p + 1) y = x) := by
  cases i with
  | zero =>
    constructor
    · intro hz x hx
      let u1 : ULift.{u} ℤ := ULift.up 1
      let zm : AddCommGrpCat.of (ULift.{u} ℤ) →+ C.X 0 :=
        (zmultiplesHom (C.X 0) x).comp
          { toFun := ULift.down, map_zero' := rfl, map_add' := fun _ _ => rfl }
      let φ : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ C.X 0 := AddCommGrpCat.ofHom zm
      have hφ : φ ≫ C.d 0 1 = 0 := by
        apply AddCommGrpCat.ext; rintro ⟨n⟩
        change (C.d 0 1) (n • x) = 0; rw [map_zsmul, hx, smul_zero]
      let c : C.cycles 0 := C.liftCycles φ 1 (by simp) hφ u1
      have hc : C.iCycles 0 c = x := by
        have h1 := congr_arg (fun k : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ C.X 0 => k u1)
          (C.liftCycles_i φ 1 (by simp) hφ)
        change (C.iCycles 0) c = (1 : ℤ) • x at h1
        rwa [one_zsmul] at h1
      have : IsIso (C.homologyπ 0) :=
        ShortComplex.isIso_homologyπ (C.sc 0) (C.shape _ 0 (by simp))
      have hc0 : c = 0 := ((AddCommGrpCat.mono_iff_injective _).mp
        (inferInstance : Mono (C.homologyπ 0)))
        (by rw [map_zero]; exact (ab_isZero_iff _).mp hz _)
      rw [← hc, hc0, map_zero]
    · intro h
      rw [ab_isZero_iff]
      intro z
      obtain ⟨c, rfl⟩ := ((AddCommGrpCat.epi_iff_surjective _).mp
        (inferInstance : Epi (C.homologyπ 0))) z
      have hcd : C.d 0 1 (C.iCycles 0 c) = 0 :=
        congr_arg (fun k : C.cycles 0 ⟶ C.X 1 => k c) (C.iCycles_d 0 1)
      have hc0 : c = 0 := ((AddCommGrpCat.mono_iff_injective _).mp
        (inferInstance : Mono (C.iCycles 0))) (by rw [map_zero]; exact h _ hcd)
      rw [hc0, map_zero]
  | succ p =>
    change IsZero (C.sc (p + 1)).homology ↔ _
    rw [← ShortComplex.exact_iff_isZero_homology]
    change C.ExactAt (p + 1) ↔ _
    rw [HomologicalComplex.exactAt_iff' C p (p + 1) (p + 2) (by simp) (by simp),
      ShortComplex.ab_exact_iff]
    rfl

lemma isZero_openH_iff {T : Type u} [TopologicalSpace T] {F : AbSh T}
    (I : InjectiveResolution F) (U : Opens T) (i : ℕ) :
    IsZero (openH F U i) ↔
      (match i with
       | 0 => ∀ x : (I.cocomplex.X 0).obj.obj (op U),
           (I.cocomplex.d 0 1).hom.app (op U) x = 0 → x = 0
       | p + 1 => ∀ x : (I.cocomplex.X (p + 1)).obj.obj (op U),
           (I.cocomplex.d (p + 1) (p + 2)).hom.app (op U) x = 0 →
           ∃ y : (I.cocomplex.X p).obj.obj (op U),
             (I.cocomplex.d p (p + 1)).hom.app (op U) y = x) := by
  rw [Iso.isZero_iff (I.isoRightDerivedObj (evalSh U) i)]
  exact isZero_homology_iff (evalCpx I U) i

/-- Left exactness of `evalSh U`: if `0 → A → B → C` is exact in `AbSh T` with `Mono f`, then
`f_U` is injective and `ker g_U = range f_U`. -/
lemma evalSh_left_exact {T : Type u} [TopologicalSpace T]
    {S : ShortComplex (AbSh T)} (hS : S.Exact) [Mono S.f] (U : Opens T) :
    Function.Injective (S.f.hom.app (op U)) ∧
      ∀ x : S.X₂.obj.obj (op U), S.g.hom.app (op U) x = 0 →
        ∃ y : S.X₁.obj.obj (op U), S.f.hom.app (op U) y = x := by
  have hiso : IsLimit (KernelFork.ofι S.f S.zero) := hS.fIsKernel
  have hlimU' := isLimitForkMapOfIsLimit' (evalSh U) S.zero hiso
  have hmU : Mono (S.f.hom.app (op U)) := Functor.map_mono (evalSh U) S.f
  refine ⟨(AddCommGrpCat.mono_iff_injective _).mp hmU, fun x hx => ?_⟩
  let u1 : ULift.{u} ℤ := ULift.up 1
  let zm : AddCommGrpCat.of (ULift.{u} ℤ) →+ S.X₂.obj.obj (op U) :=
    (zmultiplesHom _ x).comp
      { toFun := ULift.down, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let φ : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ S.X₂.obj.obj (op U) := AddCommGrpCat.ofHom zm
  have hφ0 : φ ≫ S.g.hom.app (op U) = 0 := by
    apply AddCommGrpCat.ext; rintro ⟨n⟩
    change S.g.hom.app (op U) (n • x) = 0; rw [map_zsmul, hx, smul_zero]
  obtain ⟨ψ, hψ⟩ := KernelFork.IsLimit.lift' hlimU' φ hφ0
  refine ⟨ψ u1, ?_⟩
  have h1 := congr_arg (fun k : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ S.X₂.obj.obj (op U) => k u1) hψ
  change S.f.hom.app (op U) (ψ u1) = (1 : ℤ) • x at h1
  rwa [one_zsmul] at h1

lemma evalCpx_zero_exact {T : Type u} [TopologicalSpace T] {F : AbSh T}
    (I : InjectiveResolution F) (U : Opens T) :
    Function.Injective ((I.ι.f 0).hom.app (op U)) ∧
      ∀ x : (I.cocomplex.X 0).obj.obj (op U),
        (I.cocomplex.d 0 1).hom.app (op U) x = 0 →
        ∃ y : F.obj.obj (op U), (I.ι.f 0).hom.app (op U) y = x :=
  evalSh_left_exact (InjectiveResolution.exact₀ I) U

/-- If `Γ(M, ⊤)` admits a nonzero global section, then `sheafCohomology Z M 0` is NOT zero. -/
lemma not_isZero_sheafCohomology_zero_of_ne_zero {Z : Scheme.{u}} {M : Z.Modules}
    (s : M.presheaf.obj (op ⊤)) (hs : s ≠ 0) :
    ¬ IsZero (sheafCohomology Z M 0) := by
  intro hz
  let I := InjectiveResolution.of (toAbSheaf M)
  have h0 := (isZero_openH_iff I ⊤ 0).mp hz
  have ⟨hinj, _⟩ := evalCpx_zero_exact I ⊤
  let s' : (((CochainComplex.single₀ (AbSh Z)).obj (toAbSheaf M)).X 0).obj.obj (op ⊤) := s
  have hds : (I.cocomplex.d 0 1).hom.app (op ⊤) ((I.ι.f 0).hom.app (op ⊤) s') = 0 :=
    congr_arg (fun k : toAbSheaf M ⟶ I.cocomplex.X 1 => k.hom.app (op ⊤) s')
      I.ι_f_zero_comp_complex_d
  have hs'0 : s' = 0 := hinj ((h0 _ hds).trans (map_zero _).symm)
  exact hs hs'0

/-- Every abelian sheaf evaluates to `0` on `⊥ : Opens T`, so `H^i(⊥, F) = 0` for all `i : ℕ`. -/
lemma isZero_eval_bot {T : Type u} [TopologicalSpace T] (G : AbSh T) :
    IsZero (G.obj.obj (op (⊥ : Opens T))) := by
  rw [ab_isZero_iff]
  intro x
  let S : Sieve (⊥ : Opens T) := ⊥
  have hcov : S ∈ Opens.grothendieckTopology T ⊥ := fun _ hx => hx.elim
  have hsh := (isSheaf_iff_isSheaf_of_type (Opens.grothendieckTopology T)
    (G.obj ⋙ forget AddCommGrpCat.{u})).mp (Presheaf.isSheaf_comp_of_isSheaf (Opens.grothendieckTopology T) G.obj
        (forget AddCommGrpCat.{u}) G.2) S hcov
  exact hsh.isSeparatedFor.ext fun _ _ hf => hf.elim

lemma isZero_openH_bot {T : Type u} [TopologicalSpace T] (F : AbSh T) (i : ℕ) :
    IsZero (openH F (⊥ : Opens T) i) := by
  let I := InjectiveResolution.of F
  rw [isZero_openH_iff I ⊥ i]
  cases i with
  | zero => intro x _; exact (ab_isZero_iff _).mp (isZero_eval_bot (I.cocomplex.X 0)) x
  | succ p =>
    intro x _
    exact ⟨0, by rw [map_zero]; exact ((ab_isZero_iff _).mp (isZero_eval_bot _) x).symm⟩

/-- Free presheaf `X ↦ ℤ[X ⟶ V]` on an open `V : Opens T`. -/
noncomputable def freeOpenP {T : Type u} [TopologicalSpace T] (V : Opens T) :
    (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj X := AddCommGrpCat.of ((X.unop ⟶ V) →₀ ℤ)
  map g := AddCommGrpCat.ofHom (Finsupp.lmapDomain ℤ ℤ fun f => g.unop ≫ f).toAddMonoidHom
  map_id _ := by apply AddCommGrpCat.ext; intro z; exact Finsupp.mapDomain_id
  map_comp {X Y Z} f g := by
    apply AddCommGrpCat.ext; intro z
    change Finsupp.mapDomain (fun u => (f ≫ g).unop ≫ u) z =
      Finsupp.mapDomain (fun u => g.unop ≫ u) (Finsupp.mapDomain (fun u => f.unop ≫ u) z)
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add a b iha ihb => simp only [Finsupp.mapDomain_add, iha, ihb]
    | single u n => simp only [Finsupp.mapDomain_single, unop_comp, Category.assoc]

/-- Every injective abelian sheaf `G : AbSh T` is flasque: `G(U) ↠ G(W)` for all `W ≤ U`. -/
lemma injective_map_surjective {T : Type u} [TopologicalSpace T]
    (G : AbSh T) [Injective G] {U W : Opens T} (h : W ≤ U) :
    Function.Surjective (G.obj.map (homOfLE h).op) := by
  intro s
  let J := Opens.grothendieckTopology T
  let ιP : freeOpenP W ⟶ freeOpenP U :=
    { app := fun X => AddCommGrpCat.ofHom
        (Finsupp.lmapDomain ℤ ℤ fun f => f ≫ homOfLE h).toAddMonoidHom
      naturality := fun X Y g => by
        apply AddCommGrpCat.ext; intro z
        change Finsupp.mapDomain (fun u : Y.unop ⟶ W => u ≫ homOfLE h)
          (Finsupp.mapDomain (fun u : X.unop ⟶ W => g.unop ≫ u) z) =
          Finsupp.mapDomain (fun u : X.unop ⟶ U => g.unop ≫ u)
            (Finsupp.mapDomain (fun u : X.unop ⟶ W => u ≫ homOfLE h) z)
        induction z using Finsupp.induction_linear with
        | zero => simp
        | add a b iha ihb => simp only [Finsupp.mapDomain_add, iha, ihb]
        | single u n => simp only [Finsupp.mapDomain_single, Category.assoc] }
  have hmonoP : Mono ιP := by
    have : ∀ X, Mono (ιP.app X) := fun X =>
      (AddCommGrpCat.mono_iff_injective _).mpr
        (Finsupp.mapDomain_injective fun _ _ _ => Subsingleton.elim _ _)
    exact NatTrans.mono_of_mono_app ιP
  let ιS := (presheafToSheaf J AddCommGrpCat.{u}).map ιP
  have : Mono ιS := Functor.map_mono (presheafToSheaf J AddCommGrpCat.{u}) ιP
  let αP : freeOpenP W ⟶ G.obj :=
    { app := fun X => AddCommGrpCat.ofHom (Finsupp.liftAddHom fun f : X.unop ⟶ W =>
        { toFun := fun n => n • G.obj.map f.op s
          map_zero' := by simp
          map_add' := fun a b => by simp [add_smul] })
      naturality := fun X Y g => by
        let liftX : ((X.unop ⟶ W) →₀ ℤ) →+ G.obj.obj X :=
          Finsupp.liftAddHom fun f : X.unop ⟶ W =>
            { toFun := fun n => n • G.obj.map f.op s
              map_zero' := by simp
              map_add' := fun a b => by simp [add_smul] }
        let liftY : ((Y.unop ⟶ W) →₀ ℤ) →+ G.obj.obj Y :=
          Finsupp.liftAddHom fun f : Y.unop ⟶ W =>
            { toFun := fun n => n • G.obj.map f.op s
              map_zero' := by simp
              map_add' := fun a b => by simp [add_smul] }
        apply AddCommGrpCat.ext; intro z
        change liftY (Finsupp.mapDomain (fun f => g.unop ≫ f) z) = G.obj.map g (liftX z)
        induction z using Finsupp.induction_linear with
        | zero => simp
        | add a b iha ihb => simp only [Finsupp.mapDomain_add, map_add, iha, ihb]
        | single f n =>
          simp only [liftX, liftY, Finsupp.mapDomain_single, Finsupp.liftAddHom_apply_single,
            AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_zsmul, op_comp, Functor.map_comp]
          rfl }
  let adj := sheafificationAdjunction J AddCommGrpCat.{u}
  let αS := (adj.homEquiv (freeOpenP W) G).symm αP
  let βS := Injective.factorThru αS ιS
  let βP := (adj.homEquiv (freeOpenP U) G) βS
  have hfacP : ιP ≫ βP = αP := by
    have h1 := congr_arg (adj.homEquiv (freeOpenP W) G) (Injective.comp_factorThru αS ιS)
    rw [Adjunction.homEquiv_naturality_left, Equiv.apply_symm_apply] at h1
    exact h1
  refine ⟨βP.app (op U) (Finsupp.single (𝟙 U) 1), ?_⟩
  have h1 : βP.app (op W) ((freeOpenP U).map (homOfLE h).op (Finsupp.single (𝟙 U) (1 : ℤ))) =
      G.obj.map (homOfLE h).op (βP.app (op U) (Finsupp.single (𝟙 U) (1 : ℤ))) :=
    congr_arg (fun k => k (Finsupp.single (𝟙 U) (1 : ℤ))) (βP.naturality (homOfLE h).op)
  have h1' : (freeOpenP U).map (homOfLE h).op (Finsupp.single (𝟙 U) (1 : ℤ)) =
      Finsupp.single (homOfLE h) (1 : ℤ) := by
    change Finsupp.mapDomain (fun f => homOfLE h ≫ f) (Finsupp.single (𝟙 U) (1 : ℤ)) = _
    rw [Finsupp.mapDomain_single, Category.comp_id]
  have h2 : βP.app (op W) (ιP.app (op W) (Finsupp.single (𝟙 W) (1 : ℤ))) =
      αP.app (op W) (Finsupp.single (𝟙 W) (1 : ℤ)) :=
    congr_arg (fun k : freeOpenP W ⟶ G.obj => k.app (op W) (Finsupp.single (𝟙 W) (1 : ℤ))) hfacP
  have h2a : ιP.app (op W) (Finsupp.single (𝟙 W) (1 : ℤ)) = Finsupp.single (homOfLE h) (1 : ℤ) := by
    change Finsupp.mapDomain (fun f => f ≫ homOfLE h) (Finsupp.single (𝟙 W) (1 : ℤ)) = _
    rw [Finsupp.mapDomain_single, Category.id_comp]
  have h2b : αP.app (op W) (Finsupp.single (𝟙 W) (1 : ℤ)) = s := by
    have ha : αP.app (op W) (Finsupp.single (𝟙 W) (1 : ℤ)) =
        (1 : ℤ) • G.obj.map (𝟙 W).op s := Finsupp.liftAddHom_apply_single _ (𝟙 W) 1
    rw [ha, one_zsmul, op_id, G.obj.map_id]; rfl
  rw [← h1, h1', ← h2a, h2, h2b]

/-- Finite open-cover uniqueness and gluing for any `G : AbSh T`. -/
lemma sheaf_fin_glue {T : Type u} [TopologicalSpace T] {m : ℕ} (G : AbSh T)
    (V : Fin m → Opens T) (U : Opens T) (hU : iSup V = U)
    (sf : ∀ j : Fin m, G.obj.obj (op (V j)))
    (hcomp : ∀ i j : Fin m,
      G.obj.map (homOfLE (inf_le_left : V i ⊓ V j ≤ V i)).op (sf i) =
      G.obj.map (homOfLE (inf_le_right : V i ⊓ V j ≤ V j)).op (sf j)) :
    ∃ s : G.obj.obj (op U), ∀ j : Fin m,
      G.obj.map (homOfLE (hU ▸ le_iSup V j)).op s = sf j := by
  have hsub : ∀ {W : Opens T} {i j : Fin m} (hi : W ≤ V i) (hj : W ≤ V j),
      G.obj.map (homOfLE hi).op (sf i) = G.obj.map (homOfLE hj).op (sf j) := by
    intro W i j hi hj
    have hle : W ≤ V i ⊓ V j := le_inf hi hj
    have hmap := congr_arg (G.obj.map (homOfLE hle).op) (hcomp i j)
    simpa only [← AddCommGrpCat.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp] using hmap
  let S : Sieve U :=
    { arrows := fun W _ => ∃ j : Fin m, W ≤ V j
      downward_closed := fun {_ _} _ ⟨j, hj⟩ g => ⟨j, (leOfHom g).trans hj⟩ }
  have hcov : S ∈ Opens.grothendieckTopology T U := fun x hx => by
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (show x ∈ iSup V from hU.symm ▸ hx)
    exact ⟨V j, homOfLE (hU ▸ le_iSup V j), ⟨j, le_rfl⟩, hj⟩
  have hshPt : Presieve.IsSheafFor (G.obj ⋙ forget AddCommGrpCat.{u}) S.arrows :=
    (isSheaf_iff_isSheaf_of_type (Opens.grothendieckTopology T)
      (G.obj ⋙ forget AddCommGrpCat.{u})).mp
      (Presheaf.isSheaf_comp_of_isSheaf (Opens.grothendieckTopology T) G.obj
        (forget AddCommGrpCat.{u}) G.2) S hcov
  let fam : S.arrows.FamilyOfElements (G.obj ⋙ forget AddCommGrpCat.{u}) :=
    fun W _ hf => G.obj.map (homOfLE hf.choose_spec).op (sf hf.choose)
  have hfc : fam.Compatible := fun Y₁ Y₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ _ => by
    change G.obj.map g₁.op (G.obj.map (homOfLE hf₁.choose_spec).op (sf hf₁.choose)) =
      G.obj.map g₂.op (G.obj.map (homOfLE hf₂.choose_spec).op (sf hf₂.choose))
    rw [← AddCommGrpCat.comp_apply, ← AddCommGrpCat.comp_apply, ← Functor.map_comp,
      ← Functor.map_comp, ← op_comp, ← op_comp]
    exact hsub ((leOfHom g₁).trans hf₁.choose_spec) ((leOfHom g₂).trans hf₂.choose_spec)
  refine ⟨hshPt.amalgamate fam hfc, fun j => ?_⟩
  have hmem : S.arrows (homOfLE (hU ▸ le_iSup V j)) := ⟨j, le_rfl⟩
  have hj : G.obj.map (homOfLE (hU ▸ le_iSup V j)).op (hshPt.amalgamate fam hfc) =
      fam _ hmem := hshPt.valid_glue hfc _ hmem
  exact hj.trans ((hsub hmem.choose_spec (le_rfl : V j ≤ V j)).trans
    (by change G.obj.map (𝟙 (op (V j))) (sf j) = sf j; rw [G.obj.map_id]; rfl))

lemma sheaf_section_ext {T : Type u} [TopologicalSpace T] (G : AbSh T) {U : Opens T}
    (s₁ s₂ : G.obj.obj (op U))
    (h : ∀ x ∈ U, ∃ (W : Opens T) (hWU : W ≤ U), x ∈ W ∧
      G.obj.map (homOfLE hWU).op s₁ = G.obj.map (homOfLE hWU).op s₂) :
    s₁ = s₂ := by
  let S : Sieve U :=
    { arrows := fun W f => G.obj.map f.op s₁ = G.obj.map f.op s₂
      downward_closed := fun {W W'} f hf g => by
        rw [op_comp, Functor.map_comp, AddCommGrpCat.comp_apply, AddCommGrpCat.comp_apply, hf] }
  have hcov : S ∈ Opens.grothendieckTopology T U := fun x hx => by
    obtain ⟨W, hWU, hxW, heq⟩ := h x hx
    exact ⟨W, homOfLE hWU, heq, hxW⟩
  have hsh := (isSheaf_iff_isSheaf_of_type (Opens.grothendieckTopology T)
    (G.obj ⋙ forget AddCommGrpCat.{u})).mp (Presheaf.isSheaf_comp_of_isSheaf (Opens.grothendieckTopology T) G.obj
        (forget AddCommGrpCat.{u}) G.2) S hcov
  exact hsh.isSeparatedFor.ext fun W f hf => hf

lemma sheaf_binary_exact {T : Type u} [TopologicalSpace T] (G : AbSh T) (U V : Opens T) :
    (∀ s : G.obj.obj (op (U ⊔ V)),
      G.obj.map (homOfLE le_sup_left).op s = 0 →
      G.obj.map (homOfLE le_sup_right).op s = 0 → s = 0) ∧
    (∀ (su : G.obj.obj (op U)) (sv : G.obj.obj (op V)),
      G.obj.map (homOfLE inf_le_left).op su = G.obj.map (homOfLE inf_le_right).op sv →
      ∃ s : G.obj.obj (op (U ⊔ V)),
        G.obj.map (homOfLE le_sup_left).op s = su ∧
        G.obj.map (homOfLE le_sup_right).op s = sv) := by
  refine ⟨fun s hu hv => sheaf_section_ext G s 0 fun x hx => ?_, fun su sv huv => ?_⟩
  · rcases hx with hxU | hxV
    · exact ⟨U, le_sup_left, hxU, by rwa [map_zero]⟩
    · exact ⟨V, le_sup_right, hxV, by rwa [map_zero]⟩
  · let W : Fin 2 → Opens T := ![U, V]
    have hW : iSup W = U ⊔ V :=
      le_antisymm (iSup_le fun j => by fin_cases j; exact le_sup_left; exact le_sup_right)
        (sup_le (le_iSup W 0) (le_iSup W 1))
    let sf : ∀ j : Fin 2, G.obj.obj (op (W j)) :=
      Fin.cases su (Fin.cases sv (fun i => Fin.elim0 i))
    obtain ⟨s, hs⟩ := sheaf_fin_glue G W (U ⊔ V) hW sf fun i j => by
      fin_cases i <;> fin_cases j
      · rfl
      · exact huv
      · change G.obj.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op sv =
          G.obj.map (homOfLE (inf_le_right : V ⊓ U ≤ U)).op su
        have hswap := congr_arg (G.obj.map (homOfLE (inf_comm U V).ge).op) huv.symm
        simpa only [← AddCommGrpCat.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]
          using hswap
      · rfl
    exact ⟨s, hs 0, hs 1⟩

/-- Ordered Čech intersection open `U ⊓ ⋂_{a : Fin k} V (idx a)`. -/
def cechOpen {T : Type u} [TopologicalSpace T] {m : ℕ}
    (U : Opens T) (V : Fin m → Opens T) {k : ℕ} (idx : Fin k → Fin m) : Opens T :=
  Finset.univ.fold (· ⊓ ·) U fun a : Fin k => V (idx a)

lemma cechOpen_le_parent {T : Type u} [TopologicalSpace T] {m k : ℕ}
    (U : Opens T) (V : Fin m → Opens T) (idx : Fin k → Fin m) :
    cechOpen U V idx ≤ U := by
  dsimp [cechOpen]
  induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
  | empty => exact le_rfl
  | @insert a s ha ih => rw [Finset.fold_insert ha]; exact inf_le_right.trans ih

lemma cechOpen_le_at {T : Type u} [TopologicalSpace T] {m k : ℕ}
    (U : Opens T) (V : Fin m → Opens T) (idx : Fin k → Fin m) (a : Fin k) :
    cechOpen U V idx ≤ V (idx a) := by
  rw [cechOpen, ← Finset.insert_erase (Finset.mem_univ a),
    Finset.fold_insert (Finset.notMem_erase a _)]
  exact inf_le_left

lemma le_cechOpen {T : Type u} [TopologicalSpace T] {m k : ℕ}
    {W U : Opens T} {V : Fin m → Opens T} {idx : Fin k → Fin m}
    (hU : W ≤ U) (hV : ∀ a : Fin k, W ≤ V (idx a)) : W ≤ cechOpen U V idx := by
  dsimp [cechOpen]
  induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
  | empty => exact hU
  | @insert a s ha ih => rw [Finset.fold_insert ha]; exact le_inf (hV a) ih

lemma cechOpen_face_le {T : Type u} [TopologicalSpace T] {m p : ℕ}
    (U : Opens T) (V : Fin m → Opens T) (idx : Fin (p + 2) → Fin m) (r : Fin (p + 2)) :
    cechOpen U V idx ≤ cechOpen U V (idx ∘ r.succAbove) :=
  le_cechOpen (cechOpen_le_parent U V idx) fun a => cechOpen_le_at U V idx (r.succAbove a)

noncomputable def cechDiff {T : Type u} [TopologicalSpace T] {m : ℕ}
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) (U : Opens T) (V : Fin m → Opens T) (p : ℕ)
    (c : ∀ idx : Fin (p + 1) → Fin m, P.obj (op (cechOpen U V idx))) :
    ∀ idx : Fin (p + 2) → Fin m, P.obj (op (cechOpen U V idx)) :=
  fun idx => ∑ r : Fin (p + 2),
    ((-1 : ℤ) ^ (r : ℕ)) •
      P.map (homOfLE (cechOpen_face_le U V idx r)).op (c (idx ∘ r.succAbove))

private lemma succAbove_comp_lt {p : ℕ} {r : Fin (p + 3)} {s : Fin (p + 2)}
    (h : (r : ℕ) ≤ (s : ℕ)) :
    s.succ.succAbove ∘ (⟨r.1, lt_of_le_of_lt h s.2⟩ : Fin (p + 2)).succAbove =
      r.succAbove ∘ s.succAbove := by
  funext a
  let r' : Fin (p + 2) := ⟨r.1, lt_of_le_of_lt h s.2⟩
  change s.succ.succAbove (r'.succAbove a) = r.succAbove (s.succAbove a)
  by_cases h1 : (a : ℕ) < r.1
  · have ha1 : a.castSucc < r' := h1
    have ha2 : a.castSucc.castSucc < s.succ := by change (a : ℕ) < s.1 + 1; omega
    have ha3 : a.castSucc < s := Nat.lt_of_lt_of_le h1 h
    have ha4 : a.castSucc.castSucc < r := h1
    rw [Fin.succAbove_of_castSucc_lt _ _ ha1, Fin.succAbove_of_castSucc_lt _ _ ha2,
      Fin.succAbove_of_castSucc_lt _ _ ha3, Fin.succAbove_of_castSucc_lt _ _ ha4]
  · have ha1 : r' ≤ a.castSucc := Nat.le_of_not_lt h1
    rw [Fin.succAbove_of_le_castSucc _ _ ha1]
    by_cases h2 : (a : ℕ) < s.1
    · have ha2 : a.succ.castSucc < s.succ := by change (a : ℕ) + 1 < s.1 + 1; omega
      have ha3 : a.castSucc < s := h2
      have ha4 : r ≤ a.castSucc.castSucc := Nat.le_of_not_lt h1
      rw [Fin.succAbove_of_castSucc_lt _ _ ha2, Fin.succAbove_of_castSucc_lt _ _ ha3,
        Fin.succAbove_of_le_castSucc _ _ ha4]
      rfl
    · have ha2 : s.succ ≤ a.succ.castSucc := by change s.1 + 1 ≤ (a : ℕ) + 1; omega
      have ha3 : s ≤ a.castSucc := Nat.le_of_not_lt h2
      have ha4 : r ≤ a.succ.castSucc := by change r.1 ≤ (a : ℕ) + 1; omega
      rw [Fin.succAbove_of_le_castSucc _ _ ha2, Fin.succAbove_of_le_castSucc _ _ ha3,
        Fin.succAbove_of_le_castSucc _ _ ha4]

private lemma succAbove_comp_gt {p : ℕ} {r : Fin (p + 3)} {s : Fin (p + 2)}
    (h : ¬ (r : ℕ) ≤ (s : ℕ)) :
    s.castSucc.succAbove ∘ (⟨r.1 - 1, by omega⟩ : Fin (p + 2)).succAbove =
      r.succAbove ∘ s.succAbove := by
  have hlt : (s : ℕ) ≤ r.1 - 1 := by omega
  have hr : (⟨r.1 - 1, by omega⟩ : Fin (p + 2)).succ = r := Fin.ext (by dsimp; omega)
  have h0 := (succAbove_comp_lt (r := s.castSucc) (s := ⟨r.1 - 1, by omega⟩) hlt).symm
  have hs : (⟨(s.castSucc : ℕ), lt_of_le_of_lt hlt (by omega : r.1 - 1 < p + 2)⟩ :
      Fin (p + 2)) = s := Fin.ext rfl
  rw [hr, hs] at h0; exact h0

lemma cechDiff_comp_zero {T : Type u} [TopologicalSpace T] {m : ℕ}
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}) (U : Opens T) (V : Fin m → Opens T) (p : ℕ)
    (c : ∀ idx : Fin (p + 1) → Fin m, P.obj (op (cechOpen U V idx))) :
    cechDiff P U V (p + 1) (cechDiff P U V p c) = 0 := by
  ext idx
  change (∑ r : Fin (p + 3), (-1 : ℤ) ^ (r : ℕ) •
    P.map (homOfLE (cechOpen_face_le U V idx r)).op
      (∑ s : Fin (p + 2), (-1 : ℤ) ^ (s : ℕ) •
        P.map (homOfLE (cechOpen_face_le U V (idx ∘ r.succAbove) s)).op
          (c (idx ∘ r.succAbove ∘ s.succAbove)))) = 0
  simp only [map_sum, map_zsmul, Finset.smul_sum]
  have hmc : ∀ (r : Fin (p + 3)) (s : Fin (p + 2)),
      (-1 : ℤ) ^ (r : ℕ) • (-1 : ℤ) ^ (s : ℕ) •
        P.map (homOfLE (cechOpen_face_le U V idx r)).op
          (P.map (homOfLE (cechOpen_face_le U V (idx ∘ r.succAbove) s)).op
            (c (idx ∘ r.succAbove ∘ s.succAbove))) =
      (-1 : ℤ) ^ ((r : ℕ) + (s : ℕ)) •
        P.map (homOfLE ((cechOpen_face_le U V idx r).trans
          (cechOpen_face_le U V (idx ∘ r.succAbove) s))).op
          (c (idx ∘ r.succAbove ∘ s.succAbove)) := fun r s => by
    rw [smul_smul, ← pow_add, ← AddCommGrpCat.comp_apply, ← Functor.map_comp, ← op_comp,
      homOfLE_comp]
  simp_rw [hmc]
  rw [← Finset.sum_product', Finset.univ_product_univ]
  let S' := Fin (p + 3) × Fin (p + 2)
  let tf : S' → P.obj (op (cechOpen U V idx)) := fun rs =>
    ((-1 : ℤ) ^ ((rs.1 : ℕ) + (rs.2 : ℕ))) •
      P.map (homOfLE ((cechOpen_face_le U V idx rs.1).trans
        (cechOpen_face_le U V (idx ∘ rs.1.succAbove) rs.2))).op
        (c (idx ∘ rs.1.succAbove ∘ rs.2.succAbove))
  change ∑ rs ∈ (Finset.univ : Finset S'), tf rs = 0
  let inv : S' → S' := fun ⟨r, s⟩ =>
    if h : (r : ℕ) ≤ (s : ℕ) then ⟨s.succ, ⟨r.1, lt_of_le_of_lt h s.2⟩⟩
    else ⟨s.castSucc, ⟨r.1 - 1, by omega⟩⟩
  refine Finset.sum_involution (fun rs _ => inv rs) ?_ ?_ (fun _ _ => Finset.mem_univ _) ?_
  · rintro ⟨r, s⟩ _; dsimp only [inv]; split_ifs with h
    · have hfn : idx ∘ s.succ.succAbove ∘ (⟨r.1, lt_of_le_of_lt h s.2⟩ : Fin (p + 2)).succAbove =
          idx ∘ r.succAbove ∘ s.succAbove := by
        exact congr_arg (idx ∘ ·) (succAbove_comp_lt h)
      have hval : ∀ {i₁ i₂ : Fin (p + 1) → Fin m} (hi : i₁ = i₂)
          (h₁ : cechOpen U V idx ≤ cechOpen U V i₁) (h₂ : cechOpen U V idx ≤ cechOpen U V i₂),
          P.map (homOfLE h₁).op (c i₁) = P.map (homOfLE h₂).op (c i₂) := by
        intro i₁ i₂ hi h₁ h₂; subst hi; rfl
      have hv1 := hval hfn ((cechOpen_face_le U V idx s.succ).trans
        (cechOpen_face_le U V (idx ∘ s.succ.succAbove) ⟨r.1, lt_of_le_of_lt h s.2⟩))
        ((cechOpen_face_le U V idx r).trans (cechOpen_face_le U V (idx ∘ r.succAbove) s))
      have hsgn : (-1 : ℤ) ^ ((s.succ : ℕ) + r.1) = -((-1 : ℤ) ^ (r.1 + s.1)) := by
        rw [show (s.succ : ℕ) + r.1 = (r.1 + s.1) + 1 by simp; omega, pow_succ]; ring
      dsimp only [tf]; rw [hv1, hsgn, neg_smul, add_neg_cancel]
    · have hfn : idx ∘ s.castSucc.succAbove ∘ (⟨r.1 - 1, by omega⟩ : Fin (p + 2)).succAbove =
          idx ∘ r.succAbove ∘ s.succAbove :=
        congr_arg (idx ∘ ·) (succAbove_comp_gt h)
      have hval : ∀ {i₁ i₂ : Fin (p + 1) → Fin m} (hi : i₁ = i₂)
          (h₁ : cechOpen U V idx ≤ cechOpen U V i₁) (h₂ : cechOpen U V idx ≤ cechOpen U V i₂),
          P.map (homOfLE h₁).op (c i₁) = P.map (homOfLE h₂).op (c i₂) := by
        intro i₁ i₂ hi h₁ h₂; subst hi; rfl
      have hv1 := hval hfn ((cechOpen_face_le U V idx s.castSucc).trans
        (cechOpen_face_le U V (idx ∘ s.castSucc.succAbove) ⟨r.1 - 1, by omega⟩))
        ((cechOpen_face_le U V idx r).trans (cechOpen_face_le U V (idx ∘ r.succAbove) s))
      have hsgn : (-1 : ℤ) ^ ((s.castSucc : ℕ) + (r.1 - 1)) = -((-1 : ℤ) ^ (r.1 + s.1)) := by
        change (-1 : ℤ) ^ (s.1 + (r.1 - 1)) = _
        rw [show r.1 + s.1 = (s.1 + (r.1 - 1)) + 1 by omega, pow_succ]; ring
      dsimp only [tf]; rw [hv1, hsgn, neg_smul, add_neg_cancel]
  · rintro ⟨r, s⟩ _ _ heq; dsimp only [inv] at heq; split_ifs at heq with h
    · have h1 := congr_arg (fun x : S' => (x.1 : ℕ)) heq; dsimp at h1; omega
    · have h1 := congr_arg (fun x : S' => (x.1 : ℕ)) heq; dsimp at h1; omega
  · rintro ⟨r, s⟩ _; dsimp only [inv]; split_ifs with h
    · dsimp only [inv]
      rw [dif_neg (show ¬ ((s.succ : ℕ) ≤ r.1) by simp; omega)]; ext <;> simp
    · dsimp only [inv]
      rw [dif_pos (show (s.castSucc : ℕ) ≤ r.1 - 1 by simp; omega)]; exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext rfl)

lemma cechDiff_nat {T : Type u} [TopologicalSpace T] {m : ℕ}
    {P Q : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u}} (φ : P ⟶ Q)
    (U : Opens T) (V : Fin m → Opens T) (p : ℕ)
    (c : ∀ idx : Fin (p + 1) → Fin m, P.obj (op (cechOpen U V idx)))
    (idx : Fin (p + 2) → Fin m) :
    φ.app _ (cechDiff P U V p c idx) =
      cechDiff Q U V p (fun i => φ.app _ (c i)) idx := by
  simp only [cechDiff, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun r _ => congr_arg _ ?_
  exact congr_arg (fun k => k (c (idx ∘ r.succAbove)))
    (φ.naturality (homOfLE (cechOpen_face_le U V idx r)).op)

/-- Every injective `G : AbSh T` has vanishing Čech cohomology in all positive degrees. -/
lemma injective_cech_exact {T : Type u} [TopologicalSpace T] {m : ℕ}
    (G : AbSh T) [Injective G] (U : Opens T) (V : Fin m → Opens T) (p : ℕ)
    (c : ∀ idx : Fin (p + 2) → Fin m, G.obj.obj (op (cechOpen U V idx)))
    (hc : cechDiff G.obj U V (p + 1) c = 0) :
    ∃ b : ∀ idx : Fin (p + 1) → Fin m, G.obj.obj (op (cechOpen U V idx)),
      cechDiff G.obj U V p b = c := by
  let J := Opens.grothendieckTopology T
  let CP : ∀ k : ℕ, (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{u} := fun k =>
    { obj := fun W => AddCommGrpCat.of
        ((Σ idx : Fin (k + 1) → Fin m, (W.unop ⟶ cechOpen U V idx)) →₀ ℤ)
      map := fun g => AddCommGrpCat.ofHom
        (Finsupp.lmapDomain ℤ ℤ fun q => ⟨q.1, g.unop ≫ q.2⟩).toAddMonoidHom
      map_id := fun W => by
        apply AddCommGrpCat.ext; intro z
        change Finsupp.mapDomain (fun q : Σ i : Fin (k + 1) → Fin m,
          (W.unop ⟶ cechOpen U V i) => (⟨q.1, (𝟙 W).unop ≫ q.2⟩ :
            Σ i : Fin (k + 1) → Fin m, (W.unop ⟶ cechOpen U V i))) z = z
        have hid : (fun q : Σ i : Fin (k + 1) → Fin m, (W.unop ⟶ cechOpen U V i) =>
            (⟨q.1, (𝟙 W).unop ≫ q.2⟩ : Σ i : Fin (k + 1) → Fin m, (W.unop ⟶ cechOpen U V i))) =
            id := by funext ⟨i, u⟩; simp
        rw [hid, Finsupp.mapDomain_id]
      map_comp := fun {X Y Z} f g => by
        apply AddCommGrpCat.ext; intro z
        change Finsupp.mapDomain (fun q : Σ i : Fin (k + 1) → Fin m,
          (X.unop ⟶ cechOpen U V i) => (⟨q.1, (f ≫ g).unop ≫ q.2⟩ :
            Σ i : Fin (k + 1) → Fin m, (Z.unop ⟶ cechOpen U V i))) z =
          Finsupp.mapDomain (fun q : Σ i : Fin (k + 1) → Fin m,
            (Y.unop ⟶ cechOpen U V i) => (⟨q.1, g.unop ≫ q.2⟩ :
              Σ i : Fin (k + 1) → Fin m, (Z.unop ⟶ cechOpen U V i)))
            (Finsupp.mapDomain (fun q : Σ i : Fin (k + 1) → Fin m,
              (X.unop ⟶ cechOpen U V i) => (⟨q.1, f.unop ≫ q.2⟩ :
                Σ i : Fin (k + 1) → Fin m, (Y.unop ⟶ cechOpen U V i))) z)
        induction z using Finsupp.induction_linear with
        | zero => simp
        | add a b iha ihb => simp only [Finsupp.mapDomain_add, iha, ihb]
        | single q n => simp only [Finsupp.mapDomain_single, unop_comp, Category.assoc] }
  let dP : ∀ k : ℕ, CP (k + 1) ⟶ CP k := fun k =>
    { app := fun W => AddCommGrpCat.ofHom
        (Finsupp.liftAddHom fun q : (Σ idx : Fin (k + 2) → Fin m, (W.unop ⟶ cechOpen U V idx)) =>
          { toFun := fun n => ∑ r : Fin (k + 2),
              ((-1 : ℤ) ^ (r : ℕ) * n) •
                Finsupp.single ⟨q.1 ∘ r.succAbove,
                  q.2 ≫ homOfLE (cechOpen_face_le U V q.1 r)⟩ (1 : ℤ)
            map_zero' := by simp
            map_add' := fun a b => by simp [mul_add, add_smul, Finset.sum_add_distrib] })
      naturality := fun X Y g => by
        let dom : ∀ A : (Opens T)ᵒᵖ, ∀ l : ℕ, Type u := fun A l =>
          Σ i : Fin (l + 1) → Fin m, (A.unop ⟶ cechOpen U V i)
        let dFn : ∀ A : (Opens T)ᵒᵖ, (dom A (k + 1) →₀ ℤ) →+ (dom A k →₀ ℤ) := fun A =>
          Finsupp.liftAddHom fun q : dom A (k + 1) =>
            { toFun := fun n => ∑ r : Fin (k + 2), ((-1 : ℤ) ^ (r : ℕ) * n) •
                Finsupp.single (⟨q.1 ∘ r.succAbove,
                  q.2 ≫ homOfLE (cechOpen_face_le U V q.1 r)⟩ : dom A k) (1 : ℤ)
              map_zero' := by simp
              map_add' := fun a b => by simp [mul_add, add_smul, Finset.sum_add_distrib] }
        let mFn : ∀ l : ℕ, dom X l → dom Y l := fun l q => ⟨q.1, g.unop ≫ q.2⟩
        apply AddCommGrpCat.ext; intro z
        change dFn Y (Finsupp.mapDomain (mFn (k + 1)) z) = Finsupp.mapDomain (mFn k) (dFn X z)
        induction z using Finsupp.induction_linear with
        | zero => simp
        | add a b iha ihb => simp only [Finsupp.mapDomain_add, map_add, iha, ihb]
        | single q n =>
          rcases q with ⟨idx, f⟩
          simp only [dFn, mFn, Finsupp.mapDomain_single, Finsupp.liftAddHom_apply_single,
            AddMonoidHom.coe_mk, ZeroHom.coe_mk]
          change _ = (Finsupp.lmapDomain ℤ ℤ (mFn k)) (∑ r : Fin (k + 2), _)
          rw [map_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          change _ = Finsupp.mapDomain (mFn k) _
          rw [Finsupp.smul_single, Finsupp.smul_single, Finsupp.mapDomain_single, Category.assoc] }
  have hexactP : ∀ (W : Opens T) (z : (CP (p + 1)).obj (op W)),
      (dP p).app (op W) z = 0 →
      ∃ y : (CP (p + 2)).obj (op W), (dP (p + 1)).app (op W) y = z := by
    intro W z hz
    by_cases hne : z = 0
    · exact ⟨0, by simp [hne]⟩
    · obtain ⟨⟨idx₀, f₀⟩, _⟩ := Finsupp.support_nonempty_iff.mpr hne
      let j₀ : Fin m := idx₀ 0
      have hj₀ : W ≤ V j₀ := (leOfHom f₀).trans (cechOpen_le_at U V idx₀ 0)
      have hconsLe : ∀ {l : ℕ} (idx : Fin l → Fin m), W ≤ cechOpen U V idx →
          W ≤ cechOpen U V (Fin.cons j₀ idx) := fun idx hw =>
        le_cechOpen (hw.trans (cechOpen_le_parent U V idx))
          (Fin.cases hj₀ fun b => hw.trans (cechOpen_le_at U V idx b))
      let hMap : ∀ l : ℕ, (CP l).obj (op W) →+ (CP (l + 1)).obj (op W) := fun l =>
        Finsupp.liftAddHom fun q =>
          { toFun := fun n =>
              Finsupp.single ⟨Fin.cons j₀ q.1, homOfLE (hconsLe q.1 (leOfHom q.2))⟩ n
            map_zero' := by simp
            map_add' := fun a b => by simp [Finsupp.single_add] }
      refine ⟨hMap (p + 1) z, ?_⟩
      have hhtpy : ∀ x : (CP (p + 1)).obj (op W),
          (dP (p + 1)).app (op W) (hMap (p + 1) x) + hMap p ((dP p).app (op W) x) = x := by
        intro x
        induction x using Finsupp.induction_linear with
        | zero => simp
        | add x₁ x₂ ih₁ ih₂ =>
          simp only [map_add]
          calc _ = ((dP (p + 1)).app (op W) (hMap (p + 1) x₁) + hMap p ((dP p).app (op W) x₁)) +
                   ((dP (p + 1)).app (op W) (hMap (p + 1) x₂) + hMap p ((dP p).app (op W) x₂)) :=
                by abel
            _ = x₁ + x₂ := by rw [ih₁, ih₂]
        | single q n =>
          rcases q with ⟨idx, f⟩
          have he0 : hMap (p + 1) (Finsupp.single ⟨idx, f⟩ n) =
              Finsupp.single (⟨Fin.cons j₀ idx, homOfLE (hconsLe idx (leOfHom f))⟩ :
                Σ i : Fin (p + 3) → Fin m, (W ⟶ cechOpen U V i)) n :=
            Finsupp.liftAddHom_apply_single _ _ n
          have he1 : (dP (p + 1)).app (op W) (hMap (p + 1) (Finsupp.single ⟨idx, f⟩ n)) =
              ∑ r : Fin (p + 3), ((-1 : ℤ) ^ (r : ℕ) * n) •
                Finsupp.single (⟨(Fin.cons j₀ idx) ∘ r.succAbove,
                  homOfLE (hconsLe idx (leOfHom f)) ≫
                    homOfLE (cechOpen_face_le U V (Fin.cons j₀ idx) r)⟩ :
                  Σ i : Fin (p + 2) → Fin m, (W ⟶ cechOpen U V i)) (1 : ℤ) := by
            rw [he0]; exact Finsupp.liftAddHom_apply_single _ _ n
          have he2 : (dP p).app (op W) (Finsupp.single ⟨idx, f⟩ n) =
              ∑ r : Fin (p + 2), ((-1 : ℤ) ^ (r : ℕ) * n) •
                Finsupp.single (⟨idx ∘ r.succAbove,
                  f ≫ homOfLE (cechOpen_face_le U V idx r)⟩ :
                  Σ i : Fin (p + 1) → Fin m, (W ⟶ cechOpen U V i)) (1 : ℤ) :=
            Finsupp.liftAddHom_apply_single _ _ n
          rw [he1, he2]
          rw [Fin.sum_univ_succ, map_sum]
          have h0 : ((-1 : ℤ) ^ ((0 : Fin (p + 3)) : ℕ) * n) •
              Finsupp.single (⟨(Fin.cons j₀ idx) ∘ (0 : Fin (p + 3)).succAbove,
                homOfLE (hconsLe idx (leOfHom f)) ≫
                  homOfLE (cechOpen_face_le U V (Fin.cons j₀ idx) 0)⟩ :
                Σ i : Fin (p + 2) → Fin m, (W ⟶ cechOpen U V i)) (1 : ℤ) =
              Finsupp.single ⟨idx, f⟩ n := by
            have hpair : (⟨(Fin.cons j₀ idx) ∘ (0 : Fin (p + 3)).succAbove,
                homOfLE (hconsLe idx (leOfHom f)) ≫
                  homOfLE (cechOpen_face_le U V (Fin.cons j₀ idx) 0)⟩ :
                Σ i : Fin (p + 2) → Fin m, (W ⟶ cechOpen U V i)) = ⟨idx, f⟩ :=
              Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _))
            rw [hpair]; simp [Finsupp.smul_single]
          have hcancel : (∑ r : Fin (p + 2),
              ((-1 : ℤ) ^ (r.succ : ℕ) * n) •
                Finsupp.single (⟨(Fin.cons j₀ idx) ∘ r.succ.succAbove,
                  homOfLE (hconsLe idx (leOfHom f)) ≫
                    homOfLE (cechOpen_face_le U V (Fin.cons j₀ idx) r.succ)⟩ :
                  Σ i : Fin (p + 2) → Fin m, (W ⟶ cechOpen U V i)) (1 : ℤ)) +
            (∑ r : Fin (p + 2),
              hMap p (((-1 : ℤ) ^ (r : ℕ) * n) •
                Finsupp.single ⟨idx ∘ r.succAbove,
                  f ≫ homOfLE (cechOpen_face_le U V idx r)⟩ (1 : ℤ))) = 0 := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_eq_zero fun r _ => ?_
            have hsig : ∀ {l : ℕ} {i₁ i₂ : Fin l → Fin m}, i₁ = i₂ →
                ∀ (g₁ : W ⟶ cechOpen U V i₁) (g₂ : W ⟶ cechOpen U V i₂),
                (⟨i₁, g₁⟩ : Σ i : Fin l → Fin m, (W ⟶ cechOpen U V i)) = ⟨i₂, g₂⟩ := by
              intro l i₁ i₂ hi g₁ g₂; subst hi; exact congr_arg _ (Subsingleton.elim _ _)
            have hfn : (Fin.cons j₀ idx) ∘ r.succ.succAbove = Fin.cons j₀ (idx ∘ r.succAbove) := by
              funext a; refine Fin.cases rfl (fun b => ?_) a
              exact congr_arg (@Fin.cons _ (fun _ => Fin m) j₀ idx)
                (Fin.succ_succAbove_succ r b)
            have hpair := hsig hfn
              (homOfLE (hconsLe idx (leOfHom f)) ≫
                homOfLE (cechOpen_face_le U V (Fin.cons j₀ idx) r.succ))
              (homOfLE (hconsLe (idx ∘ r.succAbove)
                (leOfHom (f ≫ homOfLE (cechOpen_face_le U V idx r)))))
            have hhm : hMap p (((-1 : ℤ) ^ (r : ℕ) * n) •
                Finsupp.single (⟨idx ∘ r.succAbove,
                  f ≫ homOfLE (cechOpen_face_le U V idx r)⟩ :
                  Σ i : Fin (p + 1) → Fin m, (W ⟶ cechOpen U V i)) (1 : ℤ)) =
                ((-1 : ℤ) ^ (r : ℕ) * n) •
                  Finsupp.single (⟨Fin.cons j₀ (idx ∘ r.succAbove),
                    homOfLE (hconsLe (idx ∘ r.succAbove)
                      (leOfHom (f ≫ homOfLE (cechOpen_face_le U V idx r))))⟩ :
                    Σ i : Fin (p + 2) → Fin m, (W ⟶ cechOpen U V i)) (1 : ℤ) := by
              rw [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.smul_single, smul_eq_mul,
                mul_one]
              exact Finsupp.liftAddHom_apply_single _ _ _
            rw [hpair, hhm, Fin.val_succ, pow_succ, mul_neg_one, neg_mul, neg_smul, neg_add_cancel]
          rw [h0, add_assoc, hcancel, add_zero]
      have := hhtpy z; rwa [hz, map_zero, add_zero] at this
  have hsigW : ∀ {W : (Opens T)ᵒᵖ} {l : ℕ} {i₁ i₂ : Fin l → Fin m}, i₁ = i₂ →
      ∀ (g₁ : W.unop ⟶ cechOpen U V i₁) (g₂ : W.unop ⟶ cechOpen U V i₂),
      (⟨i₁, g₁⟩ : Σ i : Fin l → Fin m, (W.unop ⟶ cechOpen U V i)) = ⟨i₂, g₂⟩ := by
    intro W l i₁ i₂ hi g₁ g₂; subst hi; exact congr_arg _ (Subsingleton.elim _ _)
  have hcomp0 : dP (p + 1) ≫ dP p = 0 := by
    ext1; ext1 W; apply AddCommGrpCat.ext; intro z
    change (dP p).app W ((dP (p + 1)).app W z) = 0
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add a b iha ihb => simp only [map_add, iha, ihb, add_zero]
    | single q n =>
    rcases q with ⟨idx, f⟩
    have hle : W.unop ≤ cechOpen U V idx := leOfHom f
    let S' := Fin (p + 3) × Fin (p + 2)
    let termF : S' → (CP p).obj W := fun rs =>
      ((-1 : ℤ) ^ ((rs.1 : ℕ) + (rs.2 : ℕ))) •
        Finsupp.single (⟨idx ∘ rs.1.succAbove ∘ rs.2.succAbove,
          homOfLE (hle.trans ((cechOpen_face_le U V idx rs.1).trans
            (cechOpen_face_le U V (idx ∘ rs.1.succAbove) rs.2)))⟩ :
          Σ i : Fin (p + 1) → Fin m, (W.unop ⟶ cechOpen U V i)) n
    have hsum : (dP p).app W ((dP (p + 1)).app W (Finsupp.single ⟨idx, f⟩ n)) =
        ∑ rs ∈ (Finset.univ : Finset S'), termF rs := by
      have hd1 : (dP (p + 1)).app W (Finsupp.single ⟨idx, f⟩ n) =
          ∑ r : Fin (p + 3), ((-1 : ℤ) ^ (r : ℕ) * n) •
            Finsupp.single (⟨idx ∘ r.succAbove,
              f ≫ homOfLE (cechOpen_face_le U V idx r)⟩ :
              Σ i : Fin (p + 2) → Fin m, (W.unop ⟶ cechOpen U V i)) (1 : ℤ) :=
        Finsupp.liftAddHom_apply_single _ _ n
      rw [hd1, map_sum, ← Finset.univ_product_univ, Finset.sum_product]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      have hd2 : (dP p).app W (Finsupp.single (⟨idx ∘ r.succAbove,
            f ≫ homOfLE (cechOpen_face_le U V idx r)⟩ :
            Σ i : Fin (p + 2) → Fin m, (W.unop ⟶ cechOpen U V i))
            ((-1 : ℤ) ^ (r : ℕ) * n)) =
          ∑ t : Fin (p + 2), ((-1 : ℤ) ^ (t : ℕ) * ((-1 : ℤ) ^ (r : ℕ) * n)) •
            Finsupp.single (⟨idx ∘ r.succAbove ∘ t.succAbove,
              (f ≫ homOfLE (cechOpen_face_le U V idx r)) ≫
                homOfLE (cechOpen_face_le U V (idx ∘ r.succAbove) t)⟩ :
              Σ i : Fin (p + 1) → Fin m, (W.unop ⟶ cechOpen U V i)) (1 : ℤ) :=
        Finsupp.liftAddHom_apply_single _ _ _
      rw [hd2]
      refine Finset.sum_congr rfl fun t _ => ?_
      dsimp [termF]
      rw [Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_one, pow_add]
      have hp0 : (⟨idx ∘ r.succAbove ∘ t.succAbove,
          (f ≫ homOfLE (cechOpen_face_le U V idx r)) ≫
            homOfLE (cechOpen_face_le U V (idx ∘ r.succAbove) t)⟩ :
          Σ i : Fin (p + 1) → Fin m, (W.unop ⟶ cechOpen U V i)) =
          ⟨idx ∘ r.succAbove ∘ t.succAbove,
            homOfLE ((leOfHom f).trans ((cechOpen_face_le U V idx r).trans
              (cechOpen_face_le U V (idx ∘ r.succAbove) t)))⟩ := hsigW rfl _ _
      rw [hp0]
      congr 1; ring
    change (dP p).app W ((dP (p + 1)).app W (Finsupp.single ⟨idx, f⟩ n)) = 0
    rw [hsum]
    let inv : S' → S' := fun ⟨r, s⟩ =>
      if h : (r : ℕ) ≤ (s : ℕ) then ⟨s.succ, ⟨r.1, lt_of_le_of_lt h s.2⟩⟩
      else ⟨s.castSucc, ⟨r.1 - 1, by omega⟩⟩
    refine Finset.sum_involution (fun rs _ => inv rs) ?_ ?_ (fun _ _ => Finset.mem_univ _) ?_
    · rintro ⟨r, s⟩ _; dsimp only [inv]; split_ifs with h
      · have hfn : idx ∘ s.succ.succAbove ∘
            (⟨r.1, lt_of_le_of_lt h s.2⟩ : Fin (p + 2)).succAbove =
            idx ∘ r.succAbove ∘ s.succAbove := by
          exact congr_arg (idx ∘ ·) (succAbove_comp_lt h)
        let r' : Fin (p + 2) := ⟨r.1, lt_of_le_of_lt h s.2⟩
        have hpair : (⟨idx ∘ s.succ.succAbove ∘ r'.succAbove,
            homOfLE (hle.trans ((cechOpen_face_le U V idx s.succ).trans
              (cechOpen_face_le U V (idx ∘ s.succ.succAbove) r')))⟩ :
              Σ i : Fin (p + 1) → Fin m, (W.unop ⟶ cechOpen U V i)) =
            ⟨idx ∘ r.succAbove ∘ s.succAbove,
              homOfLE (hle.trans ((cechOpen_face_le U V idx r).trans
                (cechOpen_face_le U V (idx ∘ r.succAbove) s)))⟩ :=
          hsigW hfn _ _
        have hsign : (-1 : ℤ) ^ ((s.succ : ℕ) + r.1) = -((-1 : ℤ) ^ (r.1 + s.1)) := by
          rw [show (s.succ : ℕ) + r.1 = (r.1 + s.1) + 1 by simp; omega, pow_succ]; ring
        dsimp only [termF]; rw [hpair, hsign, neg_smul, add_neg_cancel]
      · have hfn : idx ∘ s.castSucc.succAbove ∘ (⟨r.1 - 1, by omega⟩ : Fin (p + 2)).succAbove =
            idx ∘ r.succAbove ∘ s.succAbove :=
          congr_arg (idx ∘ ·) (succAbove_comp_gt h)
        let r' : Fin (p + 2) := ⟨r.1 - 1, by omega⟩
        have hpair : (⟨idx ∘ s.castSucc.succAbove ∘ r'.succAbove,
            homOfLE (hle.trans ((cechOpen_face_le U V idx s.castSucc).trans
              (cechOpen_face_le U V (idx ∘ s.castSucc.succAbove) r')))⟩ :
              Σ i : Fin (p + 1) → Fin m, (W.unop ⟶ cechOpen U V i)) =
            ⟨idx ∘ r.succAbove ∘ s.succAbove,
              homOfLE (hle.trans ((cechOpen_face_le U V idx r).trans
                (cechOpen_face_le U V (idx ∘ r.succAbove) s)))⟩ :=
          hsigW hfn _ _
        have hsign : (-1 : ℤ) ^ ((s.castSucc : ℕ) + (r.1 - 1)) = -((-1 : ℤ) ^ (r.1 + s.1)) := by
          change (-1 : ℤ) ^ (s.1 + (r.1 - 1)) = _
          rw [show r.1 + s.1 = (s.1 + (r.1 - 1)) + 1 by omega, pow_succ]; ring
        dsimp only [termF]; rw [hpair, hsign, neg_smul, add_neg_cancel]
    · rintro ⟨r, s⟩ _ _ heq; dsimp only [inv] at heq; split_ifs at heq with h
      · have h1 := congr_arg (fun x : S' => (x.1 : ℕ)) heq; dsimp at h1; omega
      · have h1 := congr_arg (fun x : S' => (x.1 : ℕ)) heq; dsimp at h1; omega
    · rintro ⟨r, s⟩ _; dsimp only [inv]; split_ifs with h
      · have hneg : ¬ ((s.succ : ℕ) ≤ r.1) := by change ¬ (s.1 + 1 ≤ r.1); omega
        dsimp only [inv]
        exact (dif_neg hneg).trans (Prod.ext (Fin.ext rfl) (Fin.ext rfl))
      · have hpos : (s.castSucc : ℕ) ≤ r.1 - 1 := by change s.1 ≤ r.1 - 1; omega
        dsimp only [inv]
        exact (dif_pos hpos).trans (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext rfl))
  -- Factor `dP p` through `imP := cokernel (dP (p + 1))`: `μP : imP ⟶ CP p` is `Mono`!
  let imP := cokernel (dP (p + 1))
  let μP : imP ⟶ CP p := cokernel.desc (dP (p + 1)) (dP p) hcomp0
  have hmonoμP : Mono μP := by
    have : ∀ W, Mono (μP.app W) := fun W => by
      let SCW : ShortComplex AddCommGrpCat.{u} :=
        ShortComplex.mk ((dP (p + 1)).app W) ((dP p).app W)
          (by simpa using congr_arg (fun k => k.app W) hcomp0)
      have hSCW : SCW.Exact := (ShortComplex.ab_exact_iff SCW).mpr (hexactP W.unop)
      have hmono_desc : Mono (cokernel.desc SCW.f SCW.g SCW.zero) := hSCW.mono_cokernelDesc
      let eIso : cokernel SCW.f ≅ imP.obj W :=
        (PreservesCokernel.iso ((evaluation _ _).obj W) (dP (p + 1))).symm
      have hfac : cokernelComparison (dP (p + 1)) ((evaluation _ _).obj W) ≫ μP.app W =
          cokernel.desc SCW.f SCW.g SCW.zero := by
        apply coequalizer.hom_ext
        have hπ := π_comp_cokernelComparison (dP (p + 1)) ((evaluation _ _).obj W)
        exact ((Category.assoc _ _ _).symm.trans (congr_arg (· ≫ μP.app W) hπ)).trans
          ((congr_arg (fun k => k.app W) (cokernel.π_desc (dP (p + 1)) (dP p) hcomp0)).trans
            (cokernel.π_desc SCW.f SCW.g SCW.zero).symm)
      have : IsIso (cokernelComparison (dP (p + 1)) ((evaluation _ _).obj W)) := inferInstance
      have hfac' : inv (cokernelComparison (dP (p + 1)) ((evaluation _ _).obj W)) ≫
          cokernel.desc SCW.f SCW.g SCW.zero = μP.app W := by
        rw [← hfac, IsIso.inv_hom_id_assoc]
      rw [← hfac']; exact mono_comp _ _
    exact NatTrans.mono_of_mono_app μP
  let adj := sheafificationAdjunction J AddCommGrpCat.{u}
  let αP : CP (p + 1) ⟶ G.obj :=
    { app := fun W => AddCommGrpCat.ofHom (Finsupp.liftAddHom fun q =>
        { toFun := fun n => n • G.obj.map q.2.op (c q.1)
          map_zero' := by simp
          map_add' := fun a b => by simp [add_smul] })
      naturality := fun X Y g => by
        let dom : ∀ A : (Opens T)ᵒᵖ, Type u := fun A =>
          Σ i : Fin (p + 2) → Fin m, (A.unop ⟶ cechOpen U V i)
        let aFn : ∀ A : (Opens T)ᵒᵖ, (dom A →₀ ℤ) →+ G.obj.obj A := fun A =>
          Finsupp.liftAddHom fun q : dom A =>
            { toFun := fun n => n • G.obj.map q.2.op (c q.1)
              map_zero' := by simp
              map_add' := fun a b => by simp [add_smul] }
        let mFn : dom X → dom Y := fun q => ⟨q.1, g.unop ≫ q.2⟩
        apply AddCommGrpCat.ext; intro z
        change aFn Y (Finsupp.mapDomain mFn z) = G.obj.map g (aFn X z)
        induction z using Finsupp.induction_linear with
        | zero => simp
        | add a b iha ihb => simp only [Finsupp.mapDomain_add, map_add, iha, ihb]
        | single q n =>
          rcases q with ⟨idx, f⟩
          simp only [aFn, mFn, Finsupp.mapDomain_single, Finsupp.liftAddHom_apply_single,
            AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_zsmul, op_comp, Functor.map_comp]
          rfl }
  have hα0 : dP (p + 1) ≫ αP = 0 := by
    ext1; ext1 W; apply AddCommGrpCat.ext; intro z
    change αP.app W ((dP (p + 1)).app W z) = 0
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add a b iha ihb => simp only [map_add, iha, ihb, add_zero]
    | single q n =>
      rcases q with ⟨idx, f⟩
      have hd1 : (dP (p + 1)).app W (Finsupp.single ⟨idx, f⟩ n) =
          ∑ r : Fin (p + 3), ((-1 : ℤ) ^ (r : ℕ) * n) •
            Finsupp.single (⟨idx ∘ r.succAbove,
              f ≫ homOfLE (cechOpen_face_le U V idx r)⟩ :
              Σ i : Fin (p + 2) → Fin m, (W.unop ⟶ cechOpen U V i)) (1 : ℤ) :=
        Finsupp.liftAddHom_apply_single _ _ n
      rw [hd1, map_sum]
      have hmap : n • G.obj.map f.op (cechDiff G.obj U V (p + 1) c idx) = 0 := by
        rw [congr_fun hc idx, Pi.zero_apply, map_zero, smul_zero]
      rw [← hmap]; dsimp [cechDiff]
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      have ha1 : αP.app W (Finsupp.single (⟨idx ∘ r.succAbove,
            f ≫ homOfLE (cechOpen_face_le U V idx r)⟩ :
            Σ i : Fin (p + 2) → Fin m, (W.unop ⟶ cechOpen U V i))
            ((-1 : ℤ) ^ (r : ℕ) * n)) =
          ((-1 : ℤ) ^ (r : ℕ) * n) •
            G.obj.map (f ≫ homOfLE (cechOpen_face_le U V idx r)).op (c (idx ∘ r.succAbove)) :=
        Finsupp.liftAddHom_apply_single _ _ _
      rw [ha1, map_zsmul, smul_smul, mul_comm n, op_comp, Functor.map_comp]; rfl
  let γP : imP ⟶ G.obj := cokernel.desc (dP (p + 1)) αP hα0
  let μS := (presheafToSheaf J AddCommGrpCat.{u}).map μP
  have : Mono μS := Functor.map_mono (presheafToSheaf J AddCommGrpCat.{u}) μP
  let γS := (adj.homEquiv imP G).symm γP
  let βS := Injective.factorThru γS μS
  let βP := (adj.homEquiv (CP p) G) βS
  have hfacP : dP p ≫ βP = αP := by
    have h1 : μP ≫ βP = γP := by
      have h0 := congr_arg (adj.homEquiv imP G) (Injective.comp_factorThru γS μS)
      rw [Adjunction.homEquiv_naturality_left, Equiv.apply_symm_apply] at h0
      exact h0
    calc dP p ≫ βP = (cokernel.π (dP (p + 1)) ≫ μP) ≫ βP := by rw [cokernel.π_desc]
      _ = cokernel.π (dP (p + 1)) ≫ γP := by rw [Category.assoc, h1]
      _ = αP := cokernel.π_desc _ _ _
  refine ⟨fun idx => βP.app (op (cechOpen U V idx)) (Finsupp.single ⟨idx, 𝟙 _⟩ 1), ?_⟩
  ext idx
  have hev := congr_arg (fun k => k.app (op (cechOpen U V idx)) (Finsupp.single ⟨idx, 𝟙 _⟩ 1)) hfacP
  have hlhs : (dP p ≫ βP).app (op (cechOpen U V idx)) (Finsupp.single ⟨idx, 𝟙 _⟩ 1) =
      cechDiff G.obj U V p
        (fun i => βP.app (op (cechOpen U V i)) (Finsupp.single ⟨i, 𝟙 _⟩ 1)) idx := by
    change βP.app (op (cechOpen U V idx))
      ((dP p).app (op (cechOpen U V idx)) (Finsupp.single ⟨idx, 𝟙 _⟩ 1)) = _
    have hd1 : (dP p).app (op (cechOpen U V idx)) (Finsupp.single ⟨idx, 𝟙 _⟩ 1) =
        ∑ r : Fin (p + 2), ((-1 : ℤ) ^ (r : ℕ) * 1) •
          Finsupp.single (⟨idx ∘ r.succAbove,
            𝟙 (cechOpen U V idx) ≫ homOfLE (cechOpen_face_le U V idx r)⟩ :
            Σ i : Fin (p + 1) → Fin m, (cechOpen U V idx ⟶ cechOpen U V i)) (1 : ℤ) :=
      Finsupp.liftAddHom_apply_single _ _ 1
    rw [hd1, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_one, map_zsmul]; congr 1
    let q0 : Σ i : Fin (p + 1) → Fin m,
        (cechOpen U V (idx ∘ r.succAbove) ⟶ cechOpen U V i) := ⟨idx ∘ r.succAbove, 𝟙 _⟩
    have hnat : βP.app (op (cechOpen U V idx))
        ((CP p).map (homOfLE (cechOpen_face_le U V idx r)).op (Finsupp.single q0 (1 : ℤ))) =
        G.obj.map (homOfLE (cechOpen_face_le U V idx r)).op
          (βP.app (op (cechOpen U V (idx ∘ r.succAbove))) (Finsupp.single q0 (1 : ℤ))) :=
      congr_arg (fun k => k (Finsupp.single q0 (1 : ℤ)))
        (βP.naturality (homOfLE (cechOpen_face_le U V idx r)).op)
    rw [← hnat]; congr 1
    have hmd : (CP p).map (homOfLE (cechOpen_face_le U V idx r)).op (Finsupp.single q0 (1 : ℤ)) =
        Finsupp.single (⟨idx ∘ r.succAbove,
          homOfLE (cechOpen_face_le U V idx r) ≫ 𝟙 _⟩ :
          Σ i : Fin (p + 1) → Fin m, (cechOpen U V idx ⟶ cechOpen U V i)) (1 : ℤ) :=
      Finsupp.mapDomain_single
    rw [hmd, Category.id_comp, Category.comp_id]
  have hrhs : αP.app (op (cechOpen U V idx)) (Finsupp.single ⟨idx, 𝟙 _⟩ 1) = c idx := by
    have ha1 : αP.app (op (cechOpen U V idx)) (Finsupp.single ⟨idx, 𝟙 _⟩ 1) =
        (1 : ℤ) • G.obj.map (𝟙 (cechOpen U V idx)).op (c idx) :=
      Finsupp.liftAddHom_apply_single _ _ 1
    rw [ha1, one_zsmul, op_id, G.obj.map_id]; rfl
  exact hlhs.symm.trans (hev.trans hrhs)

/-- Dimension shifting for `openH` along `0 → F → G → Q → 0` with `G` injective. -/
lemma openH_dim_shift {T : Type u} [TopologicalSpace T]
    {S : ShortComplex (AbSh T)} (hS : S.ShortExact) [Injective S.X₂] (U : Opens T) :
    (Function.Surjective (S.g.hom.app (op U)) → IsZero (openH S.X₁ U 1)) ∧
    (∀ p : ℕ, IsZero (openH S.X₃ U (p + 1)) → IsZero (openH S.X₁ U (p + 2))) := by
  let IQ := InjectiveResolution.of S.X₃
  let ι0 : S.X₃ ⟶ IQ.cocomplex.X 0 := IQ.ι.f 0
  have hι0_mono : Mono ι0 := inferInstanceAs (Mono (IQ.ι.f 0))
  have hι0_d : ι0 ≫ IQ.cocomplex.d 0 1 = 0 := IQ.ι_f_zero_comp_complex_d
  have hfg0 : S.f ≫ (S.g ≫ ι0) = 0 := by rw [← Category.assoc, S.zero, zero_comp]
  have hgd0 : (S.g ≫ ι0) ≫ IQ.cocomplex.d 0 1 = 0 := by rw [Category.assoc, hι0_d, comp_zero]
  let C : CochainComplex (AbSh T) ℕ :=
    { X := fun n => match n with | 0 => S.X₂ | n + 1 => IQ.cocomplex.X n
      d := fun i j =>
        match i, j with
        | 0, 1 => S.g ≫ ι0
        | i + 1, j + 1 => IQ.cocomplex.d i j
        | _, _ => 0
      shape := fun i j hij => by
        cases i with
        | zero =>
          cases j with
          | zero => rfl
          | succ j => cases j with | zero => simp at hij | succ j => rfl
        | succ i =>
          cases j with
          | zero => rfl
          | succ j => exact IQ.cocomplex.shape i j (by simp at hij ⊢; omega)
      d_comp_d' := fun i j k hij hjk => by
        cases i with
        | zero =>
          obtain rfl : j = 1 := by simp at hij; omega
          obtain rfl : k = 2 := by simp at hjk; omega
          exact hgd0
        | succ i =>
          obtain rfl : j = i + 2 := by simp at hij; omega
          obtain rfl : k = i + 3 := by simp at hjk; omega
          exact IQ.cocomplex.d_comp_d i (i + 1) (i + 2) }
  let ιC : (CochainComplex.single₀ (AbSh T)).obj S.X₁ ⟶ C :=
    { f := fun n => match n with | 0 => S.f | _ + 1 => 0
      comm' := fun i j hij => by
        cases i with
        | zero =>
          obtain rfl : j = 1 := by simp at hij; omega
          exact hfg0
        | succ i => simp }
  have hEx0 : (ShortComplex.mk S.f (S.g ≫ ι0) hfg0).Exact := by
    have : Mono S.f := hS.mono_f
    exact ShortComplex.exact_of_f_is_kernel _
      (KernelFork.IsLimit.ofι S.f hfg0
        (fun {_} u hu => hS.exact.lift u
          (by rw [← Category.assoc] at hu; exact (cancel_mono ι0).mp (by simpa using hu)))
        (fun {_} u _ => hS.exact.lift_f u _)
        (fun {_} _ _ m hm => (cancel_mono S.f).mp (by rw [hm, hS.exact.lift_f])))
  have hEx1 : (ShortComplex.mk (S.g ≫ ι0) (IQ.cocomplex.d 0 1) hgd0).Exact := by
    have : Epi S.g := hS.epi_g
    have h0' : (ShortComplex.mk ι0 (IQ.cocomplex.d 0 1) hι0_d).Exact :=
      InjectiveResolution.exact₀ IQ
    let φ : ShortComplex.mk (S.g ≫ ι0) (IQ.cocomplex.d 0 1) hgd0 ⟶
        ShortComplex.mk ι0 (IQ.cocomplex.d 0 1) hι0_d :=
      { τ₁ := S.g, τ₂ := 𝟙 _, τ₃ := 𝟙 _,
        comm₁₂ := (Category.comp_id _).symm,
        comm₂₃ := (Category.id_comp _).trans (Category.comp_id _).symm }
    have : Epi φ.τ₁ := hS.epi_g
    have : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
    have : Mono φ.τ₃ := inferInstanceAs (Mono (𝟙 _))
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr h0'
  let IC : InjectiveResolution S.X₁ :=
    { cocomplex := C
      ι := ιC
      injective := fun n => by cases n <;> (dsimp [C]; infer_instance)
      quasiIso := ⟨fun n => by
        cases n with
        | zero =>
          rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
          · have : Mono S.f := hS.mono_f
            refine (ShortComplex.exact_and_mono_f_iff_of_iso ?_).mpr ⟨hEx0, inferInstance⟩
            exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
              (by change 𝟙 _ ≫ S.f = S.f ≫ 𝟙 _; simp)
              (by change 𝟙 _ ≫ (S.g ≫ ι0) = (S.g ≫ ι0) ≫ 𝟙 _; simp)
          all_goals rfl
        | succ n =>
          rw [quasiIsoAt_iff_exactAt ιC (n + 1) (CochainComplex.exactAt_succ_single_obj _ _),
            HomologicalComplex.exactAt_iff' C n (n + 1) (n + 2) (by simp) (by simp)]
          cases n with
          | zero =>
            refine ShortComplex.exact_of_iso ?_ hEx1
            exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
              ((Category.id_comp _).trans (Category.comp_id _).symm)
              ((Category.id_comp _).trans (Category.comp_id _).symm)
          | succ n =>
            refine ShortComplex.exact_of_iso ?_ (IQ.exact_succ n)
            exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
              ((Category.id_comp _).trans (Category.comp_id _).symm)
              ((Category.id_comp _).trans (Category.comp_id _).symm)⟩ }
  refine ⟨fun hsurj => ?_, fun p hp => ?_⟩
  · rw [isZero_openH_iff IC U 1]
    intro x hx
    obtain ⟨q, hq⟩ := (evalCpx_zero_exact IQ U).2 x hx
    obtain ⟨g, hg⟩ := hsurj q
    refine ⟨g, ?_⟩
    change (IQ.ι.f 0).hom.app (op U) (S.g.hom.app (op U) g) = x
    rw [hg, hq]
  · rw [isZero_openH_iff IC U (p + 2)]
    exact (isZero_openH_iff IQ U (p + 1)).mp hp

/-- Relative Cartan criterion on a family `ℬ : Set (Opens T)` of compact opens closed under `⊓`
that forms a local neighborhood basis inside every `U ∈ ℬ`. -/
def HasVanishingCech {T : Type u} [TopologicalSpace T] (ℬ : Set (Opens T)) (F : AbSh T) : Prop :=
  ∀ U ∈ ℬ, ∀ (m : ℕ) (V : Fin m → Opens T),
    (∀ j, V j ∈ ℬ) → iSup V = U → ∀ (p : ℕ)
    (c : ∀ idx : Fin (p + 2) → Fin m, F.obj.obj (op (cechOpen U V idx))),
    cechDiff F.obj U V (p + 1) c = 0 →
    ∃ b : ∀ idx : Fin (p + 1) → Fin m, F.obj.obj (op (cechOpen U V idx)),
      cechDiff F.obj U V p b = c

lemma cechOpen_mem_of_closed {T : Type u} [TopologicalSpace T] {ℬ : Set (Opens T)}
    (hinter : ∀ {A B}, A ∈ ℬ → B ∈ ℬ → A ⊓ B ∈ ℬ)
    {U : Opens T} (hU : U ∈ ℬ) {m k : ℕ} {V : Fin m → Opens T} (hV : ∀ j, V j ∈ ℬ)
    (idx : Fin k → Fin m) : cechOpen U V idx ∈ ℬ := by
  dsimp [cechOpen]
  induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
  | empty => exact hU
  | @insert a s ha ih => rw [Finset.fold_insert ha]; exact hinter (hV (idx a)) ih

private lemma cartan_surj_step {T : Type u} [TopologicalSpace T] {ℬ : Set (Opens T)}
    (hnbhd : ∀ {U W₀ : Opens T} {x : T}, U ∈ ℬ → W₀ ≤ U → x ∈ W₀ →
      ∃ W ∈ ℬ, x ∈ W ∧ W ≤ W₀)
    (hqc : ∀ U ∈ ℬ, IsCompact (U : Set T))
    {S : ShortComplex (AbSh T)} (hS : S.ShortExact)
    (hF : HasVanishingCech ℬ S.X₁) {U : Opens T} (hU : U ∈ ℬ) :
    Function.Surjective (S.g.hom.app (op U)) := by
  intro q
  have : Epi S.g := hS.epi_g
  have : Mono S.f := hS.mono_f
  have : Sheaf.IsLocallySurjective S.g :=
    (Sheaf.isLocallySurjective_iff_epi' (φ := S.g)).mpr inferInstance
  have hloc : ∀ x : U, ∃ (W : Opens T) (hWU : W ≤ U), W ∈ ℬ ∧ x.1 ∈ W ∧
      ∃ g : S.X₂.obj.obj (op W), S.g.hom.app (op W) g = S.X₃.obj.map (homOfLE hWU).op q := by
    intro x
    have hmem := Presheaf.imageSieve_mem (Opens.grothendieckTopology T) S.g.hom q
    obtain ⟨W₀, fW₀, ⟨g₀, hg₀⟩, hxW₀⟩ := hmem x.1 x.2
    obtain ⟨W, hWℬ, hxW, hWW₀⟩ := hnbhd hU (leOfHom fW₀) hxW₀
    refine ⟨W, hWW₀.trans (leOfHom fW₀), hWℬ, hxW, S.X₂.obj.map (homOfLE hWW₀).op g₀, ?_⟩
    have hn' : S.g.hom.app (op W) (S.X₂.obj.map (homOfLE hWW₀).op g₀) =
        S.X₃.obj.map (homOfLE hWW₀).op (S.g.hom.app (op W₀) g₀) :=
      congr_arg (fun k => k g₀) (S.g.hom.naturality (homOfLE hWW₀).op)
    rw [hn', hg₀, ← AddCommGrpCat.comp_apply, ← Functor.map_comp, ← op_comp]; rfl
  choose Wx hWU hWℬ hxW gx hgx using hloc
  obtain ⟨fin, hcov⟩ := (hqc U hU).elim_finite_subcover
    (fun x : U => (Wx x : Set T)) (fun x => (Wx x).2)
    (fun y hy => Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hxW ⟨y, hy⟩⟩)
  let e := fin.equivFin
  let V : Fin fin.card → Opens T := fun j => Wx (e.symm j).1
  have hVU : iSup V = U := le_antisymm (iSup_le fun j => hWU _) fun y hy => by
    obtain ⟨x, hxf, hyx⟩ := Set.mem_iUnion₂.mp (hcov hy)
    exact Opens.mem_iSup.mpr ⟨e ⟨x, hxf⟩, by simpa [V] using hyx⟩
  let gj : ∀ j, S.X₂.obj.obj (op (V j)) := fun j => gx (e.symm j).1
  let g0 : ∀ i : Fin 1 → Fin fin.card, S.X₂.obj.obj (op (cechOpen U V i)) := fun i =>
    S.X₂.obj.map (homOfLE (cechOpen_le_at U V i 0)).op (gj (i 0))
  have hcd : ∀ idx : Fin 2 → Fin fin.card,
      ∃ a : S.X₁.obj.obj (op (cechOpen U V idx)),
        S.f.hom.app _ a = cechDiff S.X₂.obj U V 0 g0 idx := by
    intro idx
    refine (evalSh_left_exact hS.exact _).2 _ ?_
    rw [cechDiff_nat S.g.hom]
    have hq0 : ∀ i : Fin 1 → Fin fin.card,
        S.g.hom.app _ (g0 i) = S.X₃.obj.map (homOfLE (cechOpen_le_parent U V i)).op q := by
      intro i
      have hn : S.g.hom.app _ (g0 i) =
          S.X₃.obj.map (homOfLE (cechOpen_le_at U V i 0)).op (S.g.hom.app _ (gj (i 0))) :=
        congr_arg (fun k => k (gj (i 0)))
          (S.g.hom.naturality (homOfLE (cechOpen_le_at U V i 0)).op)
      rw [hn, hgx, ← AddCommGrpCat.comp_apply, ← Functor.map_comp, ← op_comp]; rfl
    change (∑ r : Fin 2, (-1 : ℤ) ^ (r : ℕ) •
      S.X₃.obj.map (homOfLE (cechOpen_face_le U V idx r)).op
        (S.g.hom.app _ (g0 (idx ∘ r.succAbove)))) = 0
    simp_rw [hq0]
    have hmc : ∀ r : Fin 2, S.X₃.obj.map (homOfLE (cechOpen_face_le U V idx r)).op
        (S.X₃.obj.map (homOfLE (cechOpen_le_parent U V (idx ∘ r.succAbove))).op q) =
        S.X₃.obj.map (homOfLE (cechOpen_le_parent U V idx)).op q := fun r => by
      rw [← AddCommGrpCat.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]
    simp_rw [hmc]; rw [Fin.sum_univ_two]; simp
  choose c hc using hcd
  have hcc : cechDiff S.X₁.obj U V 1 c = 0 := by
    ext idx
    refine (evalSh_left_exact hS.exact (cechOpen U V idx)).1 ?_
    rw [Pi.zero_apply, map_zero, cechDiff_nat S.f.hom]
    have heq : (fun i => S.f.hom.app (op (cechOpen U V i)) (c i)) =
        cechDiff S.X₂.obj U V 0 g0 := funext fun i => hc i
    rw [heq]; exact congr_fun (cechDiff_comp_zero S.X₂.obj U V 0 g0) idx
  obtain ⟨b, hb⟩ := hF U hU fin.card V (fun j => hWℬ _) hVU 0 c hcc
  let bRes : ∀ j : Fin fin.card, S.X₁.obj.obj (op (V j)) := fun j =>
    S.X₁.obj.map (homOfLE (le_cechOpen (hVU ▸ le_iSup V j) fun _ => le_rfl)).op (b fun _ => j)
  let gj' : ∀ j, S.X₂.obj.obj (op (V j)) := fun j => gj j - S.f.hom.app (op (V j)) (bRes j)
  have hcp : ∀ i j, S.X₂.obj.map (homOfLE (inf_le_left : V i ⊓ V j ≤ V i)).op (gj' i) =
      S.X₂.obj.map (homOfLE (inf_le_right : V i ⊓ V j ≤ V j)).op (gj' j) := by
    intro i j
    let idx : Fin 2 → Fin fin.card := ![i, j]
    have hle : V i ⊓ V j ≤ cechOpen U V idx :=
      le_cechOpen (inf_le_left.trans (hVU ▸ le_iSup V i))
        fun a => by fin_cases a; exact inf_le_left; exact inf_le_right
    have hbi : cechDiff S.X₂.obj U V 0 (fun l => S.f.hom.app _ (b l)) idx =
        cechDiff S.X₂.obj U V 0 g0 idx := by
      rw [← cechDiff_nat S.f.hom, congr_fun hb idx, hc idx]
    have hmap := congr_arg (S.X₂.obj.map (homOfLE hle).op) hbi
    have hexp : ∀ u : ∀ l : Fin 1 → Fin fin.card, S.X₂.obj.obj (op (cechOpen U V l)),
        S.X₂.obj.map (homOfLE hle).op (cechDiff S.X₂.obj U V 0 u idx) =
          S.X₂.obj.map (homOfLE (hle.trans (cechOpen_face_le U V idx 0))).op
            (u (idx ∘ (0 : Fin 2).succAbove)) -
          S.X₂.obj.map (homOfLE (hle.trans (cechOpen_face_le U V idx 1))).op
            (u (idx ∘ (1 : Fin 2).succAbove)) := fun u => by
      change S.X₂.obj.map (homOfLE hle).op (∑ r : Fin 2, _) = _
      rw [Fin.sum_univ_two, map_add]
      simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_smul,
        map_neg, ← AddCommGrpCat.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp,
        sub_eq_add_neg]
    rw [hexp, hexp] at hmap
    have hbf : ∀ {i₀ : Fin 1 → Fin fin.card} (l : Fin fin.card) (hl : i₀ = fun _ => l)
        (hle' : V i ⊓ V j ≤ cechOpen U V i₀) (hvl : V i ⊓ V j ≤ V l),
        S.X₂.obj.map (homOfLE hle').op (S.f.hom.app _ (b i₀)) =
        S.X₂.obj.map (homOfLE hvl).op (S.f.hom.app (op (V l)) (bRes l)) := by
      intro i₀ l hl hle' hvl; subst hl
      have n1 : S.X₂.obj.map (homOfLE hle').op (S.f.hom.app _ (b fun _ => l)) =
          S.f.hom.app (op (V i ⊓ V j)) (S.X₁.obj.map (homOfLE hle').op (b fun _ => l)) :=
        congr_arg (fun k => k (b fun _ => l)) (S.f.hom.naturality (homOfLE hle').op).symm
      have n2 : S.X₂.obj.map (homOfLE hvl).op (S.f.hom.app (op (V l)) (bRes l)) =
          S.f.hom.app (op (V i ⊓ V j)) (S.X₁.obj.map (homOfLE hvl).op (bRes l)) :=
        congr_arg (fun k => k (bRes l)) (S.f.hom.naturality (homOfLE hvl).op).symm
      rw [n1, n2]; congr 1
      dsimp only [bRes]; rw [← AddCommGrpCat.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]
    have hgf : ∀ {l₀ l : Fin fin.card} (hl : l₀ = l) (hv0 : V i ⊓ V j ≤ V l₀)
        (hvl : V i ⊓ V j ≤ V l),
        S.X₂.obj.map (homOfLE hv0).op (gj l₀) = S.X₂.obj.map (homOfLE hvl).op (gj l) := by
      intro l₀ l hl hv0 hvl; subst hl; rfl
    have hgf' : ∀ (r : Fin 2) (l : Fin fin.card) (hl : idx (r.succAbove 0) = l)
        (hvl : V i ⊓ V j ≤ V l),
        S.X₂.obj.map (homOfLE (hle.trans (cechOpen_face_le U V idx r))).op
          (g0 (idx ∘ r.succAbove)) =
        S.X₂.obj.map (homOfLE hvl).op (gj l) := by
      intro r l hl hvl; dsimp only [g0]
      rw [← AddCommGrpCat.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]
      exact hgf hl _ hvl
    rw [hbf j (by ext a; fin_cases a; rfl) _ inf_le_right,
      hbf i (by ext a; fin_cases a; rfl) _ inf_le_left,
      hgf' 0 j rfl inf_le_right, hgf' 1 i rfl inf_le_left] at hmap
    simp only [gj', map_sub]
    exact eq_of_sub_eq_zero (by
      have hsub0 := sub_eq_zero.mpr hmap
      calc _ = (S.X₂.obj.map (homOfLE inf_le_right).op (S.f.hom.app _ (bRes j)) -
                S.X₂.obj.map (homOfLE inf_le_left).op (S.f.hom.app _ (bRes i))) -
               (S.X₂.obj.map (homOfLE inf_le_right).op (gj j) -
                S.X₂.obj.map (homOfLE inf_le_left).op (gj i)) := by abel
        _ = 0 := hsub0)
  obtain ⟨g, hg⟩ := sheaf_fin_glue S.X₂ V U hVU gj' hcp
  refine ⟨g, sheaf_section_ext S.X₃ _ _ fun x hx => ?_⟩
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (show x ∈ iSup V from hVU.symm ▸ hx)
  refine ⟨V j, hVU ▸ le_iSup V j, hj, ?_⟩
  have hn : S.X₃.obj.map (homOfLE (hVU ▸ le_iSup V j)).op (S.g.hom.app (op U) g) =
      S.g.hom.app (op (V j)) (S.X₂.obj.map (homOfLE (hVU ▸ le_iSup V j)).op g) :=
    congr_arg (fun k => k g) (S.g.hom.naturality (homOfLE (hVU ▸ le_iSup V j)).op).symm
  rw [hn, hg j]; dsimp only [gj']; rw [map_sub]
  have h0 : S.g.hom.app (op (V j)) (S.f.hom.app (op (V j)) (bRes j)) = 0 :=
    congr_arg (fun k : S.X₁ ⟶ S.X₃ => k.hom.app (op (V j)) (bRes j)) S.zero
  rw [h0, sub_zero]; exact hgx (e.symm j).1

lemma cartan_criterion {T : Type u} [TopologicalSpace T] {ℬ : Set (Opens T)}
    (hnbhd : ∀ {U W₀ : Opens T} {x : T}, U ∈ ℬ → W₀ ≤ U → x ∈ W₀ →
      ∃ W ∈ ℬ, x ∈ W ∧ W ≤ W₀)
    (hqc : ∀ U ∈ ℬ, IsCompact (U : Set T))
    (hinter : ∀ {A B}, A ∈ ℬ → B ∈ ℬ → A ⊓ B ∈ ℬ) :
    ∀ (n : ℕ) (F : AbSh T), HasVanishingCech ℬ F →
      ∀ U ∈ ℬ, IsZero (openH F U (n + 1)) := by
  intro n
  induction n with
  | zero =>
    intro F hF U hU
    let ι : F ⟶ Injective.under F := Injective.ι F
    let S : ShortComplex (AbSh T) := ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_cokernel ι, mono_f := inferInstance, epi_g := inferInstance }
    exact (openH_dim_shift hS U).1 (cartan_surj_step hnbhd hqc hS hF hU)
  | succ n ih =>
    intro F hF U hU
    let G : AbSh T := Injective.under F
    let ι : F ⟶ G := Injective.ι F
    let Q : AbSh T := cokernel ι
    let π : G ⟶ Q := cokernel.π ι
    let S : ShortComplex (AbSh T) := ShortComplex.mk ι π (cokernel.condition ι)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_cokernel ι, mono_f := inferInstance, epi_g := inferInstance }
    have hQ : HasVanishingCech ℬ Q := by
      intro W hW m V hV hVW p cQ hcQ
      choose cG hcG using fun idx : Fin (p + 2) → Fin m =>
        cartan_surj_step hnbhd hqc hS hF (cechOpen_mem_of_closed hinter hW hV idx) (cQ idx)
      have : Mono S.f := hS.mono_f
      choose dF hdF using fun idx : Fin (p + 3) → Fin m =>
        (evalSh_left_exact hS.exact (cechOpen W V idx)).2 (cechDiff G.obj W V (p + 1) cG idx)
          (by rw [cechDiff_nat π.hom]
              have heq : (fun i => π.hom.app (op (cechOpen W V i)) (cG i)) = cQ :=
                funext fun i => hcG i
              rw [heq]; exact congr_fun hcQ idx)
      have hdF0 : cechDiff F.obj W V (p + 2) dF = 0 := by
        ext idx; refine (evalSh_left_exact hS.exact (cechOpen W V idx)).1 ?_
        change ι.hom.app _ (cechDiff F.obj W V (p + 2) dF idx) = ι.hom.app _ 0
        rw [map_zero, cechDiff_nat ι.hom]
        have heq : (fun i => ι.hom.app (op (cechOpen W V i)) (dF i)) =
            cechDiff G.obj W V (p + 1) cG := funext fun i => hdF i
        rw [heq]; exact congr_fun (cechDiff_comp_zero G.obj W V (p + 1) cG) idx
      obtain ⟨eF, heF⟩ := hF W hW m V hV hVW (p + 1) dF hdF0
      let cG' : ∀ idx : Fin (p + 2) → Fin m, G.obj.obj (op (cechOpen W V idx)) :=
        fun idx => cG idx - ι.hom.app _ (eF idx)
      have hcG'0 : cechDiff G.obj W V (p + 1) cG' = 0 := by
        ext idx
        change (∑ r : Fin (p + 3), (-1 : ℤ) ^ (r : ℕ) • G.obj.map _ (cG _ - ι.hom.app _ (eF _))) = 0
        simp only [map_sub, smul_sub, Finset.sum_sub_distrib]
        change cechDiff G.obj W V (p + 1) cG idx -
          cechDiff G.obj W V (p + 1) (fun i => ι.hom.app _ (eF i)) idx = 0
        rw [← cechDiff_nat ι.hom, congr_fun heF idx, hdF idx, sub_self]
      obtain ⟨bG, hbG⟩ := injective_cech_exact G W V p cG' hcG'0
      refine ⟨fun idx => π.hom.app _ (bG idx), ?_⟩
      ext idx; rw [← cechDiff_nat π.hom, congr_fun hbG idx]
      dsimp only [cG']; rw [map_sub, hcG idx]
      have h0 : π.hom.app _ (ι.hom.app _ (eF idx)) = 0 :=
        congr_arg (fun k : F ⟶ Q => k.hom.app (op (cechOpen W V idx)) (eF idx))
          (cokernel.condition ι)
      rw [h0, sub_zero]
    exact (openH_dim_shift hS U).2 n (ih Q hQ U hU)

/-- **Serre's affine cohomology vanishing theorem** directly on any affine open `U : Opens X` of
any scheme `X : Scheme.{u}` on which `L : X.Modules` is trivial (`L|_U ≅ 𝒪_U`)! -/
theorem isZero_openH_of_isAffineOpen_trivial {X : Scheme.{u}} {L : X.Modules}
    {U : Opens X} (hU : IsAffineOpen U)
    (triv : ∀ W : Opens X, W ≤ U → X.presheaf.obj (op W) ≃+ L.presheaf.obj (op W))
    (htriv_nat : ∀ {W₁ W₂ : Opens X} (h₁₂ : W₁ ≤ W₂) (h₂ : W₂ ≤ U) (r : X.presheaf.obj (op W₂)),
      L.presheaf.map (homOfLE h₁₂).op (triv W₂ h₂ r) =
        triv W₁ (h₁₂.trans h₂) (X.presheaf.map (homOfLE h₁₂).op r))
    (n : ℕ) :
    IsZero (openH (toAbSheaf L) U (n + 1)) := by
  let ℬ : Set (Opens X) := Set.range fun r : Γ(X, U) => X.basicOpen r
  have hleU : ∀ {W}, W ∈ ℬ → W ≤ U := by rintro _ ⟨r, rfl⟩; exact X.basicOpen_le r
  have hUℬ : U ∈ ℬ := ⟨(1 : Γ(X, U)), X.basicOpen_of_isUnit isUnit_one⟩
  have hinter : ∀ {A B}, A ∈ ℬ → B ∈ ℬ → A ⊓ B ∈ ℬ := by
    rintro _ _ ⟨r, rfl⟩ ⟨s, rfl⟩; exact ⟨r * s, X.basicOpen_mul r s⟩
  have hqc : ∀ W ∈ ℬ, IsCompact (W : Set X) := by
    rintro _ ⟨r, rfl⟩; exact (hU.basicOpen r).isCompact
  have hnbhd : ∀ {W W₀ : Opens X} {x : X}, W ∈ ℬ → W₀ ≤ W → x ∈ W₀ →
      ∃ W' ∈ ℬ, x ∈ W' ∧ W' ≤ W₀ := by
    intro W W₀ x hW hWW₀ hxW₀
    obtain ⟨r, hrW₀, hxr⟩ :=
      hU.exists_basicOpen_le (V := W₀) ⟨x, hxW₀⟩ (hWW₀.trans (hleU hW) hxW₀)
    exact ⟨X.basicOpen r, ⟨r, rfl⟩, hxr, hrW₀⟩
  let alg : ∀ r : Γ(X, U), Γ(X, U) →+* Γ(X, X.basicOpen r) :=
    fun r => algebraMap Γ(X, U) Γ(X, X.basicOpen r)
  refine cartan_criterion hnbhd hqc hinter n (toAbSheaf L) ?_ U hUℬ
  -- First transfer Čech vanishing from `X.presheaf` to `L.presheaf` via `triv`, then prove by
  -- Kempf's partition-of-unity homotopy (Stacks 01XB)!
  intro W ⟨f₀, hf₀⟩ m V hV hVW p cL hcL
  subst hf₀
  choose g hg using hV
  let c : ∀ idx : Fin (p + 2) → Fin m,
      X.presheaf.obj (op (cechOpen (X.basicOpen f₀) V idx)) := fun idx =>
    (triv _ ((cechOpen_le_parent _ V idx).trans (X.basicOpen_le f₀))).symm (cL idx)
  have hc : ∀ idx : Fin (p + 3) → Fin m,
      (∑ r : Fin (p + 3), (-1 : ℤ) ^ (r : ℕ) •
        X.presheaf.map (homOfLE (cechOpen_face_le (X.basicOpen f₀) V idx r)).op
          (c (idx ∘ r.succAbove))) = 0 := by
    intro idx
    apply (triv _ ((cechOpen_le_parent _ V idx).trans (X.basicOpen_le f₀))).injective
    rw [map_zero, map_sum]
    have h0 : cechDiff L.presheaf (X.basicOpen f₀) V (p + 1) cL idx = 0 := congr_fun hcL idx
    rw [← h0]; dsimp only [cechDiff]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_zsmul, ← htriv_nat]; congr 2; exact AddEquiv.apply_symm_apply _ _
  let prodG : ∀ {k : ℕ}, (Fin k → Fin m) → Γ(X, U) := fun idx => f₀ * ∏ q, g (idx q)
  have hcech : ∀ {k : ℕ} (idx : Fin k → Fin m),
      cechOpen (X.basicOpen f₀) V idx = X.basicOpen (prodG idx) := by
    intro k idx; dsimp [cechOpen, prodG]
    induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
    | empty => simp
    | @insert q s hq ih =>
      rw [Finset.fold_insert hq, Finset.prod_insert hq, ih, ← hg (idx q), ← X.basicOpen_mul]
      congr 1; ring
  -- `X.basicOpen f₀ = ⨆ j, X.basicOpen (g j)` in the affine open `U ≅ Spec R` => `f₀ ∈ √(g)`!
  have hrad : f₀ ∈ (Ideal.span (Set.range g)).radical := by
    have hsp : PrimeSpectrum.basicOpen f₀ ≤
        ⨆ j : Fin m, PrimeSpectrum.basicOpen (g j) := by
      intro P hP
      have hx := hU.fromSpec.base P
      have hx1 : hU.fromSpec.base P ∈ X.basicOpen f₀ := by
        change P ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen f₀
        rwa [hU.fromSpec_preimage_basicOpen]
      have hx2 : hU.fromSpec.base P ∈ iSup V := hVW.symm ▸ hx1
      rw [Opens.mem_iSup] at hx2
      obtain ⟨j, hxj⟩ := hx2
      rw [← hg j] at hxj
      change P ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen (g j) at hxj
      rw [hU.fromSpec_preimage_basicOpen] at hxj
      exact Opens.mem_iSup.mpr ⟨j, hxj⟩
    rw [← PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical, PrimeSpectrum.mem_vanishingIdeal]
    intro P hP
    by_contra hPf₀
    obtain ⟨j, hPj⟩ := Opens.mem_iSup.mp (hsp hPf₀)
    exact hPj (hP (Ideal.subset_span ⟨j, rfl⟩))
  -- Clear denominators uniformly across `idx : Fin (p + 2) → Fin m`!
  have hrep : ∀ idx : Fin (p + 2) → Fin m, ∃ (k : ℕ) (a : Γ(X, U)),
      alg (prodG idx) (prodG idx ^ k) *
        (X.presheaf.map (eqToHom (hcech idx).symm).op (c idx) : Γ(X, X.basicOpen (prodG idx))) =
      alg (prodG idx) a := by
    intro idx
    have := hU.isLocalization_basicOpen (prodG idx)
    obtain ⟨⟨a, ⟨_, k, rfl⟩⟩, heq⟩ :=
      IsLocalization.surj (Submonoid.powers (prodG idx))
        (X.presheaf.map (eqToHom (hcech idx).symm).op (c idx) : Γ(X, X.basicOpen (prodG idx)))
    exact ⟨k, a, by dsimp [alg]; rw [mul_comm]; exact heq⟩
  choose nIdx aIdx haIdx using hrep
  let N₁ : ℕ := Finset.univ.sup nIdx
  let a₁ : (Fin (p + 2) → Fin m) → Γ(X, U) := fun idx => prodG idx ^ (N₁ - nIdx idx) * aIdx idx
  have ha₁ : ∀ idx : Fin (p + 2) → Fin m,
      alg (prodG idx) (prodG idx ^ N₁) *
        (X.presheaf.map (eqToHom (hcech idx).symm).op (c idx) : Γ(X, X.basicOpen (prodG idx))) =
      alg (prodG idx) (a₁ idx) := by
    intro idx
    have hsp : N₁ = (N₁ - nIdx idx) + nIdx idx :=
      (Nat.sub_add_cancel (Finset.le_sup (Finset.mem_univ idx))).symm
    dsimp only [a₁]
    conv_lhs => rw [hsp, pow_add, map_mul, mul_assoc]
    rw [haIdx idx, ← map_mul]
  have halg_res : ∀ {r₁ r₂ : Γ(X, U)} (hle : X.basicOpen r₁ ≤ X.basicOpen r₂) (z : Γ(X, U)),
      X.presheaf.map (homOfLE hle).op (alg r₂ z) = alg r₁ z := fun {r₁ r₂} hle z => by
    change X.presheaf.map (homOfLE hle).op (X.presheaf.map (homOfLE (X.basicOpen_le r₂)).op z) =
      X.presheaf.map (homOfLE (X.basicOpen_le r₁)).op z
    rw [← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]
  have hcoc : ∀ idx : Fin (p + 3) → Fin m, ∃ k : ℕ,
      prodG idx ^ k *
        (∑ r : Fin (p + 3), (-1 : ℤ) ^ (r : ℕ) •
          (g (idx r) ^ N₁ * a₁ (idx ∘ r.succAbove))) = 0 := by
    intro idx
    have := hU.isLocalization_basicOpen (prodG idx)
    have hzero : alg (prodG idx) (∑ r : Fin (p + 3), (-1 : ℤ) ^ (r : ℕ) •
        (g (idx r) ^ N₁ * a₁ (idx ∘ r.succAbove))) = 0 := by
      rw [map_sum]
      have hterm : ∀ r : Fin (p + 3),
          alg (prodG idx) ((-1 : ℤ) ^ (r : ℕ) • (g (idx r) ^ N₁ * a₁ (idx ∘ r.succAbove))) =
          alg (prodG idx) (prodG idx ^ N₁) *
            ((-1 : ℤ) ^ (r : ℕ) • X.presheaf.map (eqToHom (hcech idx).symm).op
              (X.presheaf.map (homOfLE (cechOpen_face_le _ V idx r)).op
                (c (idx ∘ r.succAbove)))) := by
        intro r
        have hps : prodG idx = g (idx r) * prodG (idx ∘ r.succAbove) := by
          dsimp [prodG]; rw [Fin.prod_univ_succAbove (fun q => g (idx q)) r]; ring
        have hle' : X.basicOpen (prodG idx) ≤ X.basicOpen (prodG (idx ∘ r.succAbove)) := by
          rw [← hcech idx, ← hcech (idx ∘ r.succAbove)]; exact cechOpen_face_le _ V idx r
        have hres := congr_arg (X.presheaf.map (homOfLE hle').op) (ha₁ (idx ∘ r.succAbove))
        rw [map_mul, halg_res hle', halg_res hle'] at hres
        rw [map_zsmul, mul_smul_comm]; congr 1
        rw [map_mul, ← hres]
        have hpg : alg (prodG idx) (prodG idx ^ N₁) =
            alg (prodG idx) (g (idx r) ^ N₁) *
              alg (prodG idx) (prodG (idx ∘ r.succAbove) ^ N₁) := by
          rw [← map_mul, ← mul_pow, ← hps]
        rw [hpg, mul_assoc]; congr 2
        rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Functor.map_comp,
          ← Functor.map_comp, ← op_comp, ← op_comp]
        exact congr_arg (fun u : X.basicOpen (prodG idx) ⟶ cechOpen _ V (idx ∘ r.succAbove) =>
          X.presheaf.map u.op (c (idx ∘ r.succAbove)))
          (Subsingleton.elim _ _)
      simp_rw [hterm]
      rw [← Finset.mul_sum]
      have hsm : (∑ r : Fin (p + 3), (-1 : ℤ) ^ (r : ℕ) •
          X.presheaf.map (eqToHom (hcech idx).symm).op
            (X.presheaf.map (homOfLE (cechOpen_face_le _ V idx r)).op
              (c (idx ∘ r.succAbove)))) =
          X.presheaf.map (eqToHom (hcech idx).symm).op
            (∑ r : Fin (p + 3), (-1 : ℤ) ^ (r : ℕ) •
              X.presheaf.map (homOfLE (cechOpen_face_le _ V idx r)).op
                (c (idx ∘ r.succAbove))) := by rw [map_sum]; simp only [map_zsmul]
      rw [hsm, hc idx, map_zero, mul_zero]
    obtain ⟨⟨_, k, rfl⟩, hk⟩ :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers (prodG idx))
        Γ(X, X.basicOpen (prodG idx)) _).mp hzero
    exact ⟨k, hk⟩
  choose kIdx hkIdx using hcoc
  let K : ℕ := Finset.univ.sup kIdx
  let M : ℕ := N₁ + K
  let a : (Fin (p + 2) → Fin m) → Γ(X, U) := fun idx => prodG idx ^ K * a₁ idx
  have hcoc_exact : ∀ (j : Fin m) (idx : Fin (p + 2) → Fin m),
      ∑ r : Fin (p + 2), (-1 : ℤ) ^ (r : ℕ) •
        (g (idx r) ^ M * a (Fin.cons j (idx ∘ r.succAbove))) = g j ^ M * a idx := by
    intro j idx
    let jidx : Fin (p + 3) → Fin m := Fin.cons j idx
    have hk0 : prodG jidx ^ K *
        (∑ r : Fin (p + 3), (-1 : ℤ) ^ (r : ℕ) •
          (g (jidx r) ^ N₁ * a₁ (jidx ∘ r.succAbove))) = 0 := by
      rw [show K = (K - kIdx jidx) + kIdx jidx from
        (Nat.sub_add_cancel (Finset.le_sup (Finset.mem_univ jidx))).symm,
        pow_add, mul_assoc, hkIdx jidx, mul_zero]
    have hsp : ∀ r : Fin (p + 3),
        prodG jidx ^ K * (g (jidx r) ^ N₁ * a₁ (jidx ∘ r.succAbove)) =
        g (jidx r) ^ M * a (jidx ∘ r.succAbove) := fun r => by
      have hp' : prodG jidx = g (jidx r) * prodG (jidx ∘ r.succAbove) := by
        dsimp [prodG]; rw [Fin.prod_univ_succAbove (fun q => g (jidx q)) r]; ring
      dsimp only [a, M]; rw [hp', mul_pow, pow_add]; ring
    rw [Finset.mul_sum] at hk0; simp only [mul_smul_comm, hsp] at hk0
    rw [Fin.sum_univ_succ] at hk0
    have hsucc : ∀ r : Fin (p + 2),
        jidx ∘ r.succ.succAbove = Fin.cons j (idx ∘ r.succAbove) := fun r => by
      funext q; refine Fin.cases rfl (fun b => ?_) q
      exact congr_arg (@Fin.cons _ (fun _ => Fin m) j idx)
        (Fin.succ_succAbove_succ r b)
    have htail : (∑ r : Fin (p + 2), (-1 : ℤ) ^ (r.succ : ℕ) •
        (g (jidx r.succ) ^ M * a (jidx ∘ r.succ.succAbove))) =
        -(∑ r : Fin (p + 2), (-1 : ℤ) ^ (r : ℕ) •
          (g (idx r) ^ M * a (Fin.cons j (idx ∘ r.succAbove)))) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun r _ => ?_
      rw [hsucc r, Fin.val_succ, pow_succ, mul_neg_one, neg_zsmul]; rfl
    rw [htail] at hk0
    exact (eq_of_sub_eq_zero (by simpa [jidx, sub_eq_add_neg] using hk0)).symm
  have hradM : f₀ ∈ (Ideal.span (Set.range fun j : Fin m => g j ^ M)).radical := by
    have hsub : Ideal.span (Set.range g) ≤
        (Ideal.span (Set.range fun j : Fin m => g j ^ M)).radical := by
      rw [Ideal.span_le]; rintro _ ⟨j, rfl⟩; exact ⟨M, Ideal.subset_span ⟨j, rfl⟩⟩
    simpa only [Ideal.radical_idem] using Ideal.radical_mono hsub hrad
  obtain ⟨L₀, hL₀⟩ := hradM
  obtain ⟨u, hu⟩ := Ideal.mem_span_range_iff_exists_fun.mp hL₀
  let mkB : ∀ idx : Fin (p + 1) → Fin m, Γ(X, X.basicOpen (prodG idx)) := fun idx =>
    have := hU.isLocalization_basicOpen (prodG idx)
    IsLocalization.mk' Γ(X, X.basicOpen (prodG idx))
      ((∏ q : Fin (p + 1), g (idx q)) ^ L₀ * ∑ j : Fin m, u j * a (Fin.cons j idx))
      (⟨prodG idx ^ (L₀ + M), L₀ + M, rfl⟩ : Submonoid.powers (prodG idx))
  have hmkB : ∀ idx : Fin (p + 1) → Fin m,
      alg (prodG idx) (prodG idx ^ (L₀ + M)) * mkB idx =
      alg (prodG idx)
        ((∏ q : Fin (p + 1), g (idx q)) ^ L₀ * ∑ j : Fin m, u j * a (Fin.cons j idx)) := by
    intro idx
    have := hU.isLocalization_basicOpen (prodG idx)
    exact IsLocalization.mk'_spec' Γ(X, X.basicOpen (prodG idx)) _
      (⟨prodG idx ^ (L₀ + M), L₀ + M, rfl⟩ : Submonoid.powers (prodG idx))
  let b : ∀ idx : Fin (p + 1) → Fin m,
      X.presheaf.obj (op (cechOpen (X.basicOpen f₀) V idx)) := fun idx =>
    X.presheaf.map (eqToHom (hcech idx)).op (mkB idx)
  refine ⟨fun idx => triv _ ((cechOpen_le_parent _ V idx).trans (X.basicOpen_le f₀)) (b idx), ?_⟩
  ext idx
  change (∑ r : Fin (p + 2), (-1 : ℤ) ^ (r : ℕ) •
    L.presheaf.map (homOfLE (cechOpen_face_le (X.basicOpen f₀) V idx r)).op
      (triv _ _ (b (idx ∘ r.succAbove)))) =
    (cL idx : L.presheaf.obj (op (cechOpen (X.basicOpen f₀) V idx)))
  have hsumL : (∑ r : Fin (p + 2), (-1 : ℤ) ^ (r : ℕ) •
      L.presheaf.map (homOfLE (cechOpen_face_le (X.basicOpen f₀) V idx r)).op
        (triv _ ((cechOpen_le_parent _ V (idx ∘ r.succAbove)).trans (X.basicOpen_le f₀))
          (b (idx ∘ r.succAbove)))) =
      triv _ ((cechOpen_le_parent _ V idx).trans (X.basicOpen_le f₀))
        (∑ r : Fin (p + 2), (-1 : ℤ) ^ (r : ℕ) •
          X.presheaf.map (homOfLE (cechOpen_face_le (X.basicOpen f₀) V idx r)).op
            (b (idx ∘ r.succAbove))) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_zsmul, htriv_nat]
  rw [hsumL]
  have hcL' : (cL idx : L.presheaf.obj (op (cechOpen (X.basicOpen f₀) V idx))) =
      triv _ ((cechOpen_le_parent _ V idx).trans (X.basicOpen_le f₀)) (c idx) :=
    (AddEquiv.apply_symm_apply _ _).symm
  rw [hcL']; refine congr_arg _ ?_
  apply (show Function.Injective
      (X.presheaf.map (eqToHom (hcech idx).symm).op) from fun x y hxy => by
    simpa [← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp] using
      congr_arg (X.presheaf.map (eqToHom (hcech idx)).op) hxy)
  have := hU.isLocalization_basicOpen (prodG idx)
  have hunit : IsUnit (alg (prodG idx) (prodG idx ^ (L₀ + M))) :=
    IsLocalization.map_units Γ(X, X.basicOpen (prodG idx))
      (⟨prodG idx ^ (L₀ + M), L₀ + M, rfl⟩ : Submonoid.powers (prodG idx))
  apply IsUnit.mul_left_cancel hunit
  have hrhs : alg (prodG idx) (prodG idx ^ (L₀ + M)) *
      (X.presheaf.map (eqToHom (hcech idx).symm).op (c idx) : Γ(X, X.basicOpen (prodG idx))) =
      alg (prodG idx) (prodG idx ^ L₀ * a idx) := by
    dsimp only [a, M]
    rw [show L₀ + (N₁ + K) = (L₀ + K) + N₁ by omega, pow_add, map_mul, mul_assoc, ha₁ idx,
      ← map_mul, pow_add, mul_assoc]
  rw [hrhs, map_sum, Finset.mul_sum]
  have hterm : ∀ r : Fin (p + 2),
      alg (prodG idx) (prodG idx ^ (L₀ + M)) *
        X.presheaf.map (eqToHom (hcech idx).symm).op
          ((-1 : ℤ) ^ (r : ℕ) • X.presheaf.map (homOfLE (cechOpen_face_le _ V idx r)).op
            (b (idx ∘ r.succAbove))) =
      alg (prodG idx) ((-1 : ℤ) ^ (r : ℕ) •
        ((∏ q : Fin (p + 2), g (idx q)) ^ L₀ *
          (g (idx r) ^ M * ∑ j : Fin m, u j * a (Fin.cons j (idx ∘ r.succAbove))))) := by
    intro r
    rw [map_zsmul, mul_smul_comm, map_zsmul]; congr 1
    have hle' : X.basicOpen (prodG idx) ≤ X.basicOpen (prodG (idx ∘ r.succAbove)) := by
      rw [← hcech idx, ← hcech (idx ∘ r.succAbove)]; exact cechOpen_face_le _ V idx r
    have hcol : X.presheaf.map (eqToHom (hcech idx).symm).op
        (X.presheaf.map (homOfLE (cechOpen_face_le _ V idx r)).op (b (idx ∘ r.succAbove))) =
        X.presheaf.map (homOfLE hle').op (mkB (idx ∘ r.succAbove)) := by
      dsimp only [b]
      rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Functor.map_comp,
        ← Functor.map_comp, ← op_comp, ← op_comp]
      exact congr_arg (fun mor : X.basicOpen (prodG idx) ⟶ X.basicOpen (prodG (idx ∘ r.succAbove)) =>
        X.presheaf.map mor.op (mkB (idx ∘ r.succAbove))) (Subsingleton.elim _ _)
    rw [hcol]
    have hsp : prodG idx = g (idx r) * prodG (idx ∘ r.succAbove) := by
      dsimp [prodG]; rw [Fin.prod_univ_succAbove (fun q => g (idx q)) r]; ring
    have hres := congr_arg (X.presheaf.map (homOfLE hle').op) (hmkB (idx ∘ r.succAbove))
    rw [map_mul, halg_res hle', halg_res hle'] at hres
    have hsp' : alg (prodG idx) (prodG idx ^ (L₀ + M)) =
        alg (prodG idx) (g (idx r) ^ (L₀ + M)) *
          alg (prodG idx) (prodG (idx ∘ r.succAbove) ^ (L₀ + M)) := by
      rw [← map_mul, ← mul_pow, ← hsp]
    rw [hsp', mul_assoc, hres, ← map_mul]; refine congr_arg (alg (prodG idx)) ?_
    set S := ∑ j : Fin m, u j * a (Fin.cons j (idx ∘ r.succAbove))
    rw [Fin.prod_univ_succAbove (fun q => g (idx q)) r, mul_pow, pow_add]
    dsimp only [Function.comp_apply]; ring
  simp_rw [hterm, ← map_sum]; congr 1
  have hswap : (∑ r : Fin (p + 2), (-1 : ℤ) ^ (r : ℕ) •
      ((∏ q : Fin (p + 2), g (idx q)) ^ L₀ *
        (g (idx r) ^ M * ∑ j : Fin m, u j * a (Fin.cons j (idx ∘ r.succAbove))))) =
      (∏ q : Fin (p + 2), g (idx q)) ^ L₀ *
        ∑ j : Fin m, u j * (∑ r : Fin (p + 2), (-1 : ℤ) ^ (r : ℕ) •
          (g (idx r) ^ M * a (Fin.cons j (idx ∘ r.succAbove)))) := by
    simp_rw [Finset.mul_sum, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => ?_
    rw [mul_smul_comm, mul_smul_comm]; congr 1; ring
  rw [hswap]
  have hsum_u : (∑ j : Fin m, u j * (∑ r : Fin (p + 2), (-1 : ℤ) ^ (r : ℕ) •
      (g (idx r) ^ M * a (Fin.cons j (idx ∘ r.succAbove))))) = f₀ ^ L₀ * a idx := by
    calc _ = ∑ j : Fin m, (u j * g j ^ M) * a idx :=
          Finset.sum_congr rfl fun j _ => by rw [hcoc_exact, mul_assoc]
      _ = (∑ j : Fin m, u j * g j ^ M) * a idx := (Finset.sum_mul _ _ _).symm
      _ = f₀ ^ L₀ * a idx := by rw [hu]
  rw [hsum_u]
  dsimp [prodG]; rw [mul_pow]; ring

/-! #### Elementary Mayer-Vietoris diagram chases on an injective resolution `I` of `F` -/

/-- Exactness of `0 → G(U ⊔ V) → G(U) × G(V) → G(U ⊓ V) → 0` for any injective `G : AbSh T`. -/
lemma injective_mv_shortExact {T : Type u} [TopologicalSpace T]
    (G : AbSh T) [Injective G] (U V : Opens T)
    (w : G.obj.obj (op (U ⊓ V))) :
    ∃ u : G.obj.obj (op U), G.obj.map (homOfLE inf_le_left).op u = w :=
  injective_map_surjective G inf_le_left w

/-- Higher-degree Mayer-Vietoris vanishing: for `p ≥ 1`, if `H^{p+1}(U) = H^{p+1}(V) = 0` and
`H^p(U ⊓ V) = 0`, then `H^{p+1}(U ⊔ V) = 0`. (And for `p = 0`: if `H^1(U) = H^1(V) = 0` and
`F(U) × F(V) → F(U ⊓ V)` is surjective, then `H^1(U ⊔ V) = 0`.) -/
lemma mv_isZero_succ {T : Type u} [TopologicalSpace T] (F : AbSh T) (U V : Opens T) (p : ℕ)
    (hU : IsZero (openH F U (p + 2))) (hV : IsZero (openH F V (p + 2)))
    (hUV : IsZero (openH F (U ⊓ V) (p + 1))) :
    IsZero (openH F (U ⊔ V) (p + 2)) := by
  let I := InjectiveResolution.of F
  rw [isZero_openH_iff I] at hU hV hUV ⊢
  intro x hx
  have hnat : ∀ {k : ℕ} {A B : Opens T} (h : A ≤ B) (z : (I.cocomplex.X k).obj.obj (op B)),
      (I.cocomplex.d k (k + 1)).hom.app (op A) ((I.cocomplex.X k).obj.map (homOfLE h).op z) =
      (I.cocomplex.X (k + 1)).obj.map (homOfLE h).op ((I.cocomplex.d k (k + 1)).hom.app (op B) z) :=
    fun {k A B} h z => congr_arg (fun l => l z)
      ((I.cocomplex.d k (k + 1)).hom.naturality (homOfLE h).op)
  obtain ⟨yu, hyu⟩ := hU ((I.cocomplex.X (p + 2)).obj.map (homOfLE le_sup_left).op x)
    (by rw [hnat, hx, map_zero])
  obtain ⟨yv, hyv⟩ := hV ((I.cocomplex.X (p + 2)).obj.map (homOfLE le_sup_right).op x)
    (by rw [hnat, hx, map_zero])
  let diff := (I.cocomplex.X (p + 1)).obj.map (homOfLE inf_le_left).op yu -
    (I.cocomplex.X (p + 1)).obj.map (homOfLE inf_le_right).op yv
  have hdiff : (I.cocomplex.d (p + 1) (p + 2)).hom.app (op (U ⊓ V)) diff = 0 := by
    simp only [diff, map_sub, hnat, hyu, hyv, ← AddCommGrpCat.comp_apply, ← Functor.map_comp,
      ← op_comp, homOfLE_comp, sub_self]
  obtain ⟨w, hw⟩ := hUV diff hdiff
  obtain ⟨wu, hwu⟩ := injective_map_surjective (I.cocomplex.X p) (inf_le_left : U ⊓ V ≤ U) w
  let yu' := yu - (I.cocomplex.d p (p + 1)).hom.app (op U) wu
  obtain ⟨y, hyL, hyR⟩ := (sheaf_binary_exact (I.cocomplex.X (p + 1)) U V).2 yu' yv (by
    simp only [yu', map_sub, ← hnat, hwu, hw, diff]; abel)
  refine ⟨y, (sheaf_binary_exact (I.cocomplex.X (p + 2)) U V).1
    ((I.cocomplex.d (p + 1) (p + 2)).hom.app _ y - x) ?_ ?_ |> eq_of_sub_eq_zero⟩
  · have hd0 : (I.cocomplex.d (p + 1) (p + 2)).hom.app (op U)
        ((I.cocomplex.d p (p + 1)).hom.app (op U) wu) = 0 :=
      congr_arg (fun l : I.cocomplex.X p ⟶ I.cocomplex.X (p + 2) => l.hom.app (op U) wu)
        (I.cocomplex.d_comp_d p (p + 1) (p + 2))
    simp only [map_sub, ← hnat, hyL, yu', hd0, sub_zero, hyu, sub_self]
  · simp only [map_sub, ← hnat, hyR, hyv, sub_self]

/-- Complete 2-open Mayer-Vietoris vanishing in ALL degrees `i ≥ 0`: if `H^{n+1}` vanishes on
`U`, `V`, and `U ⊓ V` for all `n ≥ 0`, and `(su, sv) ↦ su|_{U⊓V} - sv|_{U⊓V}` is bijective, then
`IsZero (openH F (U ⊔ V) i)` for ALL `i : ℕ`! -/
lemma mv_isZero_all_of_bijective {T : Type u} [TopologicalSpace T] (F : AbSh T) (U V : Opens T)
    (hU : ∀ n, IsZero (openH F U (n + 1)))
    (hV : ∀ n, IsZero (openH F V (n + 1)))
    (hUV : ∀ n, IsZero (openH F (U ⊓ V) (n + 1)))
    (hinj : ∀ (su : F.obj.obj (op U)) (sv : F.obj.obj (op V)),
      F.obj.map (homOfLE inf_le_left).op su = F.obj.map (homOfLE inf_le_right).op sv →
      su = 0 ∧ sv = 0)
    (hsurj : ∀ w : F.obj.obj (op (U ⊓ V)),
      ∃ (su : F.obj.obj (op U)) (sv : F.obj.obj (op V)),
        F.obj.map (homOfLE inf_le_left).op su - F.obj.map (homOfLE inf_le_right).op sv = w) :
    ∀ i : ℕ, IsZero (openH F (U ⊔ V) i) := by
  intro i
  cases i with
  | zero =>
    let I := InjectiveResolution.of F
    rw [isZero_openH_iff I (U ⊔ V) 0]
    intro x hx
    obtain ⟨s, rfl⟩ := (evalCpx_zero_exact I (U ⊔ V)).2 x hx
    have hres : ∀ {W : Opens T} (h : W ≤ U ⊔ V),
        F.obj.map (homOfLE h).op s = F.obj.map (homOfLE h).op s := fun _ => rfl
    have ⟨h1, h2⟩ := hinj (F.obj.map (homOfLE le_sup_left).op s)
      (F.obj.map (homOfLE le_sup_right).op s)
      (by simp [← AddCommGrpCat.comp_apply, ← Functor.map_comp, ← op_comp])
    have hs0 : s = 0 := (sheaf_binary_exact F U V).1 s h1 h2
    exact (congr_arg ((I.ι.f 0).hom.app (op (U ⊔ V))) hs0).trans (map_zero _)
  | succ i =>
    cases i with
    | zero =>
      let I := InjectiveResolution.of F
      have hU1 := (isZero_openH_iff I U 1).mp (hU 0)
      have hV1 := (isZero_openH_iff I V 1).mp (hV 0)
      rw [isZero_openH_iff I (U ⊔ V) 1]
      intro x hx
      have hnat : ∀ {k : ℕ} {A B : Opens T} (h : A ≤ B) (z : (I.cocomplex.X k).obj.obj (op B)),
          (I.cocomplex.d k (k + 1)).hom.app (op A) ((I.cocomplex.X k).obj.map (homOfLE h).op z) =
          (I.cocomplex.X (k + 1)).obj.map (homOfLE h).op
            ((I.cocomplex.d k (k + 1)).hom.app (op B) z) := fun {k A B} h z =>
        congr_arg (fun l => l z)
          ((I.cocomplex.d k (k + 1)).hom.naturality (homOfLE h).op)
      have hnatι : ∀ {A B : Opens T} (h : A ≤ B) (z : F.obj.obj (op B)),
          (I.ι.f 0).hom.app (op A) (F.obj.map (homOfLE h).op z) =
          (I.cocomplex.X 0).obj.map (homOfLE h).op ((I.ι.f 0).hom.app (op B) z) := fun h z =>
        congr_arg (fun l => l z) ((I.ι.f 0).hom.naturality (homOfLE h).op)
      obtain ⟨yu, hyu⟩ := hU1 ((I.cocomplex.X 1).obj.map (homOfLE le_sup_left).op x)
        (by rw [hnat le_sup_left, hx, map_zero])
      obtain ⟨yv, hyv⟩ := hV1 ((I.cocomplex.X 1).obj.map (homOfLE le_sup_right).op x)
        (by rw [hnat le_sup_right, hx, map_zero])
      obtain ⟨w, hw⟩ := (evalCpx_zero_exact I (U ⊓ V)).2
        ((I.cocomplex.X 0).obj.map (homOfLE inf_le_left).op yu -
         (I.cocomplex.X 0).obj.map (homOfLE inf_le_right).op yv)
        (by simp [map_sub, hnat, hyu, hyv, ← AddCommGrpCat.comp_apply,
              ← Functor.map_comp, ← op_comp])
      obtain ⟨su, sv, hsuv⟩ := hsurj w
      let yu' := yu - (I.ι.f 0).hom.app (op U) su
      let yv' := yv - (I.ι.f 0).hom.app (op V) sv
      obtain ⟨y, hyL, hyR⟩ := (sheaf_binary_exact (I.cocomplex.X 0) U V).2 yu' yv' (by
        have hsub' : (I.cocomplex.X 0).obj.map (homOfLE inf_le_left).op
              ((I.ι.f 0).hom.app (op U) su) -
            (I.cocomplex.X 0).obj.map (homOfLE inf_le_right).op
              ((I.ι.f 0).hom.app (op V) sv) =
            (I.cocomplex.X 0).obj.map (homOfLE inf_le_left).op yu -
            (I.cocomplex.X 0).obj.map (homOfLE inf_le_right).op yv := by
          have hsub : (I.ι.f 0).hom.app (op (U ⊓ V))
              (F.obj.map (homOfLE inf_le_left).op su - F.obj.map (homOfLE inf_le_right).op sv) =
              (I.ι.f 0).hom.app (op (U ⊓ V)) (F.obj.map (homOfLE inf_le_left).op su) -
              (I.ι.f 0).hom.app (op (U ⊓ V)) (F.obj.map (homOfLE inf_le_right).op sv) := map_sub _ _ _
          rw [← hnatι, ← hnatι, ← hsub]
          exact (congr_arg ((I.ι.f 0).hom.app (op (U ⊓ V))) hsuv).trans hw
        simp only [yu', yv', map_sub]
        exact eq_of_sub_eq_zero (by
          calc _ = ((I.cocomplex.X 0).obj.map (homOfLE inf_le_left).op yu -
                    (I.cocomplex.X 0).obj.map (homOfLE inf_le_right).op yv) -
                   ((I.cocomplex.X 0).obj.map (homOfLE inf_le_left).op ((I.ι.f 0).hom.app _ su) -
                    (I.cocomplex.X 0).obj.map (homOfLE inf_le_right).op ((I.ι.f 0).hom.app _ sv)) :=
                by abel
            _ = 0 := by rw [hsub', sub_self]))
      have hdι : ∀ (A : Opens T) (z : F.obj.obj (op A)),
          (I.cocomplex.d 0 1).hom.app (op A) ((I.ι.f 0).hom.app (op A) z) = 0 := fun A z =>
        congr_arg (fun l : F ⟶ I.cocomplex.X 1 => l.hom.app (op A) z)
          I.ι_f_zero_comp_complex_d
      refine ⟨y, eq_of_sub_eq_zero ((sheaf_binary_exact (I.cocomplex.X 1) U V).1 _ ?_ ?_)⟩
      · rw [map_sub, ← hnat (k := 0) le_sup_left, hyL]; dsimp only [yu']
        rw [map_sub, hdι, sub_zero, hyu, sub_self]
      · rw [map_sub, ← hnat (k := 0) le_sup_right, hyR]; dsimp only [yv']
        rw [map_sub, hdι, sub_zero, hyv, sub_self]
    | succ p => exact mv_isZero_succ F U V p (hU (p + 1)) (hV (p + 1)) (hUV p)

/-- 3-open Mayer-Vietoris acyclicity: if `U₀, U₁, U₂` and all their intersections have vanishing
`H^{n+1}` (`n ≥ 0`), and:
- `(a, b) ↦ a - b : F(U₀ ⊓ U₂) × F(U₁ ⊓ U₂) → F(U₀ ⊓ U₁ ⊓ U₂)` has kernel equal to the image of
  `F(U₂)` (i.e. `F(U₂) → F((U₀ ⊔ U₁) ⊓ U₂)` is surjective),
- the restriction `F(U₀ ⊓ U₁) → F(U₀ ⊓ U₁ ⊓ U₂)` induces a bijection
  `coker(F(U₀) × F(U₁) → F(U₀ ⊓ U₁)) ≃ coker(F(U₀ ⊓ U₂) × F(U₁ ⊓ U₂) → F(U₀ ⊓ U₁ ⊓ U₂))`,
then `IsZero (openH F (U₀ ⊔ U₁ ⊔ U₂) (n + 1))` for ALL `n : ℕ`! -/
lemma mv_three_open_aux_inj {T : Type u} [TopologicalSpace T] {F : AbSh T}
    (I : InjectiveResolution F) (U₀ U₁ U₂ : Opens T)
    (h0 : IsZero (openH F U₀ 1)) (h1 : IsZero (openH F U₁ 1))
    (hcoker_inj : ∀ w : F.obj.obj (op (U₀ ⊓ U₁)),
      (∃ (a : F.obj.obj (op (U₀ ⊓ U₂))) (b : F.obj.obj (op (U₁ ⊓ U₂))),
        F.obj.map (homOfLE (le_inf (inf_le_left.trans inf_le_left)
          (inf_le_right.trans inf_le_left))).op w =
        F.obj.map (homOfLE inf_le_left).op a - F.obj.map (homOfLE inf_le_right).op b) →
      ∃ (a : F.obj.obj (op U₀)) (b : F.obj.obj (op U₁)),
        w = F.obj.map (homOfLE inf_le_left).op a - F.obj.map (homOfLE inf_le_right).op b)
    (x : (I.cocomplex.X 1).obj.obj (op (U₀ ⊔ U₁)))
    (hx : (I.cocomplex.d 1 2).hom.app (op (U₀ ⊔ U₁)) x = 0)
    (hyv_ex : ∃ yv : (I.cocomplex.X 0).obj.obj (op ((U₀ ⊔ U₁) ⊓ U₂)),
      (I.cocomplex.d 0 1).hom.app (op ((U₀ ⊔ U₁) ⊓ U₂)) yv =
        (I.cocomplex.X 1).obj.map (homOfLE inf_le_left).op x) :
    ∃ ya : (I.cocomplex.X 0).obj.obj (op (U₀ ⊔ U₁)),
      (I.cocomplex.d 0 1).hom.app (op (U₀ ⊔ U₁)) ya = x := by
  let A := U₀ ⊔ U₁
  let V := A ⊓ U₂
  have h02V : U₀ ⊓ U₂ ≤ V := inf_le_inf_right U₂ le_sup_left
  have h12V : U₁ ⊓ U₂ ≤ V := inf_le_inf_right U₂ le_sup_right
  have resC : ∀ (G : AbSh T) {P Q R : Opens T} (h₁ : P ≤ Q) (h₂ : Q ≤ R)
      (z : G.obj.obj (op R)),
      G.obj.map (homOfLE h₁).op (G.obj.map (homOfLE h₂).op z) =
        G.obj.map (homOfLE (h₁.trans h₂)).op z := fun G {_ _ _} h₁ h₂ z => by
    rw [← AddCommGrpCat.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]
  have hnat : ∀ (k : ℕ) {P Q : Opens T} (h : P ≤ Q) (z : (I.cocomplex.X k).obj.obj (op Q)),
      (I.cocomplex.d k (k + 1)).hom.app (op P) ((I.cocomplex.X k).obj.map (homOfLE h).op z) =
      (I.cocomplex.X (k + 1)).obj.map (homOfLE h).op
        ((I.cocomplex.d k (k + 1)).hom.app (op Q) z) := fun k {_ _} h z =>
    congr_arg (fun l => l z) ((I.cocomplex.d k (k + 1)).hom.naturality (homOfLE h).op)
  have hnatι : ∀ {P Q : Opens T} (h : P ≤ Q) (z : F.obj.obj (op Q)),
      (I.ι.f 0).hom.app (op P) (F.obj.map (homOfLE h).op z) =
      (I.cocomplex.X 0).obj.map (homOfLE h).op ((I.ι.f 0).hom.app (op Q) z) := fun {_ _} h z =>
    congr_arg (fun l => l z) ((I.ι.f 0).hom.naturality (homOfLE h).op)
  have hdι : ∀ (P : Opens T) (z : F.obj.obj (op P)),
      (I.cocomplex.d 0 1).hom.app (op P) ((I.ι.f 0).hom.app (op P) z) = 0 := fun P z =>
    congr_arg (fun l : F ⟶ I.cocomplex.X 1 => l.hom.app (op P) z) I.ι_f_zero_comp_complex_d
  revert x hx hyv_ex
  intro x hx ⟨yv, hyv⟩
  obtain ⟨y0, hy0⟩ := (isZero_openH_iff I U₀ 1).mp h0 _ (by rw [hnat 1 le_sup_left, hx, map_zero])
  obtain ⟨y1, hy1⟩ := (isZero_openH_iff I U₁ 1).mp h1 _ (by rw [hnat 1 le_sup_right, hx, map_zero])
  obtain ⟨w, hw⟩ := (evalCpx_zero_exact I (U₀ ⊓ U₁)).2
    ((I.cocomplex.X 0).obj.map (homOfLE inf_le_left).op y0 -
     (I.cocomplex.X 0).obj.map (homOfLE inf_le_right).op y1)
    (by rw [map_sub, hnat 0, hnat 0, hy0, hy1, resC, resC, sub_self])
  obtain ⟨a, ha⟩ := (evalCpx_zero_exact I (U₀ ⊓ U₂)).2
    ((I.cocomplex.X 0).obj.map (homOfLE inf_le_left).op y0 -
     (I.cocomplex.X 0).obj.map (homOfLE h02V).op yv)
    (by rw [map_sub, hnat 0, hnat 0, hy0, hyv, resC, resC, sub_self])
  obtain ⟨b, hb⟩ := (evalCpx_zero_exact I (U₁ ⊓ U₂)).2
    ((I.cocomplex.X 0).obj.map (homOfLE inf_le_left).op y1 -
     (I.cocomplex.X 0).obj.map (homOfLE h12V).op yv)
    (by rw [map_sub, hnat 0, hnat 0, hy1, hyv, resC, resC, sub_self])
  have hw_ab : F.obj.map (homOfLE (le_inf (inf_le_left.trans inf_le_left)
      (inf_le_right.trans inf_le_left))).op w =
      F.obj.map (homOfLE inf_le_left).op a - F.obj.map (homOfLE inf_le_right).op b := by
    apply (evalCpx_zero_exact I (U₀ ⊓ U₂ ⊓ (U₁ ⊓ U₂))).1
    have hsub : ∀ {W : Opens T} (x y : F.obj.obj (op W)),
        (I.ι.f 0).hom.app (op W) (x - y) =
          (I.ι.f 0).hom.app (op W) x - (I.ι.f 0).hom.app (op W) y := fun x y => map_sub _ x y
    rw [hsub, hnatι, hnatι, hnatι, hw, ha, hb,
      map_sub, map_sub, map_sub,
      resC, resC, resC, resC, resC, resC]; abel
  obtain ⟨s0, s1, hs01⟩ := hcoker_inj w ⟨a, b, hw_ab⟩
  obtain ⟨ya, hya0, hya1⟩ := (sheaf_binary_exact (I.cocomplex.X 0) U₀ U₁).2
    (y0 - (I.ι.f 0).hom.app _ s0) (y1 - (I.ι.f 0).hom.app _ s1) (by
      have h1 : (I.cocomplex.X 0).obj.map (homOfLE inf_le_left).op y0 -
          (I.cocomplex.X 0).obj.map (homOfLE inf_le_right).op y1 =
          (I.cocomplex.X 0).obj.map (homOfLE inf_le_left).op ((I.ι.f 0).hom.app _ s0) -
          (I.cocomplex.X 0).obj.map (homOfLE inf_le_right).op ((I.ι.f 0).hom.app _ s1) := by
        have hsub : ∀ {W : Opens T} (x y : F.obj.obj (op W)),
            (I.ι.f 0).hom.app (op W) (x - y) =
              (I.ι.f 0).hom.app (op W) x - (I.ι.f 0).hom.app (op W) y := fun x y => map_sub _ x y
        rw [← hnatι, ← hnatι, ← hsub, ← hs01, hw]
      rw [map_sub, map_sub]
      exact eq_of_sub_eq_zero (by
        calc _ = ((I.cocomplex.X 0).obj.map (homOfLE inf_le_left).op y0 -
                  (I.cocomplex.X 0).obj.map (homOfLE inf_le_right).op y1) -
                 ((I.cocomplex.X 0).obj.map (homOfLE inf_le_left).op ((I.ι.f 0).hom.app _ s0) -
                  (I.cocomplex.X 0).obj.map (homOfLE inf_le_right).op ((I.ι.f 0).hom.app _ s1)) :=
              by abel
          _ = 0 := by rw [h1, sub_self]))
  refine ⟨ya, eq_of_sub_eq_zero ((sheaf_binary_exact (I.cocomplex.X 1) U₀ U₁).1 _ ?_ ?_)⟩
  · rw [map_sub, ← hnat 0 le_sup_left, hya0, map_sub, hdι, sub_zero, hy0, sub_self]
  · rw [map_sub, ← hnat 0 le_sup_right, hya1, map_sub, hdι, sub_zero, hy1, sub_self]

lemma mv_three_open_aux_surj {T : Type u} [TopologicalSpace T] {F : AbSh T}
    (I : InjectiveResolution F) (U₀ U₁ U₂ : Opens T)
    (h02 : IsZero (openH F (U₀ ⊓ U₂) 1)) (h12 : IsZero (openH F (U₁ ⊓ U₂) 1))
    (hcoker_surj : ∀ w' : F.obj.obj (op (U₀ ⊓ U₂ ⊓ (U₁ ⊓ U₂))),
      ∃ (w : F.obj.obj (op (U₀ ⊓ U₁)))
        (a : F.obj.obj (op (U₀ ⊓ U₂))) (b : F.obj.obj (op (U₁ ⊓ U₂))),
        w' = F.obj.map (homOfLE (le_inf (inf_le_left.trans inf_le_left)
              (inf_le_right.trans inf_le_left))).op w +
            F.obj.map (homOfLE inf_le_left).op a -
            F.obj.map (homOfLE inf_le_right).op b)
    (xv : (I.cocomplex.X 1).obj.obj (op ((U₀ ⊔ U₁) ⊓ U₂)))
    (hxv : (I.cocomplex.d 1 2).hom.app (op ((U₀ ⊔ U₁) ⊓ U₂)) xv = 0) :
    ∃ (xa : (I.cocomplex.X 1).obj.obj (op (U₀ ⊔ U₁)))
      (yv : (I.cocomplex.X 0).obj.obj (op ((U₀ ⊔ U₁) ⊓ U₂))),
      (I.cocomplex.d 1 2).hom.app (op (U₀ ⊔ U₁)) xa = 0 ∧
      xv = (I.cocomplex.X 1).obj.map (homOfLE inf_le_left).op xa +
        (I.cocomplex.d 0 1).hom.app (op ((U₀ ⊔ U₁) ⊓ U₂)) yv := by
  let A := U₀ ⊔ U₁
  let V := A ⊓ U₂
  have hVeq : V = (U₀ ⊓ U₂) ⊔ (U₁ ⊓ U₂) := inf_sup_right U₀ U₁ U₂
  have h02V : U₀ ⊓ U₂ ≤ V := inf_le_inf_right U₂ le_sup_left
  have h12V : U₁ ⊓ U₂ ≤ V := inf_le_inf_right U₂ le_sup_right
  have resC : ∀ (G : AbSh T) {P Q R : Opens T} (h₁ : P ≤ Q) (h₂ : Q ≤ R)
      (z : G.obj.obj (op R)),
      G.obj.map (homOfLE h₁).op (G.obj.map (homOfLE h₂).op z) =
        G.obj.map (homOfLE (h₁.trans h₂)).op z := fun G {_ _ _} h₁ h₂ z => by
    rw [← AddCommGrpCat.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]
  have resEqL : ∀ (G : AbSh T) {P Q R : Opens T} (h₁ : P ≤ Q) (h₂ : Q = R)
      (z : G.obj.obj (op R)),
      G.obj.map (homOfLE h₁).op (G.obj.map (eqToHom h₂).op z) =
        G.obj.map (homOfLE (by cases h₂; exact h₁)).op z := fun G {_ _ _} h₁ h₂ z => by
    cases h₂; rw [eqToHom_refl, op_id, G.obj.map_id]; rfl
  have hnat : ∀ (k : ℕ) {P Q : Opens T} (h : P ≤ Q) (z : (I.cocomplex.X k).obj.obj (op Q)),
      (I.cocomplex.d k (k + 1)).hom.app (op P) ((I.cocomplex.X k).obj.map (homOfLE h).op z) =
      (I.cocomplex.X (k + 1)).obj.map (homOfLE h).op
        ((I.cocomplex.d k (k + 1)).hom.app (op Q) z) := fun k {_ _} h z =>
    congr_arg (fun l => l z) ((I.cocomplex.d k (k + 1)).hom.naturality (homOfLE h).op)
  have hnatι : ∀ {P Q : Opens T} (h : P ≤ Q) (z : F.obj.obj (op Q)),
      (I.ι.f 0).hom.app (op P) (F.obj.map (homOfLE h).op z) =
      (I.cocomplex.X 0).obj.map (homOfLE h).op ((I.ι.f 0).hom.app (op Q) z) := fun {_ _} h z =>
    congr_arg (fun l => l z) ((I.ι.f 0).hom.naturality (homOfLE h).op)
  have hdι : ∀ (P : Opens T) (z : F.obj.obj (op P)),
      (I.cocomplex.d 0 1).hom.app (op P) ((I.ι.f 0).hom.app (op P) z) = 0 := fun P z =>
    congr_arg (fun l : F ⟶ I.cocomplex.X 1 => l.hom.app (op P) z) I.ι_f_zero_comp_complex_d
  have hdd : ∀ (k : ℕ) (P : Opens T) (z : (I.cocomplex.X k).obj.obj (op P)),
      (I.cocomplex.d (k + 1) (k + 2)).hom.app (op P)
        ((I.cocomplex.d k (k + 1)).hom.app (op P) z) = 0 := fun k P z =>
    congr_arg (fun l : I.cocomplex.X k ⟶ I.cocomplex.X (k + 2) => l.hom.app (op P) z)
      (I.cocomplex.d_comp_d k (k + 1) (k + 2))
  revert xv hxv
  intro xv hxv
  obtain ⟨y02, hy02⟩ := (isZero_openH_iff I (U₀ ⊓ U₂) 1).mp h02 _
    (by rw [hnat 1 h02V, hxv, map_zero])
  obtain ⟨y12, hy12⟩ := (isZero_openH_iff I (U₁ ⊓ U₂) 1).mp h12 _
    (by rw [hnat 1 h12V, hxv, map_zero])
  obtain ⟨w', hw'⟩ := (evalCpx_zero_exact I (U₀ ⊓ U₂ ⊓ (U₁ ⊓ U₂))).2
    ((I.cocomplex.X 0).obj.map (homOfLE inf_le_left).op y02 -
     (I.cocomplex.X 0).obj.map (homOfLE inf_le_right).op y12)
    (by rw [map_sub, hnat 0, hnat 0, hy02, hy12, resC, resC, sub_self])
  obtain ⟨w, a, b, hwab⟩ := hcoker_surj w'
  obtain ⟨u0, hu0⟩ := injective_map_surjective (I.cocomplex.X 0) (inf_le_left : U₀ ⊓ U₁ ≤ U₀)
    ((I.ι.f 0).hom.app (op (U₀ ⊓ U₁)) w)
  have hxa_cmp : (I.cocomplex.X 1).obj.map (homOfLE (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).op
        ((I.cocomplex.d 0 1).hom.app (op U₀) u0) =
      (I.cocomplex.X 1).obj.map (homOfLE (inf_le_right : U₀ ⊓ U₁ ≤ U₁)).op
        (0 : (I.cocomplex.X 1).obj.obj (op U₁)) :=
    ((hnat 0 (inf_le_left : U₀ ⊓ U₁ ≤ U₀) u0).symm.trans
      ((congr_arg ((I.cocomplex.d 0 1).hom.app (op (U₀ ⊓ U₁))) hu0).trans
        (hdι (U₀ ⊓ U₁) w))).trans
      ((I.cocomplex.X 1).obj.map (homOfLE (inf_le_right : U₀ ⊓ U₁ ≤ U₁)).op).hom.map_zero.symm
  obtain ⟨xa, hxa0, hxa1⟩ := (sheaf_binary_exact (I.cocomplex.X 1) U₀ U₁).2
    ((I.cocomplex.d 0 1).hom.app (op U₀) u0) 0 hxa_cmp
  have hdxa : (I.cocomplex.d 1 2).hom.app (op A) xa = 0 :=
    (sheaf_binary_exact (I.cocomplex.X 2) U₀ U₁).1 _
      (by rw [← hnat 1 le_sup_left, hxa0, hdd]) (by rw [← hnat 1 le_sup_right, hxa1, map_zero])
  obtain ⟨yv₀, hyv0, hyv1⟩ := (sheaf_binary_exact (I.cocomplex.X 0) (U₀ ⊓ U₂) (U₁ ⊓ U₂)).2
    (y02 - (I.cocomplex.X 0).obj.map (homOfLE inf_le_left).op u0 - (I.ι.f 0).hom.app _ a)
    (y12 - (I.ι.f 0).hom.app _ b) (by
      have h1 : (I.cocomplex.X 0).obj.map (homOfLE inf_le_left).op y02 -
          (I.cocomplex.X 0).obj.map (homOfLE inf_le_right).op y12 =
          (I.cocomplex.X 0).obj.map (homOfLE (le_inf (inf_le_left.trans inf_le_left)
            (inf_le_right.trans inf_le_left))).op ((I.ι.f 0).hom.app _ w) +
          (I.cocomplex.X 0).obj.map (homOfLE inf_le_left).op ((I.ι.f 0).hom.app _ a) -
          (I.cocomplex.X 0).obj.map (homOfLE inf_le_right).op ((I.ι.f 0).hom.app _ b) := by
        have hsub : ∀ {W : Opens T} (x y : F.obj.obj (op W)),
            (I.ι.f 0).hom.app (op W) (x - y) =
              (I.ι.f 0).hom.app (op W) x - (I.ι.f 0).hom.app (op W) y := fun x y => map_sub _ x y
        have hadd : ∀ {W : Opens T} (x y : F.obj.obj (op W)),
            (I.ι.f 0).hom.app (op W) (x + y) =
              (I.ι.f 0).hom.app (op W) x + (I.ι.f 0).hom.app (op W) y := fun x y => map_add _ x y
        rw [← hnatι, ← hnatι, ← hnatι, ← hadd, ← hsub, ← hwab, hw']
      have hu0' : (I.cocomplex.X 0).obj.map (homOfLE (inf_le_left :
          U₀ ⊓ U₂ ⊓ (U₁ ⊓ U₂) ≤ U₀ ⊓ U₂)).op
          ((I.cocomplex.X 0).obj.map (homOfLE inf_le_left).op u0) =
          (I.cocomplex.X 0).obj.map (homOfLE (le_inf (inf_le_left.trans inf_le_left)
            (inf_le_right.trans inf_le_left))).op ((I.ι.f 0).hom.app _ w) := by
        rw [← hu0, resC, resC]
      rw [map_sub, map_sub, map_sub, hu0']
      exact eq_of_sub_eq_zero (by
        calc _ = ((I.cocomplex.X 0).obj.map (homOfLE inf_le_left).op y02 -
                  (I.cocomplex.X 0).obj.map (homOfLE inf_le_right).op y12) -
                 ((I.cocomplex.X 0).obj.map (homOfLE _).op ((I.ι.f 0).hom.app _ w) +
                  (I.cocomplex.X 0).obj.map (homOfLE inf_le_left).op ((I.ι.f 0).hom.app _ a) -
                  (I.cocomplex.X 0).obj.map (homOfLE inf_le_right).op ((I.ι.f 0).hom.app _ b)) :=
              by abel
          _ = 0 := by rw [h1, sub_self]))
  let yv : (I.cocomplex.X 0).obj.obj (op V) :=
    (I.cocomplex.X 0).obj.map (eqToHom hVeq).op yv₀
  refine ⟨xa, yv, hdxa, eq_of_sub_eq_zero ?_⟩
  let dlt := xv - ((I.cocomplex.X 1).obj.map (homOfLE inf_le_left).op xa +
    (I.cocomplex.d 0 1).hom.app (op V) yv)
  have hdlt0 : (I.cocomplex.X 1).obj.map (homOfLE h02V).op dlt = 0 := by
    have hyvr0 : (I.cocomplex.X 0).obj.map (homOfLE h02V).op yv =
        y02 - (I.cocomplex.X 0).obj.map (homOfLE inf_le_left).op u0 -
          (I.ι.f 0).hom.app _ a := (resEqL _ h02V hVeq yv₀).trans hyv0
    have hxar0 : (I.cocomplex.X 1).obj.map (homOfLE (h02V.trans inf_le_left)).op xa =
        (I.cocomplex.X 1).obj.map (homOfLE inf_le_left).op
          ((I.cocomplex.d 0 1).hom.app (op U₀) u0) := by
      rw [← hxa0]; exact (resC _ inf_le_left le_sup_left xa).symm
    have hsub1 : ∀ {P Q : Opens T} (h : P ≤ Q) (u v : (I.cocomplex.X 1).obj.obj (op Q)),
        (I.cocomplex.X 1).obj.map (homOfLE h).op (u - v) =
          (I.cocomplex.X 1).obj.map (homOfLE h).op u -
            (I.cocomplex.X 1).obj.map (homOfLE h).op v := fun _ u v => map_sub _ u v
    have hadd1 : ∀ {P Q : Opens T} (h : P ≤ Q) (u v : (I.cocomplex.X 1).obj.obj (op Q)),
        (I.cocomplex.X 1).obj.map (homOfLE h).op (u + v) =
          (I.cocomplex.X 1).obj.map (homOfLE h).op u +
            (I.cocomplex.X 1).obj.map (homOfLE h).op v := fun _ u v => map_add _ u v
    have hdsub : ∀ {P : Opens T} (u v : (I.cocomplex.X 0).obj.obj (op P)),
        (I.cocomplex.d 0 1).hom.app (op P) (u - v) =
          (I.cocomplex.d 0 1).hom.app (op P) u -
            (I.cocomplex.d 0 1).hom.app (op P) v := fun u v => map_sub _ u v
    dsimp only [dlt]
    rw [hsub1, hadd1, resC (I.cocomplex.X 1) h02V (inf_le_left : V ≤ A) xa,
      ← hnat 0 h02V yv, hxar0, hyvr0, hdsub, hdι _ a, sub_zero, hdsub, hy02,
      hnat 0 (inf_le_left : U₀ ⊓ U₂ ≤ U₀) u0, add_sub_cancel, sub_self]
  have hdlt1 : (I.cocomplex.X 1).obj.map (homOfLE h12V).op dlt = 0 := by
    have hyvr1 : (I.cocomplex.X 0).obj.map (homOfLE h12V).op yv =
        y12 - (I.ι.f 0).hom.app _ b := (resEqL _ h12V hVeq yv₀).trans hyv1
    have hxar1 : (I.cocomplex.X 1).obj.map
        (homOfLE (h12V.trans (inf_le_left : V ≤ A))).op xa = 0 := by
      have hle12A : U₁ ⊓ U₂ ≤ A := (inf_le_left : U₁ ⊓ U₂ ≤ U₁).trans le_sup_right
      have hmor : (homOfLE (h12V.trans (inf_le_left : V ≤ A)) : U₁ ⊓ U₂ ⟶ A) =
          homOfLE hle12A := Subsingleton.elim _ _
      refine (congr_arg (fun m : U₁ ⊓ U₂ ⟶ A => (I.cocomplex.X 1).obj.map m.op xa) hmor).trans ?_
      exact ((resC (I.cocomplex.X 1) (inf_le_left : U₁ ⊓ U₂ ≤ U₁)
        (le_sup_right : U₁ ≤ A) xa).symm.trans (by rw [hxa1, map_zero]))
    have hsub1 : ∀ {P Q : Opens T} (h : P ≤ Q) (u v : (I.cocomplex.X 1).obj.obj (op Q)),
        (I.cocomplex.X 1).obj.map (homOfLE h).op (u - v) =
          (I.cocomplex.X 1).obj.map (homOfLE h).op u -
            (I.cocomplex.X 1).obj.map (homOfLE h).op v := fun _ u v => map_sub _ u v
    have hadd1 : ∀ {P Q : Opens T} (h : P ≤ Q) (u v : (I.cocomplex.X 1).obj.obj (op Q)),
        (I.cocomplex.X 1).obj.map (homOfLE h).op (u + v) =
          (I.cocomplex.X 1).obj.map (homOfLE h).op u +
            (I.cocomplex.X 1).obj.map (homOfLE h).op v := fun _ u v => map_add _ u v
    have hdsub : ∀ {P : Opens T} (u v : (I.cocomplex.X 0).obj.obj (op P)),
        (I.cocomplex.d 0 1).hom.app (op P) (u - v) =
          (I.cocomplex.d 0 1).hom.app (op P) u -
            (I.cocomplex.d 0 1).hom.app (op P) v := fun u v => map_sub _ u v
    dsimp only [dlt]
    rw [hsub1, hadd1, resC (I.cocomplex.X 1) h12V (inf_le_left : V ≤ A) xa,
      ← hnat 0 h12V yv, hxar1, zero_add, hyvr1, hdsub, hdι _ b, sub_zero, hy12, sub_self]
  have hbin : ∀ (G : AbSh T) {W W₁ W₂ : Opens T} (hW : W = W₁ ⊔ W₂)
      (h₁ : W₁ ≤ W) (h₂ : W₂ ≤ W) (z : G.obj.obj (op W)),
      G.obj.map (homOfLE h₁).op z = 0 → G.obj.map (homOfLE h₂).op z = 0 → z = 0 := by
    rintro G _ W₁ W₂ rfl h₁ h₂ z hz₁ hz₂
    exact (sheaf_binary_exact G W₁ W₂).1 z hz₁ hz₂
  exact hbin (I.cocomplex.X 1) hVeq h02V h12V dlt hdlt0 hdlt1

lemma mv_three_open_isZero_succ {T : Type u} [TopologicalSpace T] (F : AbSh T)
    (U₀ U₁ U₂ : Opens T)
    (h0 : ∀ n, IsZero (openH F U₀ (n + 1)))
    (h1 : ∀ n, IsZero (openH F U₁ (n + 1)))
    (h2 : ∀ n, IsZero (openH F U₂ (n + 1)))
    (h01 : ∀ n, IsZero (openH F (U₀ ⊓ U₁) (n + 1)))
    (h02 : ∀ n, IsZero (openH F (U₀ ⊓ U₂) (n + 1)))
    (h12 : ∀ n, IsZero (openH F (U₁ ⊓ U₂) (n + 1)))
    (h012 : ∀ n, IsZero (openH F (U₀ ⊓ U₂ ⊓ (U₁ ⊓ U₂)) (n + 1)))
    (hH0_surj : ∀ (s02 : F.obj.obj (op (U₀ ⊓ U₂))) (s12 : F.obj.obj (op (U₁ ⊓ U₂))),
      F.obj.map (homOfLE inf_le_left).op s02 =
        F.obj.map (homOfLE (inf_le_right : U₀ ⊓ U₂ ⊓ (U₁ ⊓ U₂) ≤ U₁ ⊓ U₂)).op s12 →
      ∃ s2 : F.obj.obj (op U₂),
        F.obj.map (homOfLE inf_le_right).op s2 = s02 ∧
        F.obj.map (homOfLE inf_le_right).op s2 = s12)
    (hcoker_inj : ∀ w : F.obj.obj (op (U₀ ⊓ U₁)),
      (∃ (a : F.obj.obj (op (U₀ ⊓ U₂))) (b : F.obj.obj (op (U₁ ⊓ U₂))),
        F.obj.map (homOfLE (le_inf (inf_le_left.trans inf_le_left)
          (inf_le_right.trans inf_le_left))).op w =
        F.obj.map (homOfLE inf_le_left).op a - F.obj.map (homOfLE inf_le_right).op b) →
      ∃ (a : F.obj.obj (op U₀)) (b : F.obj.obj (op U₁)),
        w = F.obj.map (homOfLE inf_le_left).op a - F.obj.map (homOfLE inf_le_right).op b)
    (hcoker_surj : ∀ w' : F.obj.obj (op (U₀ ⊓ U₂ ⊓ (U₁ ⊓ U₂))),
      ∃ (w : F.obj.obj (op (U₀ ⊓ U₁)))
        (a : F.obj.obj (op (U₀ ⊓ U₂))) (b : F.obj.obj (op (U₁ ⊓ U₂))),
        w' = F.obj.map (homOfLE (le_inf (inf_le_left.trans inf_le_left)
              (inf_le_right.trans inf_le_left))).op w +
            F.obj.map (homOfLE inf_le_left).op a -
            F.obj.map (homOfLE inf_le_right).op b) :
    ∀ n : ℕ, IsZero (openH F (U₀ ⊔ U₁ ⊔ U₂) (n + 1)) := by
  let A := U₀ ⊔ U₁
  let V := A ⊓ U₂
  have hVeq : V = (U₀ ⊓ U₂) ⊔ (U₁ ⊓ U₂) := inf_sup_right U₀ U₁ U₂
  have hA_hi : ∀ p, IsZero (openH F A (p + 2)) := fun p =>
    mv_isZero_succ F U₀ U₁ p (h0 (p + 1)) (h1 (p + 1)) (h01 p)
  have hV_hi : ∀ p, IsZero (openH F V (p + 2)) := fun p => by
    rw [hVeq]; exact mv_isZero_succ F (U₀ ⊓ U₂) (U₁ ⊓ U₂) p (h02 (p + 1)) (h12 (p + 1)) (h012 p)
  have resC : ∀ (G : AbSh T) {P Q R : Opens T} (h₁ : P ≤ Q) (h₂ : Q ≤ R)
      (z : G.obj.obj (op R)),
      G.obj.map (homOfLE h₁).op (G.obj.map (homOfLE h₂).op z) =
        G.obj.map (homOfLE (h₁.trans h₂)).op z := fun G {_ _ _} h₁ h₂ z => by
    rw [← AddCommGrpCat.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]
  have resEqL : ∀ (G : AbSh T) {P Q R : Opens T} (h₁ : P ≤ Q) (h₂ : Q = R)
      (z : G.obj.obj (op R)),
      G.obj.map (homOfLE h₁).op (G.obj.map (eqToHom h₂).op z) =
        G.obj.map (homOfLE (by cases h₂; exact h₁)).op z := fun G {_ _ _} h₁ h₂ z => by
    cases h₂; rw [eqToHom_refl, op_id, G.obj.map_id]; rfl
  let I := InjectiveResolution.of F
  have hnat : ∀ (k : ℕ) {P Q : Opens T} (h : P ≤ Q) (z : (I.cocomplex.X k).obj.obj (op Q)),
      (I.cocomplex.d k (k + 1)).hom.app (op P) ((I.cocomplex.X k).obj.map (homOfLE h).op z) =
      (I.cocomplex.X (k + 1)).obj.map (homOfLE h).op
        ((I.cocomplex.d k (k + 1)).hom.app (op Q) z) := fun k {_ _} h z =>
    congr_arg (fun l => l z) ((I.cocomplex.d k (k + 1)).hom.naturality (homOfLE h).op)
  have hnatι : ∀ {P Q : Opens T} (h : P ≤ Q) (z : F.obj.obj (op Q)),
      (I.ι.f 0).hom.app (op P) (F.obj.map (homOfLE h).op z) =
      (I.cocomplex.X 0).obj.map (homOfLE h).op ((I.ι.f 0).hom.app (op Q) z) := fun {_ _} h z =>
    congr_arg (fun l => l z) ((I.ι.f 0).hom.naturality (homOfLE h).op)
  have hdι : ∀ (P : Opens T) (z : F.obj.obj (op P)),
      (I.cocomplex.d 0 1).hom.app (op P) ((I.ι.f 0).hom.app (op P) z) = 0 := fun P z =>
    congr_arg (fun l : F ⟶ I.cocomplex.X 1 => l.hom.app (op P) z) I.ι_f_zero_comp_complex_d
  have hdd : ∀ (k : ℕ) (P : Opens T) (z : (I.cocomplex.X k).obj.obj (op P)),
      (I.cocomplex.d (k + 1) (k + 2)).hom.app (op P)
        ((I.cocomplex.d k (k + 1)).hom.app (op P) z) = 0 := fun k P z =>
    congr_arg (fun l : I.cocomplex.X k ⟶ I.cocomplex.X (k + 2) => l.hom.app (op P) z)
      (I.cocomplex.d_comp_d k (k + 1) (k + 2))
  have h02V : U₀ ⊓ U₂ ≤ V := inf_le_inf_right U₂ le_sup_left
  have h12V : U₁ ⊓ U₂ ≤ V := inf_le_inf_right U₂ le_sup_right
  have hA1_inj : ∀ x : (I.cocomplex.X 1).obj.obj (op A),
      (I.cocomplex.d 1 2).hom.app (op A) x = 0 →
      (∃ yv : (I.cocomplex.X 0).obj.obj (op V),
        (I.cocomplex.d 0 1).hom.app (op V) yv =
          (I.cocomplex.X 1).obj.map (homOfLE inf_le_left).op x) →
      ∃ ya : (I.cocomplex.X 0).obj.obj (op A),
        (I.cocomplex.d 0 1).hom.app (op A) ya = x :=
    mv_three_open_aux_inj I U₀ U₁ U₂ (h0 0) (h1 0) hcoker_inj
  have hA1_surj : ∀ xv : (I.cocomplex.X 1).obj.obj (op V),
      (I.cocomplex.d 1 2).hom.app (op V) xv = 0 →
      ∃ (xa : (I.cocomplex.X 1).obj.obj (op A)) (yv : (I.cocomplex.X 0).obj.obj (op V)),
        (I.cocomplex.d 1 2).hom.app (op A) xa = 0 ∧
        xv = (I.cocomplex.X 1).obj.map (homOfLE inf_le_left).op xa +
          (I.cocomplex.d 0 1).hom.app (op V) yv :=
    mv_three_open_aux_surj I U₀ U₁ U₂ (h02 0) (h12 0) hcoker_surj
  intro n
  cases n with
  | zero =>
    rw [isZero_openH_iff I (A ⊔ U₂) 1]
    intro x hx
    obtain ⟨y2, hy2⟩ := (isZero_openH_iff I U₂ 1).mp (h2 0) _ (by rw [hnat 1 le_sup_right, hx, map_zero])
    obtain ⟨ya, hya⟩ := hA1_inj ((I.cocomplex.X 1).obj.map (homOfLE le_sup_left).op x)
      (by rw [hnat 1 le_sup_left, hx, map_zero])
      ⟨(I.cocomplex.X 0).obj.map (homOfLE inf_le_right).op y2,
        by rw [hnat 0 inf_le_right, hy2, resC, resC]⟩
    obtain ⟨sv, hsv⟩ := (evalCpx_zero_exact I V).2
      ((I.cocomplex.X 0).obj.map (homOfLE inf_le_left).op ya -
       (I.cocomplex.X 0).obj.map (homOfLE inf_le_right).op y2)
      (by rw [map_sub, hnat 0, hnat 0, hya, hy2, resC, resC, sub_self])
    obtain ⟨s2, hs02, hs12⟩ := hH0_surj (F.obj.map (homOfLE h02V).op sv)
      (F.obj.map (homOfLE h12V).op sv) (by rw [resC, resC])
    have hs2v : F.obj.map (homOfLE (inf_le_right : V ≤ U₂)).op s2 = sv := by
      have h0' : F.obj.map (eqToHom hVeq.symm).op
          (F.obj.map (homOfLE (inf_le_right : V ≤ U₂)).op s2 - sv) = 0 :=
        (sheaf_binary_exact F (U₀ ⊓ U₂) (U₁ ⊓ U₂)).1 _
          (by rw [resEqL _ le_sup_left hVeq.symm, map_sub, resC, hs02, sub_self])
          (by rw [resEqL _ le_sup_right hVeq.symm, map_sub, resC, hs12, sub_self])
      apply eq_of_sub_eq_zero
      have hb' := congr_arg (F.obj.map (eqToHom hVeq).op) h0'
      rw [map_zero, ← AddCommGrpCat.comp_apply, ← Functor.map_comp, ← op_comp, eqToHom_trans,
        eqToHom_refl, op_id, F.obj.map_id] at hb'
      exact hb'
    obtain ⟨y, hyL, hyR⟩ := (sheaf_binary_exact (I.cocomplex.X 0) A U₂).2
      ya (y2 + (I.ι.f 0).hom.app _ s2)
      (by rw [map_add, ← hnatι inf_le_right, hs2v, hsv]; abel)
    refine ⟨y, eq_of_sub_eq_zero ((sheaf_binary_exact (I.cocomplex.X 1) A U₂).1 _ ?_ ?_)⟩
    · rw [map_sub, ← hnat 0 le_sup_left, hyL, hya, sub_self]
    · rw [map_sub, ← hnat 0 le_sup_right, hyR, map_add, hdι, add_zero, hy2, sub_self]
  | succ m =>
    cases m with
    | zero =>
      rw [isZero_openH_iff I (A ⊔ U₂) 2]
      intro x hx
      obtain ⟨ya, hya⟩ := (isZero_openH_iff I A 2).mp (hA_hi 0) _
        (by rw [hnat 2 le_sup_left, hx, map_zero])
      obtain ⟨y2, hy2⟩ := (isZero_openH_iff I U₂ 2).mp (h2 1) _
        (by rw [hnat 2 le_sup_right, hx, map_zero])
      obtain ⟨xa, yv, hdxa, hxv⟩ := hA1_surj
        ((I.cocomplex.X 1).obj.map (homOfLE inf_le_left).op ya -
         (I.cocomplex.X 1).obj.map (homOfLE inf_le_right).op y2)
        (by rw [map_sub, hnat 1, hnat 1, hya, hy2, resC, resC, sub_self])
      obtain ⟨u2, hu2⟩ := injective_map_surjective (I.cocomplex.X 0) (inf_le_right : V ≤ U₂) yv
      obtain ⟨y, hyL, hyR⟩ := (sheaf_binary_exact (I.cocomplex.X 1) A U₂).2
        (ya - xa) (y2 + (I.cocomplex.d 0 1).hom.app _ u2)
        (by rw [map_sub, map_add, ← hnat 0 inf_le_right, hu2]
            exact eq_of_sub_eq_zero (by
              calc _ = ((I.cocomplex.X 1).obj.map (homOfLE inf_le_left).op ya -
                        (I.cocomplex.X 1).obj.map (homOfLE inf_le_right).op y2) -
                       ((I.cocomplex.X 1).obj.map (homOfLE inf_le_left).op xa +
                        (I.cocomplex.d 0 1).hom.app (op V) yv) := by abel
                _ = 0 := by rw [← hxv, sub_self]))
      refine ⟨y, eq_of_sub_eq_zero ((sheaf_binary_exact (I.cocomplex.X 2) A U₂).1 _ ?_ ?_)⟩
      · rw [map_sub, ← hnat 1 le_sup_left, hyL, map_sub, hdxa, sub_zero, hya, sub_self]
      · rw [map_sub, ← hnat 1 le_sup_right, hyR, map_add, hdd, add_zero, hy2, sub_self]
    | succ q => exact mv_isZero_succ F A U₂ (q + 1) (hA_hi (q + 1)) (h2 (q + 2)) (hV_hi q)

theorem isZero_higherDirectImage_of_basis {X Y : Scheme.{u}} (f : X ⟶ Y) (L : X.Modules)
    {ℬ : Set (Opens Y)} (hℬ : Opens.IsBasis ℬ) (i : ℕ)
    (hvan : ∀ V ∈ ℬ, IsZero (openH (toAbSheaf L) ((Opens.map f.base).obj V) i)) :
    IsZero (higherDirectImage f L i) := by
  let I := InjectiveResolution.of (toAbSheaf L)
  let C : CochainComplex (AbSh Y) ℕ :=
    ((abPushforward f).mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  have hiso : higherDirectImage f L i ≅ C.homology i :=
    I.isoRightDerivedObj (abPushforward f) i
  refine IsZero.of_iso ?_ hiso
  rw [IsZero.iff_id_eq_zero]
  -- Show `C.homology i` has trivial sections on every open `W : Opens Y`!
  suffices hall : ∀ W : Opens Y, ∀ s : (C.homology i).obj.obj (op W), s = 0 by
    apply ObjectProperty.hom_ext
    ext W s; exact hall W.unop s
  intro W s
  -- `C.homologyπ i : C.cycles i ⟶ C.homology i` is an epimorphism of sheaves, hence locally
  -- surjective; refine to `V ∈ ℬ` where cycles = boundaries by `hvan V`!
  have : Sheaf.IsLocallySurjective (C.homologyπ i) :=
    (Sheaf.isLocallySurjective_iff_epi' (φ := C.homologyπ i)).mpr inferInstance
  refine sheaf_section_ext (C.homology i) s 0 fun y hy => ?_
  obtain ⟨W₀, fW₀, ⟨c₀, hc₀⟩, hyW₀⟩ :=
    Presheaf.imageSieve_mem (Opens.grothendieckTopology Y) (C.homologyπ i).hom s y hy
  obtain ⟨V, hVℬ, hyV, hVW₀⟩ := Opens.isBasis_iff_nbhd.mp hℬ hyW₀
  refine ⟨V, hVW₀.trans (leOfHom fW₀), hyV, ?_⟩
  rw [map_zero]
  let cV : (C.cycles i).obj.obj (op V) := (C.cycles i).obj.map (homOfLE hVW₀).op c₀
  have hcV : (C.homologyπ i).hom.app (op V) cV =
      (C.homology i).obj.map (homOfLE (hVW₀.trans (leOfHom fW₀))).op s := by
    have hn : (C.homologyπ i).hom.app (op V) cV =
        (C.homology i).obj.map (homOfLE hVW₀).op ((C.homologyπ i).hom.app (op W₀) c₀) :=
      congr_arg (fun k => k c₀)
        ((C.homologyπ i).hom.naturality (homOfLE hVW₀).op)
    rw [hn, hc₀, ← AddCommGrpCat.comp_apply, ← Functor.map_comp, ← op_comp]; rfl
  rw [← hcV]
  let xV : (I.cocomplex.X i).obj.obj (op ((Opens.map f.base).obj V)) :=
    (C.iCycles i).hom.app (op V) cV
  have hdxV : (I.cocomplex.d i (i + 1)).hom.app (op ((Opens.map f.base).obj V)) xV = 0 :=
    congr_arg (fun k : C.cycles i ⟶ C.X (i + 1) => k.hom.app (op V) cV) (C.iCycles_d i (i + 1))
  have hmono_i : Function.Injective ((C.iCycles i).hom.app (op V)) :=
    (AddCommGrpCat.mono_iff_injective _).mp (Functor.map_mono (evalSh V) (C.iCycles i))
  cases i with
  | zero =>
    have hx0 : xV = 0 := (isZero_openH_iff I _ 0).mp (hvan V hVℬ) xV hdxV
    have hc0 : cV = 0 := hmono_i (by rwa [map_zero])
    rw [hc0, map_zero]
  | succ p =>
    obtain ⟨bV, hbV⟩ := (isZero_openH_iff I _ (p + 1)).mp (hvan V hVℬ) xV hdxV
    have hto : (C.toCycles p (p + 1)).hom.app (op V) bV = cV := hmono_i (by
      have := congr_arg (fun k => k.hom.app (op V) bV) (C.toCycles_i p (p + 1))
      exact this.trans hbV)
    rw [← hto]
    exact congr_arg (fun k : C.X p ⟶ C.homology (p + 1) => k.hom.app (op V) bV)
      (C.toCycles_comp_homologyπ p (p + 1))

open scoped TensorProduct

/-! ### Part B: Explicit non-flat projective blow-up `f : X = Proj (𝒜 k) ⟶ Y = Spec (𝒜 k 0)` -/

section Counterexample

abbrev P4 (k : Type u) [Field k] := MvPolynomial (Fin 4) k

def goodExp (e : Fin 4 →₀ ℕ) : Prop :=
  e 2 ≤ 2 * e 3 ∧ e 3 ≤ e 0 + e 1 + e 2

lemma goodExp_zero : goodExp 0 := by simp [goodExp]

lemma goodExp_add {e₁ e₂ : Fin 4 →₀ ℕ} (h₁ : goodExp e₁) (h₂ : goodExp e₂) :
    goodExp (e₁ + e₂) := by
  change (e₁ + e₂) 2 ≤ 2 * (e₁ + e₂) 3 ∧ (e₁ + e₂) 3 ≤ (e₁ + e₂) 0 + (e₁ + e₂) 1 + (e₁ + e₂) 2
  dsimp [goodExp] at h₁ h₂; simp only [Finsupp.add_apply]; omega

noncomputable def mkExp (a b c d : ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c + Finsupp.single 3 d

lemma mkExp_apply (a b c d : ℕ) :
    mkExp a b c d 0 = a ∧ mkExp a b c d 1 = b ∧ mkExp a b c d 2 = c ∧ mkExp a b c d 3 = d := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [mkExp, Finsupp.add_apply, Finsupp.single_apply, Fin.isValue,
      if_true, if_false, add_zero, zero_add,
      show (0 : Fin 4) ≠ 1 by omega, show (0 : Fin 4) ≠ 2 by omega, show (0 : Fin 4) ≠ 3 by omega,
      show (1 : Fin 4) ≠ 0 by omega, show (1 : Fin 4) ≠ 2 by omega, show (1 : Fin 4) ≠ 3 by omega,
      show (2 : Fin 4) ≠ 0 by omega, show (2 : Fin 4) ≠ 1 by omega, show (2 : Fin 4) ≠ 3 by omega,
      show (3 : Fin 4) ≠ 0 by omega, show (3 : Fin 4) ≠ 1 by omega, show (3 : Fin 4) ≠ 2 by omega]

lemma mkExp_eq_of (e : Fin 4 →₀ ℕ) : mkExp (e 0) (e 1) (e 2) (e 3) = e := by
  ext i; obtain ⟨h0, h1, h2, h3⟩ := mkExp_apply (e 0) (e 1) (e 2) (e 3)
  fin_cases i; exact h0; exact h1; exact h2; exact h3

lemma mkExp_add (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℕ) :
    mkExp a₁ b₁ c₁ d₁ + mkExp a₂ b₂ c₂ d₂ =
      mkExp (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) (d₁ + d₂) := by
  ext i
  obtain ⟨l0, l1, l2, l3⟩ := mkExp_apply a₁ b₁ c₁ d₁
  obtain ⟨r0, r1, r2, r3⟩ := mkExp_apply a₂ b₂ c₂ d₂
  obtain ⟨s0, s1, s2, s3⟩ := mkExp_apply (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) (d₁ + d₂)
  simp only [Finsupp.add_apply]
  fin_cases i <;> simp_all

lemma goodExp_mkExp {a b c d : ℕ} (h1 : c ≤ 2 * d) (h2 : d ≤ a + b + c) :
    goodExp (mkExp a b c d) := by
  obtain ⟨e0, e1, e2, e3⟩ := mkExp_apply a b c d
  exact ⟨by rw [e2, e3]; exact h1, by rw [e0, e1, e2, e3]; exact h2⟩

/-- The graded blow-up subalgebra `k[x, y, x w, y w, t w, t² w] ⊆ k[x, y, t, w]`. -/
noncomputable def SRing (k : Type u) [Field k] : Subalgebra k (P4 k) where
  carrier := { p : P4 k | ∀ e ∈ p.support, goodExp e }
  zero_mem' := by simp
  one_mem' e he := by
    have : e = 0 := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset he)
    subst this; exact goodExp_zero
  add_mem' {p q} hp hq e he := by
    rcases Finset.mem_union.mp (MvPolynomial.support_add he) with h | h
    · exact hp e h
    · exact hq e h
  mul_mem' {p q} hp hq e he := by
    classical
    obtain ⟨e₁, he₁, e₂, he₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q he)
    exact goodExp_add (hp e₁ he₁) (hq e₂ he₂)
  algebraMap_mem' c e he := by
    change e ∈ (MvPolynomial.monomial 0 c : P4 k).support at he
    have : e = 0 := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset he)
    subst this; exact goodExp_zero

lemma monomial_mem_SRing {k : Type u} [Field k] {e : Fin 4 →₀ ℕ} (he : goodExp e) (c : k) :
    MvPolynomial.monomial e c ∈ SRing k := fun e' he' => by
  have : e' = e := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset he')
  rwa [this]

/-- The `w`-degree (`e 3`) homogeneous submodules `𝒜 k n ⊆ SRing k`. -/
noncomputable def 𝒜 (k : Type u) [Field k] (n : ℕ) : Submodule k (SRing k) where
  carrier := { p : SRing k | ∀ e ∈ p.1.support, e 3 = n }
  zero_mem' := by intro e he; simp at he
  add_mem' {p q} hp hq e he := by
    rcases Finset.mem_union.mp (MvPolynomial.support_add he) with h | h
    · exact hp e h
    · exact hq e h
  smul_mem' c p hp e he := by
    change e ∈ (c • p.1).support at he
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_smul, smul_eq_mul] at he
    exact hp e (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul he))

lemma monomial_mem_𝒜 {k : Type u} [Field k] {e : Fin 4 →₀ ℕ} (he : goodExp e) (c : k)
    {n : ℕ} (hn : e 3 = n) :
    (⟨MvPolynomial.monomial e c, monomial_mem_SRing he c⟩ : SRing k) ∈ 𝒜 k n := fun e' he' => by
  have : e' = e := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset he')
  rw [this, hn]

noncomputable instance gradedMonoid_𝒜 (k : Type u) [Field k] : SetLike.GradedMonoid (𝒜 k) where
  one_mem e he := by
    change e ∈ (MvPolynomial.monomial 0 (1 : k) : P4 k).support at he
    have : e = 0 := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset he)
    simp [this]
  mul_mem {m n p q} hp hq e he := by
    change e ∈ (p.1 * q.1).support at he
    classical
    obtain ⟨e₁, he₁, e₂, he₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p.1 q.1 he)
    rw [Finsupp.add_apply, hp e₁ he₁, hq e₂ he₂]

noncomputable def projS (k : Type u) [Field k] (n : ℕ) (p : SRing k) : 𝒜 k n :=
  ⟨⟨∑ e ∈ p.1.support.filter (fun e => e 3 = n), MvPolynomial.monomial e (MvPolynomial.coeff e p.1),
    fun e he => by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at he
      obtain ⟨e', he', hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
      rw [MvPolynomial.coeff_monomial] at hne
      split_ifs at hne with h; · subst h; exact p.2 e' (Finset.mem_filter.mp he').1
      · exact (hne rfl).elim⟩,
    fun e he => by
      change e ∈ (∑ e' ∈ p.1.support.filter (fun e' => e' 3 = n),
        MvPolynomial.monomial e' (MvPolynomial.coeff e' p.1)).support at he
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at he
      obtain ⟨e', he', hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
      rw [MvPolynomial.coeff_monomial] at hne
      split_ifs at hne with h; · subst h; exact (Finset.mem_filter.mp he').2
      · exact (hne rfl).elim⟩

lemma coeff_projS {k : Type u} [Field k] (n : ℕ) (p : SRing k) (e : Fin 4 →₀ ℕ) :
    MvPolynomial.coeff e (projS k n p).1.1 =
      if e 3 = n then MvPolynomial.coeff e p.1 else 0 := by
  classical
  change MvPolynomial.coeff e (∑ e' ∈ p.1.support.filter (fun e' => e' 3 = n),
    MvPolynomial.monomial e' (MvPolynomial.coeff e' p.1)) = _
  rw [MvPolynomial.coeff_sum]
  split_ifs with hn
  · by_cases hmem : e ∈ p.1.support
    · rw [Finset.sum_eq_single e]
      · simp [MvPolynomial.coeff_monomial]
      · intro b _ hbe; simp [MvPolynomial.coeff_monomial, hbe]
      · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨hmem, hn⟩)).elim
    · rw [MvPolynomial.notMem_support_iff.mp hmem]
      refine Finset.sum_eq_zero fun b hb => ?_
      have hbe : b ≠ e := fun h => hmem (h ▸ (Finset.mem_filter.mp hb).1)
      simp [MvPolynomial.coeff_monomial, hbe]
  · refine Finset.sum_eq_zero fun b hb => ?_
    have hbe : b ≠ e := fun h => hn (h ▸ (Finset.mem_filter.mp hb).2)
    simp [MvPolynomial.coeff_monomial, hbe]

noncomputable def decompFun (k : Type u) [Field k] (p : SRing k) :
    DirectSum ℕ fun n => 𝒜 k n := by
  classical
  exact ∑ n ∈ p.1.support.image (fun e => e 3), DirectSum.of (fun n => 𝒜 k n) n (projS k n p)

lemma decompFun_apply {k : Type u} [Field k] (p : SRing k) (n : ℕ) :
    decompFun k p n = projS k n p := by
  classical
  dsimp [decompFun]
  rw [DFinsupp.finsetSum_apply]
  by_cases him : n ∈ p.1.support.image (fun e => e 3)
  · rw [Finset.sum_eq_single n]
    · simp [DirectSum.of_eq_same]
    · intro m _ hmn; rw [DirectSum.of_eq_of_ne _ _ _ hmn.symm]
    · intro hnot; exact (hnot him).elim
  · rw [Finset.sum_eq_zero fun m hm =>
      DirectSum.of_eq_of_ne _ _ _ (fun h => him (by rwa [h]))]
    apply Subtype.ext; apply Subtype.ext; ext e
    change (0 : k) = _; rw [coeff_projS]; split_ifs with hn
    · symm; refine MvPolynomial.notMem_support_iff.mp fun he =>
        him (Finset.mem_image.mpr ⟨e, he, hn⟩)
    · rfl

noncomputable instance decomposition_𝒜 (k : Type u) [Field k] :
    DirectSum.Decomposition (𝒜 k) where
  decompose' := decompFun k
  left_inv p := by
    classical
    apply Subtype.ext; ext e
    dsimp [decompFun]
    rw [map_sum]
    simp only [DirectSum.coeAddMonoidHom_of]
    rw [show ((∑ x ∈ p.1.support.image (fun e => e 3), (projS k x p : SRing k)).1 : P4 k) =
      ∑ x ∈ p.1.support.image (fun e => e 3), (projS k x p).1.1 from
        AddSubmonoidClass.coe_finsetSum _ _, MvPolynomial.coeff_sum]
    by_cases hmem : e ∈ p.1.support
    · have him : e 3 ∈ p.1.support.image (fun e => e 3) := Finset.mem_image_of_mem _ hmem
      rw [Finset.sum_eq_single (e 3)]
      · rw [coeff_projS, if_pos rfl]
      · intro n _ hne; rw [coeff_projS, if_neg hne.symm]
      · intro hnot; exact (hnot him).elim
    · rw [MvPolynomial.notMem_support_iff.mp hmem]
      exact Finset.sum_eq_zero fun n _ => by
        rw [coeff_projS, MvPolynomial.notMem_support_iff.mp hmem, ite_self]
  right_inv x := by
    classical
    refine DFinsupp.ext fun n => Subtype.ext (Subtype.ext (MvPolynomial.ext _ _ fun e => ?_))
    rw [decompFun_apply, coeff_projS]
    induction x using DirectSum.induction_on with
    | zero => simp
    | of m a =>
      rw [DirectSum.coeAddMonoidHom_of]
      by_cases hmn : m = n
      · subst hmn; rw [DirectSum.of_eq_same]
        split_ifs with hn
        · rfl
        · symm; refine MvPolynomial.notMem_support_iff.mp fun he => hn (a.2 e he)
      · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hmn)]
        change _ = (0 : k)
        split_ifs with hn
        · refine MvPolynomial.notMem_support_iff.mp fun he => hmn ((a.2 e he).symm.trans hn)
        · rfl
    | add x₁ x₂ ih₁ ih₂ =>
      simp only [map_add, DirectSum.add_apply]
      change (if e 3 = n then MvPolynomial.coeff e
        ((DirectSum.coeAddMonoidHom (𝒜 k) x₁).1 + (DirectSum.coeAddMonoidHom (𝒜 k) x₂).1) else 0) =
        MvPolynomial.coeff e ((x₁ n).1.1 + (x₂ n).1.1)
      rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, ← ih₁, ← ih₂]
      split_ifs <;> simp

noncomputable instance gradedAlgebra_𝒜 (k : Type u) [Field k] : GradedAlgebra (𝒜 k) where

noncomputable def mkS (k : Type u) [Field k] (a b c d : ℕ)
    (h1 : c ≤ 2 * d) (h2 : d ≤ a + b + c) : SRing k :=
  ⟨MvPolynomial.monomial (mkExp a b c d) 1, monomial_mem_SRing (goodExp_mkExp h1 h2) 1⟩

lemma mkS_mem_𝒜 (k : Type u) [Field k] (a b c d : ℕ) (h1 : c ≤ 2 * d) (h2 : d ≤ a + b + c) :
    mkS k a b c d h1 h2 ∈ 𝒜 k d :=
  monomial_mem_𝒜 (goodExp_mkExp h1 h2) 1 (mkExp_apply a b c d).2.2.2

lemma mkS_ne_zero (k : Type u) [Field k] (a b c d : ℕ) (h1 : c ≤ 2 * d) (h2 : d ≤ a + b + c) :
    mkS k a b c d h1 h2 ≠ 0 := by
  intro h
  have := congr_arg (fun p : SRing k => MvPolynomial.coeff (mkExp a b c d) p.1) h
  simp [mkS] at this

lemma mkS_mul (k : Type u) [Field k] (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℕ)
    (h1 : c₁ ≤ 2 * d₁) (h2 : d₁ ≤ a₁ + b₁ + c₁)
    (g1 : c₂ ≤ 2 * d₂) (g2 : d₂ ≤ a₂ + b₂ + c₂) :
    mkS k a₁ b₁ c₁ d₁ h1 h2 * mkS k a₂ b₂ c₂ d₂ g1 g2 =
      mkS k (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) (d₁ + d₂) (by omega) (by omega) := by
  apply Subtype.ext
  change MvPolynomial.monomial _ (1 : k) * MvPolynomial.monomial _ 1 = MvPolynomial.monomial _ 1
  rw [MvPolynomial.monomial_mul, mul_one, mkExp_add]

lemma mkS_pow (k : Type u) [Field k] (n a b c d : ℕ) (h1 : c ≤ 2 * d) (h2 : d ≤ a + b + c) :
    mkS k a b c d h1 h2 ^ n = mkS k (n * a) (n * b) (n * c) (n * d)
      (by have := Nat.mul_le_mul_left n h1; linarith)
      (by have := Nat.mul_le_mul_left n h2; linarith) := by
  induction n with
  | zero =>
    apply Subtype.ext; simp only [Nat.zero_mul]; change (1 : P4 k) = MvPolynomial.monomial _ 1
    have : mkExp 0 0 0 0 = 0 := by ext i; simp [mkExp]
    rw [this]; rfl
  | succ n ih =>
    rw [pow_succ, ih, mkS_mul]; apply Subtype.ext; dsimp [mkS]
    refine congr_arg (fun f => MvPolynomial.monomial f 1) (Finsupp.ext fun i => ?_)
    obtain ⟨a0, a1, a2, a3⟩ := mkExp_apply (n * a + a) (n * b + b) (n * c + c) (n * d + d)
    obtain ⟨b0, b1, b2, b3⟩ := mkExp_apply ((n + 1) * a) ((n + 1) * b) ((n + 1) * c) ((n + 1) * d)
    fin_cases i
    · change mkExp _ _ _ _ 0 = mkExp _ _ _ _ 0; rw [a0, b0]; ring
    · change mkExp _ _ _ _ 1 = mkExp _ _ _ _ 1; rw [a1, b1]; ring
    · change mkExp _ _ _ _ 2 = mkExp _ _ _ _ 2; rw [a2, b2]; ring
    · change mkExp _ _ _ _ 3 = mkExp _ _ _ _ 3; rw [a3, b3]; ring

noncomputable def xZero (k : Type u) [Field k] : 𝒜 k 0 :=
  ⟨mkS k 1 0 0 0 (by omega) (by omega), mkS_mem_𝒜 k 1 0 0 0 _ _⟩

noncomputable def yZero (k : Type u) [Field k] : 𝒜 k 0 :=
  ⟨mkS k 0 1 0 0 (by omega) (by omega), mkS_mem_𝒜 k 0 1 0 0 _ _⟩

noncomputable def sGen (k : Type u) [Field k] : Fin 4 → SRing k
  | 0 => mkS k 1 0 0 1 (by omega) (by omega)
  | 1 => mkS k 0 1 0 1 (by omega) (by omega)
  | 2 => mkS k 0 0 1 1 (by omega) (by omega)
  | 3 => mkS k 0 0 2 1 (by omega) (by omega)

lemma sGen_mem_𝒜 (k : Type u) [Field k] (j : Fin 4) : sGen k j ∈ 𝒜 k 1 := by
  fin_cases j <;> exact mkS_mem_𝒜 k _ _ _ 1 (by omega) (by omega)

lemma sGen_ne_zero (k : Type u) [Field k] (j : Fin 4) : sGen k j ≠ 0 := by
  fin_cases j <;> exact mkS_ne_zero k _ _ _ 1 (by omega) (by omega)

lemma mem_𝒜_zero_exp {k : Type u} [Field k] (r : 𝒜 k 0) {e : Fin 4 →₀ ℕ} (he : e ∈ r.1.1.support) :
    e 2 = 0 ∧ e 3 = 0 := by
  have h3 : e 3 = 0 := r.2 e he
  have hg : goodExp e := r.1.2 e he
  exact ⟨by dsimp [goodExp] at hg; omega, h3⟩

lemma adjoin_𝒜_zero (k : Type u) [Field k] :
    Algebra.adjoin k ({xZero k, yZero k} : Set (𝒜 k 0)) = ⊤ := by
  rw [eq_top_iff]; rintro r _
  have hsum : r = ∑ e ∈ r.1.1.support,
      MvPolynomial.coeff e r.1.1 • (xZero k ^ e 0 * yZero k ^ e 1) := by
    apply Subtype.ext; apply Subtype.ext
    conv_lhs => rw [r.1.1.as_sum]
    have hrhs : ((∑ e ∈ r.1.1.support,
        MvPolynomial.coeff e r.1.1 • (xZero k ^ e 0 * yZero k ^ e 1) : 𝒜 k 0).1.1 : P4 k) =
        ∑ e ∈ r.1.1.support, MvPolynomial.coeff e r.1.1 •
          ((xZero k : SRing k) ^ e 0 * (yZero k : SRing k) ^ e 1).1 := by
      have h1 : ((∑ e ∈ r.1.1.support,
          MvPolynomial.coeff e r.1.1 • (xZero k ^ e 0 * yZero k ^ e 1) : 𝒜 k 0) : SRing k) =
          ∑ e ∈ r.1.1.support, MvPolynomial.coeff e r.1.1 •
            ((xZero k : SRing k) ^ e 0 * (yZero k : SRing k) ^ e 1) :=
        AddSubmonoidClass.coe_finsetSum _ _
      rw [h1]; exact AddSubmonoidClass.coe_finsetSum _ _
    rw [hrhs]
    refine Finset.sum_congr rfl fun e he => ?_
    obtain ⟨h2, h3⟩ := mem_𝒜_zero_exp r he
    have hxy : (xZero k : SRing k) ^ e 0 * (yZero k : SRing k) ^ e 1 =
        mkS k (e 0) (e 1) (e 2) (e 3) (by omega) (by omega) := by
      dsimp [xZero, yZero]; rw [mkS_pow, mkS_pow, mkS_mul]
      apply Subtype.ext; dsimp [mkS]; refine congr_arg (fun f => MvPolynomial.monomial f 1) (Finsupp.ext fun i => ?_)
      obtain ⟨a0, a1, a2, a3⟩ := mkExp_apply (e 0 * 1) (0 + e 1 * 1) 0 0
      obtain ⟨b0, b1, b2, b3⟩ := mkExp_apply (e 0) (e 1) (e 2) (e 3)
      fin_cases i
      · change mkExp _ _ _ _ 0 = mkExp _ _ _ _ 0; rw [a0, b0]; omega
      · change mkExp _ _ _ _ 1 = mkExp _ _ _ _ 1; rw [a1, b1]; omega
      · change mkExp _ _ _ _ 2 = mkExp _ _ _ _ 2; rw [a2, b2]; omega
      · change mkExp _ _ _ _ 3 = mkExp _ _ _ _ 3; rw [a3, b3]; omega
    rw [hxy]; dsimp [mkS]
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one, mkExp_eq_of]
  rw [hsum]
  refine Subalgebra.sum_mem _ fun e _ => Subalgebra.smul_mem _
    (Subalgebra.mul_mem _
      (Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) _)
      (Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) _)) _

instance finiteType_𝒜_zero (k : Type u) [Field k] : Algebra.FiniteType k (𝒜 k 0) := by
  classical
  exact ⟨⟨({xZero k, yZero k} : Finset (𝒜 k 0)), by simpa using adjoin_𝒜_zero k⟩⟩

instance isDomain_𝒜_zero (k : Type u) [Field k] : IsDomain (𝒜 k 0) :=
  Function.Injective.isDomain
    ({ toFun := fun r : 𝒜 k 0 => r.1.1, map_zero' := rfl, map_one' := rfl,
       map_add' := fun _ _ => rfl, map_mul' := fun _ _ => rfl } : 𝒜 k 0 →+* P4 k)
    (fun _ _ h => Subtype.ext (Subtype.ext h))

lemma goodExp_factor {e : Fin 4 →₀ ℕ} (he : goodExp e) :
    ∃ p q n₀ n₁ n₂ n₃ : ℕ,
      e 0 = p + n₀ ∧ e 1 = q + n₁ ∧ e 2 = n₂ + 2 * n₃ ∧ e 3 = n₀ + n₁ + n₂ + n₃ := by
  dsimp [goodExp] at he
  let n₃ : ℕ := e 2 - e 3
  let n₂ : ℕ := e 2 - 2 * n₃
  let rem : ℕ := e 3 - (n₂ + n₃)
  let n₀ : ℕ := min (e 0) rem
  let n₁ : ℕ := rem - n₀
  exact ⟨e 0 - n₀, e 1 - n₁, n₀, n₁, n₂, n₃, by omega, by omega, by omega, by omega⟩

lemma adjoin_sGen (k : Type u) [Field k] :
    Algebra.adjoin (𝒜 k 0) (Set.range (sGen k)) = ⊤ := by
  rw [eq_top_iff]; rintro f _
  have hsum' : f = ∑ e ∈ f.1.support.attach,
      (MvPolynomial.coeff e.1 f.1) •
        (⟨MvPolynomial.monomial e.1 1, monomial_mem_SRing (f.2 e.1 e.2) 1⟩ : SRing k) := by
    apply Subtype.ext
    conv_lhs => rw [f.1.as_sum]
    rw [← Finset.sum_attach (s := f.1.support), AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun e _ => by
      change _ = MvPolynomial.coeff e.1 f.1 • MvPolynomial.monomial e.1 (1 : k)
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hsum']
  refine Subalgebra.sum_mem _ fun e _ => ?_
  obtain ⟨p, q, n₀, n₁, n₂, n₃, h0, h1, h2, h3⟩ := goodExp_factor (f.2 e.1 e.2)
  let c0 : 𝒜 k 0 := MvPolynomial.coeff e.1 f.1 •
    ⟨(xZero k : SRing k) ^ p * (yZero k : SRing k) ^ q, by
      simpa using SetLike.mul_mem_graded
        (SetLike.pow_mem_graded p (xZero k).2) (SetLike.pow_mem_graded q (yZero k).2)⟩
  have hfac : MvPolynomial.coeff e.1 f.1 •
      (⟨MvPolynomial.monomial e.1 1, monomial_mem_SRing (f.2 e.1 e.2) 1⟩ : SRing k) =
      algebraMap (𝒜 k 0) (SRing k) c0 *
        (sGen k 0 ^ n₀ * sGen k 1 ^ n₁ * sGen k 2 ^ n₂ * sGen k 3 ^ n₃) := by
    apply Subtype.ext
    have hmon : (xZero k : SRing k) ^ p * (yZero k : SRing k) ^ q *
        (sGen k 0 ^ n₀ * sGen k 1 ^ n₁ * sGen k 2 ^ n₂ * sGen k 3 ^ n₃) =
        ⟨MvPolynomial.monomial e.1 1, monomial_mem_SRing (f.2 e.1 e.2) 1⟩ := by
      dsimp [xZero, yZero, sGen]
      simp only [mkS_pow, mkS_mul]
      apply Subtype.ext; dsimp [mkS]; congr 1
      rw [← mkExp_eq_of e.1]; exact congr_arg _ (Finsupp.ext fun i => by
        obtain ⟨a0, a1, a2, a3⟩ := mkExp_apply (p * 1 + n₀ * 1)
          (0 + q * 1 + (0 + n₁ * 1)) (0 + (0 + n₂ * 1 + n₃ * 2))
          (0 + (n₀ * 1 + n₁ * 1 + n₂ * 1 + n₃ * 1))
        obtain ⟨b0, b1, b2, b3⟩ := mkExp_apply (e.1 0) (e.1 1) (e.1 2) (e.1 3)
        fin_cases i
        · change mkExp _ _ _ _ 0 = mkExp _ _ _ _ 0; rw [a0, b0]; omega
        · change mkExp _ _ _ _ 1 = mkExp _ _ _ _ 1; rw [a1, b1]; omega
        · change mkExp _ _ _ _ 2 = mkExp _ _ _ _ 2; rw [a2, b2]; omega
        · change mkExp _ _ _ _ 3 = mkExp _ _ _ _ 3; rw [a3, b3]; omega)
    change MvPolynomial.coeff e.1 f.1 • MvPolynomial.monomial e.1 (1 : k) =
      (MvPolynomial.coeff e.1 f.1 • ((xZero k : SRing k) ^ p * (yZero k : SRing k) ^ q).1) *
        (sGen k 0 ^ n₀ * sGen k 1 ^ n₁ * sGen k 2 ^ n₂ * sGen k 3 ^ n₃).1
    rw [smul_mul_assoc]
    exact congr_arg (MvPolynomial.coeff e.1 f.1 • ·) (congr_arg Subtype.val hmon).symm
  rw [hfac]
  have hs : ∀ j : Fin 4, sGen k j ∈ Algebra.adjoin (𝒜 k 0) (Set.range (sGen k)) :=
    fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ c0)
    (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _
      (Subalgebra.pow_mem _ (hs 0) _) (Subalgebra.pow_mem _ (hs 1) _))
      (Subalgebra.pow_mem _ (hs 2) _)) (Subalgebra.pow_mem _ (hs 3) _))

instance finiteType_SRing (k : Type u) [Field k] : Algebra.FiniteType (𝒜 k 0) (SRing k) := by
  classical
  exact ⟨⟨Finset.univ.image (sGen k), by simpa using adjoin_sGen k⟩⟩

noncomputable abbrev XSch (k : Type u) [Field k] : Scheme.{u} := AlgebraicGeometry.Proj (𝒜 k)
noncomputable abbrev YSch (k : Type u) [Field k] : Scheme.{u} := Spec (CommRingCat.of (𝒜 k 0))
noncomputable abbrev fMor (k : Type u) [Field k] : XSch k ⟶ YSch k := Proj.toSpecZero (𝒜 k)
noncomputable abbrev πY (k : Type u) [Field k] : YSch k ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (𝒜 k 0)))
noncomputable abbrev πX (k : Type u) [Field k] : XSch k ⟶ Spec (CommRingCat.of k) :=
  fMor k ≫ πY k

lemma isProper_fMor (k : Type u) [Field k] : IsProper (fMor k) := inferInstance

noncomputable def UChart (k : Type u) [Field k] (j : Fin 4) : (XSch k).Opens :=
  Proj.basicOpen (𝒜 k) (sGen k j)

lemma iSup_UChart (k : Type u) [Field k] : ⨆ j : Fin 4, UChart k j = ⊤ :=
  Proj.iSup_basicOpen_eq_top' (𝒜 k) (sGen k) (fun j => ⟨1, sGen_mem_𝒜 k j⟩)
    (adjoin_sGen k)

lemma inter_UChart_three (k : Type u) [Field k] (W : (XSch k).Opens) :
    ((W ⊓ UChart k 0) ⊔ (W ⊓ UChart k 1) ⊔ (W ⊓ UChart k 2)) ⊓ (W ⊓ UChart k 3) =
      (W ⊓ UChart k 2) ⊓ (W ⊓ UChart k 3) := by
  have h03 : UChart k 0 ⊓ UChart k 3 ≤ UChart k 2 := by
    intro P ⟨h0, h3⟩
    have hid : sGen k 0 * sGen k 3 = sGen k 2 ^ 2 * (xZero k : SRing k) := by
      dsimp [sGen, xZero]; simp only [mkS_pow, mkS_mul]
    have hmul : sGen k 0 * sGen k 3 ∉ P.asHomogeneousIdeal := P.isPrime.mul_notMem h0 h3
    rw [hid] at hmul; intro h2
    exact hmul (P.asHomogeneousIdeal.toIdeal.mul_mem_right _
      (P.asHomogeneousIdeal.toIdeal.pow_mem_of_mem h2 2 (by omega)))
  have h13 : UChart k 1 ⊓ UChart k 3 ≤ UChart k 2 := by
    intro P ⟨h1, h3⟩
    have hid : sGen k 1 * sGen k 3 = sGen k 2 ^ 2 * (yZero k : SRing k) := by
      dsimp [sGen, yZero]; simp only [mkS_pow, mkS_mul]
    have hmul : sGen k 1 * sGen k 3 ∉ P.asHomogeneousIdeal := P.isPrime.mul_notMem h1 h3
    rw [hid] at hmul; intro h2
    exact hmul (P.asHomogeneousIdeal.toIdeal.mul_mem_right _
      (P.asHomogeneousIdeal.toIdeal.pow_mem_of_mem h2 2 (by omega)))
  apply le_antisymm
  · rintro P ⟨(⟨hW, h0⟩ | ⟨hW, h1⟩) | ⟨hW, h2⟩, ⟨_, h3⟩⟩
    · exact ⟨⟨hW, h03 ⟨h0, h3⟩⟩, ⟨hW, h3⟩⟩
    · exact ⟨⟨hW, h13 ⟨h1, h3⟩⟩, ⟨hW, h3⟩⟩
    · exact ⟨⟨hW, h2⟩, ⟨hW, h3⟩⟩
  · exact inf_le_inf_right _ le_sup_right

abbrev Frac4 (k : Type u) [Field k] := FractionRing (P4 k)
abbrev Laur3 (k : Type u) [Field k] := MonoidAlgebra k (Multiplicative (Fin 3 → ℤ))

noncomputable def p4ToFrac (k : Type u) [Field k] : P4 k →+* Frac4 k :=
  algebraMap (P4 k) (Frac4 k)

lemma p4ToFrac_injective (k : Type u) [Field k] : Function.Injective (p4ToFrac k) :=
  IsFractionRing.injective (P4 k) (Frac4 k)

lemma p4ToFrac_ne_zero {k : Type u} [Field k] {p : P4 k} (hp : p ≠ 0) : p4ToFrac k p ≠ 0 :=
  fun h => hp (p4ToFrac_injective k (h.trans (map_zero _).symm))

noncomputable def awayValHom {k : Type u} [Field k] (h : SRing k) :
    HomogeneousLocalization.Away (𝒜 k) h →+* Localization.Away h where
  toFun := HomogeneousLocalization.val
  map_zero' := HomogeneousLocalization.val_zero
  map_one' := HomogeneousLocalization.val_one
  map_add' _ _ := HomogeneousLocalization.val_add _ _
  map_mul' _ _ := HomogeneousLocalization.val_mul _ _

noncomputable instance sringFracAlgebra (k : Type u) [Field k] : Algebra (SRing k) (Frac4 k) :=
  RingHom.toAlgebra ((p4ToFrac k).comp (Subalgebra.val (SRing k)))

noncomputable def awayToFrac {k : Type u} [Field k] {h : SRing k} (hh : h ≠ 0) :
    HomogeneousLocalization.Away (𝒜 k) h →+* Frac4 k :=
  (IsLocalization.Away.lift (S := Localization.Away h) (g := algebraMap (SRing k) (Frac4 k)) h
    (show IsUnit (algebraMap (SRing k) (Frac4 k) h) from isUnit_iff_ne_zero.mpr
      (p4ToFrac_ne_zero (k := k) (fun h0 => hh (Subtype.ext h0))))).comp (awayValHom h)

lemma awayToFrac_mk {k : Type u} [Field k] {d : ℕ} {h : SRing k} (hh : h ≠ 0) (hd : h ∈ 𝒜 k d)
    (n : ℕ) (a : SRing k) (ha : a ∈ 𝒜 k (n • d)) :
    awayToFrac hh (HomogeneousLocalization.Away.mk (𝒜 k) hd n a ha) =
      p4ToFrac k a.1 * (p4ToFrac k h.1)⁻¹ ^ n := by
  have hu : IsUnit (algebraMap (SRing k) (Frac4 k) h) :=
    isUnit_iff_ne_zero.mpr (p4ToFrac_ne_zero (k := k) (fun h0 => hh (Subtype.ext h0)))
  change IsLocalization.Away.lift (S := Localization.Away h) h hu
    (Localization.mk a (⟨h ^ n, n, rfl⟩ : Submonoid.powers h)) = _
  dsimp only [IsLocalization.Away.lift]
  rw [Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
  change p4ToFrac k a.1 = p4ToFrac k (h.1 ^ n) * (p4ToFrac k a.1 * (p4ToFrac k h.1)⁻¹ ^ n)
  have hne : p4ToFrac k h.1 ≠ 0 := p4ToFrac_ne_zero (fun h0 => hh (Subtype.ext h0))
  have hnen : p4ToFrac k h.1 ^ n ≠ 0 := pow_ne_zero n hne
  rw [map_pow, inv_pow, mul_left_comm, mul_inv_cancel₀ hnen, mul_one]

lemma awayToFrac_injective {k : Type u} [Field k] {d : ℕ} {h : SRing k}
    (hh : h ≠ 0) (hd : h ∈ 𝒜 k d) :
    Function.Injective (awayToFrac hh) := by
  rw [injective_iff_map_eq_zero]; intro u hu
  obtain ⟨n, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (𝒜 k) hd u
  rw [awayToFrac_mk] at hu
  have hne : (p4ToFrac k h.1)⁻¹ ^ n ≠ 0 :=
    pow_ne_zero n (inv_ne_zero (p4ToFrac_ne_zero (fun h0 => hh (Subtype.ext h0))))
  have ha0 : a = 0 := Subtype.ext (p4ToFrac_injective k
    (((mul_eq_zero.mp hu).resolve_right hne).trans (map_zero _).symm))
  rw [HomogeneousLocalization.ext_iff_val]
  rw [HomogeneousLocalization.Away.val_mk, ha0, Localization.mk_zero,
    HomogeneousLocalization.val_zero]

lemma awayToFrac_awayMap {k : Type u} [Field k] {d d' : ℕ} {f g x : SRing k}
    (hf0 : f ≠ 0) (hx0 : x ≠ 0) (hf : f ∈ 𝒜 k d) (hg : g ∈ 𝒜 k d') (hx : x = f * g)
    (u : HomogeneousLocalization.Away (𝒜 k) f) :
    awayToFrac hx0 (HomogeneousLocalization.awayMap (𝒜 k) hg hx u) = awayToFrac hf0 u := by
  obtain ⟨n, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (𝒜 k) hf u
  rw [HomogeneousLocalization.awayMap_mk (hf := hf), awayToFrac_mk, awayToFrac_mk]
  have hg0 : g.1 ≠ 0 := fun h0 => hx0 (by rw [hx]; exact Subtype.ext (by simp [h0]))
  have hfn : p4ToFrac k f.1 ≠ 0 := p4ToFrac_ne_zero (fun h0 => hf0 (Subtype.ext h0))
  have hgn : p4ToFrac k g.1 ≠ 0 := p4ToFrac_ne_zero hg0
  have hxv : x.1 = f.1 * g.1 := congr_arg Subtype.val hx
  change p4ToFrac k (a.1 * g.1 ^ n) * (p4ToFrac k x.1)⁻¹ ^ n = _
  have hgn' : p4ToFrac k g.1 ^ n ≠ 0 := pow_ne_zero n hgn
  rw [hxv, map_mul, map_pow, map_mul, mul_inv, mul_pow, inv_pow (p4ToFrac k g.1)]
  calc p4ToFrac k a.1 * p4ToFrac k g.1 ^ n * ((p4ToFrac k f.1)⁻¹ ^ n * (p4ToFrac k g.1 ^ n)⁻¹)
      = p4ToFrac k a.1 * (p4ToFrac k f.1)⁻¹ ^ n * (p4ToFrac k g.1 ^ n * (p4ToFrac k g.1 ^ n)⁻¹) :=
        by ring
    _ = p4ToFrac k a.1 * (p4ToFrac k f.1)⁻¹ ^ n := by rw [mul_inv_cancel₀ hgn', mul_one]

lemma awayToFrac_fromZero {k : Type u} [Field k] {h : SRing k} (hh : h ≠ 0) (r : 𝒜 k 0) :
    awayToFrac hh (HomogeneousLocalization.fromZeroRingHom (𝒜 k) (Submonoid.powers h) r) =
      p4ToFrac k r.1.1 := by
  have hu : IsUnit (algebraMap (SRing k) (Frac4 k) h) :=
    isUnit_iff_ne_zero.mpr (p4ToFrac_ne_zero (k := k) (fun h0 => hh (Subtype.ext h0)))
  change IsLocalization.Away.lift (S := Localization.Away h) h hu
    (Localization.mk r.1 (⟨1, Submonoid.one_mem _⟩ : Submonoid.powers h)) = _
  dsimp only [IsLocalization.Away.lift]
  rw [Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
  change p4ToFrac k r.1.1 = p4ToFrac k (1 : P4 k) * p4ToFrac k r.1.1
  rw [map_one, one_mul]

lemma isDomain_away {k : Type u} [Field k] {d : ℕ} {h : SRing k}
    (hh : h ≠ 0) (hd : h ∈ 𝒜 k d) :
    IsDomain (HomogeneousLocalization.Away (𝒜 k) h) :=
  (awayToFrac_injective hh hd).isDomain (awayToFrac hh)

lemma isVarietyOver_πY (k : Type u) [Field k] : IsVarietyOver (πY k) :=
  ⟨inferInstance, inferInstance,
    HasRingHomProperty.Spec_iff.mpr (by
      simpa [RingHom.finiteType_algebraMap] using finiteType_𝒜_zero k),
    inferInstance⟩

lemma isVarietyOver_πX (k : Type u) [Field k] : IsVarietyOver (πX k) := by
  have ⟨_, _, hlftY, _⟩ := isVarietyOver_πY k
  have hIrredU : ∀ j : Fin 4, IsIrreducible ((UChart k j : (XSch k).Opens) : Set (XSch k)) := by
    intro j
    have : IsDomain (HomogeneousLocalization.Away (𝒜 k) (sGen k j)) :=
      isDomain_away (sGen_ne_zero k j) (sGen_mem_𝒜 k j)
    let ι := Proj.awayι (𝒜 k) (sGen k j) (sGen_mem_𝒜 k j) zero_lt_one
    have hrng : Set.range ι.base = (UChart k j : Set (XSch k)) :=
      congr_arg SetLike.coe (Proj.opensRange_awayι (𝒜 k) (sGen k j) (sGen_mem_𝒜 k j) zero_lt_one)
    rw [← hrng, ← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image ι.base ι.continuous.continuousOn
  have hInter : ∀ i j : Fin 4,
      ((UChart k i ⊓ UChart k j : (XSch k).Opens) : Set (XSch k)).Nonempty := by
    intro i j
    have hdeg : sGen k i * sGen k j ∈ 𝒜 k 2 :=
      SetLike.mul_mem_graded (sGen_mem_𝒜 k i) (sGen_mem_𝒜 k j)
    have : IsDomain (HomogeneousLocalization.Away (𝒜 k) (sGen k i * sGen k j)) :=
      isDomain_away (mul_ne_zero (sGen_ne_zero k i) (sGen_ne_zero k j)) hdeg
    obtain ⟨pt⟩ := (inferInstance :
      Nonempty (Spec (.of (HomogeneousLocalization.Away (𝒜 k) (sGen k i * sGen k j)))))
    let ι := Proj.awayι (𝒜 k) (sGen k i * sGen k j) hdeg (by omega)
    have hmem : ι.base pt ∈ Proj.basicOpen (𝒜 k) (sGen k i * sGen k j) := by
      rw [← Proj.opensRange_awayι (𝒜 k) (sGen k i * sGen k j) hdeg (by omega)]
      exact ⟨pt, rfl⟩
    rw [Proj.basicOpen_mul] at hmem
    exact ⟨ι.base pt, hmem⟩
  have : IrreducibleSpace (XSch k) :=
    { toPreirreducibleSpace := ⟨fun O₁ O₂ hO₁ hO₂ ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ => by
        obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp (show x₁ ∈ ⨆ j, UChart k j by rw [iSup_UChart]; trivial)
        obtain ⟨j, hxj⟩ := Opens.mem_iSup.mp (show x₂ ∈ ⨆ j, UChart k j by rw [iSup_UChart]; trivial)
        obtain ⟨y, _, hyO₁, hyUj⟩ := (hIrredU i).2 O₁ (UChart k j : Set (XSch k))
          hO₁ (UChart k j).2 ⟨x₁, hxi, hx₁.2⟩ (hInter i j)
        obtain ⟨z, _, hzO₁, hzO₂⟩ := (hIrredU j).2 O₁ O₂ hO₁ hO₂ ⟨y, hyUj, hyO₁⟩ ⟨x₂, hxj, hx₂.2⟩
        exact ⟨z, Set.mem_univ z, hzO₁, hzO₂⟩⟩
      toNonempty := let ⟨x, _⟩ := (hIrredU 0).1; ⟨x⟩ }
  have : IsReduced (XSch k) :=
    ⟨fun W => ⟨fun s ⟨n, hsn⟩ => by
      refine TopCat.Presheaf.section_ext (XSch k).sheaf W s 0 fun x hx => ?_
      obtain ⟨j, hxj⟩ := Opens.mem_iSup.mp (show x ∈ ⨆ j, UChart k j by rw [iSup_UChart]; trivial)
      have hUaff : IsAffineOpen (UChart k j) :=
        Proj.isAffineOpen_basicOpen (𝒜 k) (sGen k j) (sGen_mem_𝒜 k j) zero_lt_one
      obtain ⟨r, hrW, hxr⟩ := hUaff.exists_basicOpen_le (V := W ⊓ UChart k j) ⟨x, hx, hxj⟩ hxj
      have : IsDomain (HomogeneousLocalization.Away (𝒜 k) (sGen k j)) :=
        isDomain_away (sGen_ne_zero k j) (sGen_mem_𝒜 k j)
      have : IsDomain Γ(XSch k, UChart k j) :=
        MulEquiv.isDomain (HomogeneousLocalization.Away (𝒜 k) (sGen k j))
          (Proj.basicOpenIsoAway (𝒜 k) (sGen k j) (sGen_mem_𝒜 k j)
            zero_lt_one).commRingCatIsoToRingEquiv.symm.toMulEquiv
      have := hUaff.isLocalization_basicOpen r
      have : IsReduced Γ(XSch k, (XSch k).basicOpen r) :=
        ⟨fun z ⟨m, hzm⟩ => by
          obtain ⟨⟨a, ⟨_, l, rfl⟩⟩, heq⟩ :=
            IsLocalization.surj (Submonoid.powers r) z
          have ham : algebraMap Γ(XSch k, UChart k j) Γ(XSch k, (XSch k).basicOpen r) (a ^ m) = 0 := by
            rw [map_pow, ← heq, mul_pow, hzm, zero_mul]
          obtain ⟨⟨_, t, rfl⟩, hta⟩ :=
            (IsLocalization.map_eq_zero_iff (Submonoid.powers r)
              Γ(XSch k, (XSch k).basicOpen r) _).mp ham
          rcases mul_eq_zero.mp hta with hrt | ha0
          · have hr0 : r = 0 := eq_zero_of_pow_eq_zero hrt
            have h10 : (1 : Γ(XSch k, (XSch k).basicOpen r)) = 0 := by
              have hu : IsUnit (algebraMap Γ(XSch k, UChart k j)
                  Γ(XSch k, (XSch k).basicOpen r) r) :=
                IsLocalization.map_units _ (⟨r, 1, pow_one r⟩ : Submonoid.powers r)
              subst hr0; rw [map_zero] at hu; exact (isUnit_zero_iff.mp hu).symm
            rw [← one_mul z, h10, zero_mul]
          · have ha : a = 0 := eq_zero_of_pow_eq_zero ha0
            have hu : IsUnit (algebraMap Γ(XSch k, UChart k j)
                Γ(XSch k, (XSch k).basicOpen r) (r ^ l)) :=
              IsLocalization.map_units _ (⟨r ^ l, l, rfl⟩ : Submonoid.powers r)
            exact IsUnit.mul_right_cancel hu (by rw [heq, ha, map_zero, zero_mul])⟩
      have hsub : (XSch k).presheaf.map (homOfLE (hrW.trans inf_le_left)).op s = 0 :=
        IsNilpotent.eq_zero ⟨n, by rw [← map_pow, hsn, map_zero]⟩
      have hg1 := (XSch k).presheaf.germ_res_apply (homOfLE (hrW.trans inf_le_left)) x hxr s
      have hg2 := (XSch k).presheaf.germ_res_apply (homOfLE (hrW.trans inf_le_left)) x hxr (0 : Γ(XSch k, W))
      exact hg1.symm.trans ((congr_arg _ (hsub.trans (map_zero _).symm)).trans hg2)⟩⟩
  exact ⟨isIntegral_of_irreducibleSpace_of_isReduced (XSch k),
    MorphismProperty.comp_mem _ (fMor k) (πY k) inferInstance (isVarietyOver_πY k).2.1,
    MorphismProperty.comp_mem _ (fMor k) (πY k) inferInstance hlftY,
    MorphismProperty.comp_mem _ (fMor k) (πY k) inferInstance (isVarietyOver_πY k).2.2.2⟩

noncomputable def mkConeEv (k : Type u) [Field k] (P : (Fin 4 →₀ ℕ) → Prop) [DecidablePred P]
    (hP0 : P 0) (hPiff : ∀ {e₁ e₂ : Fin 4 →₀ ℕ},
      (e₁ 2 ≤ 2 * e₁ 3 ∧ e₁ 3 ≤ e₁ 0 + e₁ 1 + e₁ 2) →
      (e₂ 2 ≤ 2 * e₂ 3 ∧ e₂ 3 ≤ e₂ 0 + e₂ 1 + e₂ 2) →
      (P (e₁ + e₂) ↔ P e₁ ∧ P e₂)) : SRing k →+* k where
  toFun a := ∑ e ∈ a.1.support.filter P, MvPolynomial.coeff e a.1
  map_zero' := by classical simp
  map_one' := by
    classical
    have h1 : (1 : SRing k).1 = MvPolynomial.monomial 0 (1 : k) := rfl
    rw [h1, MvPolynomial.support_monomial, if_neg one_ne_zero,
      Finset.filter_singleton, if_pos hP0, Finset.sum_singleton,
      MvPolynomial.coeff_monomial, if_pos rfl]
  map_add' a b := by
    classical
    let S := (a.1.support ∪ b.1.support).filter P
    have hsub : ∀ p : P4 k, p.support ⊆ a.1.support ∪ b.1.support →
        (∑ e ∈ p.support.filter P, MvPolynomial.coeff e p) =
          ∑ e ∈ S, MvPolynomial.coeff e p := fun p hsp =>
      Finset.sum_subset (Finset.filter_subset_filter P hsp) fun e he hnot =>
        MvPolynomial.notMem_support_iff.mp fun hm =>
          hnot (Finset.mem_filter.mpr ⟨hm, (Finset.mem_filter.mp he).2⟩)
    rw [hsub (a + b).1 MvPolynomial.support_add, hsub a.1 Finset.subset_union_left,
      hsub b.1 Finset.subset_union_right, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => MvPolynomial.coeff_add _ _ _
  map_mul' a b := by
    classical
    let T := ((a.1.support ×ˢ b.1.support).image (fun p => p.1 + p.2)).filter P
    change (∑ e ∈ (a.1 * b.1).support.filter P, MvPolynomial.coeff e (a.1 * b.1)) =
      (∑ e₁ ∈ a.1.support.filter P, MvPolynomial.coeff e₁ a.1) *
      (∑ e₂ ∈ b.1.support.filter P, MvPolynomial.coeff e₂ b.1)
    rw [Finset.sum_subset (s₂ := T) (Finset.filter_subset_filter P (fun e he => by
        obtain ⟨e₁, he₁, e₂, he₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul a.1 b.1 he)
        exact Finset.mem_image.mpr ⟨(e₁, e₂), Finset.mem_product.mpr ⟨he₁, he₂⟩, rfl⟩))
      (fun e he hnot => MvPolynomial.notMem_support_iff.mp fun hm =>
        hnot (Finset.mem_filter.mpr ⟨hm, (Finset.mem_filter.mp he).2⟩)),
      Finset.sum_mul_sum, ← Finset.sum_product',
      ← Finset.sum_fiberwise_of_maps_to (t := T) (g := fun p : _ × _ => p.1 + p.2)
        (fun p hp => by
          rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
          rcases Finset.mem_filter.mp h1 with ⟨ha1, hp1⟩
          rcases Finset.mem_filter.mp h2 with ⟨hb2, hp2⟩
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_image.mpr ⟨p, Finset.mem_product.mpr ⟨ha1, hb2⟩, rfl⟩,
              (hPiff (a.2 p.1 ha1) (b.2 p.2 hb2)).mpr ⟨hp1, hp2⟩⟩)]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [MvPolynomial.coeff_mul]
    exact (Finset.sum_subset_zero_on_sdiff
      (fun p hp => Finset.HasAntidiagonal.mem_antidiagonal.mpr (Finset.mem_filter.mp hp).2)
      (fun p hp => by
        rcases Finset.mem_sdiff.mp hp with ⟨hant, hnot⟩
        by_cases h1 : p.1 ∈ a.1.support
        · by_cases h2 : p.2 ∈ b.1.support
          · exfalso; apply hnot
            have hpe : p.1 + p.2 = e := Finset.HasAntidiagonal.mem_antidiagonal.mp hant
            have ⟨hp1, hp2⟩ := (hPiff (a.2 p.1 h1) (b.2 p.2 h2)).mp
              (hpe ▸ (Finset.mem_filter.mp he).2)
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨h1, hp1⟩,
                Finset.mem_filter.mpr ⟨h2, hp2⟩⟩, hpe⟩
          · rw [MvPolynomial.notMem_support_iff.mp h2, mul_zero]
        · rw [MvPolynomial.notMem_support_iff.mp h1, zero_mul])
      (fun _ _ => rfl)).symm

lemma mkConeEv_monomial (k : Type u) [Field k] (P : (Fin 4 →₀ ℕ) → Prop) [DecidablePred P]
    (hP0 : P 0) (hPiff : ∀ {e₁ e₂ : Fin 4 →₀ ℕ},
      (e₁ 2 ≤ 2 * e₁ 3 ∧ e₁ 3 ≤ e₁ 0 + e₁ 1 + e₁ 2) →
      (e₂ 2 ≤ 2 * e₂ 3 ∧ e₂ 3 ≤ e₂ 0 + e₂ 1 + e₂ 2) →
      (P (e₁ + e₂) ↔ P e₁ ∧ P e₂))
    (a : SRing k) (e : Fin 4 →₀ ℕ) (ha : a.1 = MvPolynomial.monomial e (1 : k)) :
    mkConeEv k P hP0 hPiff a = if P e then 1 else 0 := by
  classical
  change (∑ d ∈ a.1.support.filter P, MvPolynomial.coeff d a.1) = _
  rw [ha, MvPolynomial.support_monomial, if_neg one_ne_zero, Finset.filter_singleton]
  split_ifs with h
  · rw [Finset.sum_singleton, MvPolynomial.coeff_monomial, if_pos rfl]
  · exact Finset.sum_empty

lemma not_flat_fMor_mulX_inj (k : Type u) [Field k] :
    Function.Injective (LinearMap.mulLeft (𝒜 k 0)
      (Ideal.Quotient.mk (Ideal.span {yZero k}) (xZero k))) := by
  classical
  let I : Ideal (𝒜 k 0) := Ideal.span {yZero k}
  rw [injective_iff_map_eq_zero]; intro q hq
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  change Ideal.Quotient.mk I (xZero k * r) = 0 at hq
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hq ⊢
  obtain ⟨t, ht⟩ := hq
  have hdiv : ∀ e ∈ r.1.1.support, 1 ≤ e 1 := by
    intro e he
    have hc := congr_arg (fun z : 𝒜 k 0 => MvPolynomial.coeff (e + mkExp 1 0 0 0) z.1.1) ht
    have hl : MvPolynomial.coeff (e + mkExp 1 0 0 0) (xZero k * r).1.1 =
        MvPolynomial.coeff e r.1.1 := by
      rw [add_comm e]
      change MvPolynomial.coeff (mkExp 1 0 0 0 + e)
        (MvPolynomial.monomial (mkExp 1 0 0 0) (1 : k) * r.1.1) = _
      rw [MvPolynomial.coeff_monomial_mul, one_mul]
    rw [hl] at hc
    by_contra h0
    have he1 : e 1 = 0 := by omega
    have hr0 : MvPolynomial.coeff (e + mkExp 1 0 0 0) (yZero k * t).1.1 = 0 := by
      change MvPolynomial.coeff (e + mkExp 1 0 0 0)
        (MvPolynomial.monomial (mkExp 0 1 0 0) (1 : k) * t.1.1) = 0
      rw [MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun ⟨e₁, e₂⟩ hmem => ?_
      have hsum := congr_arg (fun f : Fin 4 →₀ ℕ => f 1) (Finset.HasAntidiagonal.mem_antidiagonal.mp hmem)
      simp only [Finsupp.add_apply, he1, (mkExp_apply 1 0 0 0).2.1, add_zero] at hsum
      have he₁ne : e₁ ≠ mkExp 0 1 0 0 := fun h => by
        rw [h, (mkExp_apply 0 1 0 0).2.1] at hsum; omega
      rw [MvPolynomial.coeff_monomial, if_neg he₁ne.symm, zero_mul]
    exact MvPolynomial.mem_support_iff.mp he (hc.trans hr0)
  let uP : P4 k := ∑ e ∈ r.1.1.support,
    MvPolynomial.monomial (e - mkExp 0 1 0 0) (MvPolynomial.coeff e r.1.1)
  have huS : uP ∈ SRing k := fun e' he' => by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at he'
    obtain ⟨e, her, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he'
    rw [MvPolynomial.coeff_monomial] at hne
    split_ifs at hne with h
    · obtain ⟨h2, h3⟩ := mem_𝒜_zero_exp r her
      subst h; dsimp [goodExp]; simp [mkExp, h2, h3]
    · exact (hne rfl).elim
  have hu0 : (⟨uP, huS⟩ : SRing k) ∈ 𝒜 k 0 := fun e' he' => by
    change e' ∈ uP.support at he'
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at he'
    obtain ⟨e, her, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he'
    rw [MvPolynomial.coeff_monomial] at hne
    split_ifs at hne with h
    · subst h; simp [mkExp, (mem_𝒜_zero_exp r her).2]
    · exact (hne rfl).elim
  refine ⟨⟨⟨uP, huS⟩, hu0⟩, Subtype.ext (Subtype.ext ?_)⟩
  change r.1.1 = MvPolynomial.monomial (mkExp 0 1 0 0) (1 : k) * uP
  conv_lhs => rw [r.1.1.as_sum]
  dsimp [uP]; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e her => ?_
  rw [MvPolynomial.monomial_mul, one_mul]
  refine congr_arg (fun d => MvPolynomial.monomial d (MvPolynomial.coeff e r.1.1))
    (Finsupp.ext fun i => ?_)
  have h1 := hdiv e her
  obtain ⟨m0, m1, m2, m3⟩ := mkExp_apply 0 1 0 0
  fin_cases i
  · change e 0 = mkExp 0 1 0 0 0 + (e 0 - mkExp 0 1 0 0 0); rw [m0]; omega
  · change e 1 = mkExp 0 1 0 0 1 + (e 1 - mkExp 0 1 0 0 1); rw [m1]; omega
  · change e 2 = mkExp 0 1 0 0 2 + (e 2 - mkExp 0 1 0 0 2); rw [m2]; omega
  · change e 3 = mkExp 0 1 0 0 3 + (e 3 - mkExp 0 1 0 0 3); rw [m3]; omega

lemma not_flat_fMor_eval (k : Type u) [Field k] :
    ∃ ev₂ : HomogeneousLocalization.Away (𝒜 k) (sGen k 2) →+* k,
      ev₂ (HomogeneousLocalization.Away.mk (𝒜 k) (sGen_mem_𝒜 k 2) 1 (sGen k 1)
        (by simpa using sGen_mem_𝒜 k 1)) = 1 ∧
      ev₂ (HomogeneousLocalization.fromZeroRingHom (𝒜 k)
        (Submonoid.powers (sGen k 2)) (yZero k)) = 0 := by
  classical
  let s₂ := sGen k 2
  let evS : SRing k →+* k := mkConeEv k (fun e => e 0 = 0 ∧ e 1 + e 2 = e 3)
    ⟨rfl, rfl⟩ (fun h1 h2 => by simp only [Finsupp.coe_add, Pi.add_apply]; omega)
  have hev_s₂ : evS s₂ = 1 := by
    rw [mkConeEv_monomial k _ _ _ s₂ (mkExp 0 0 1 1) rfl,
      if_pos (by obtain ⟨h0, h1, h2, h3⟩ := mkExp_apply 0 0 1 1; omega)]
  let _ : Algebra (SRing k) k := RingHom.toAlgebra evS
  have hs₂_u : IsUnit (evS s₂) := by rw [hev_s₂]; exact isUnit_one
  refine ⟨(IsLocalization.Away.lift (S := Localization.Away s₂) s₂ hs₂_u).comp (awayValHom s₂),
    ?_, ?_⟩
  · change IsLocalization.Away.lift (S := Localization.Away s₂) s₂ hs₂_u
      (Localization.mk (sGen k 1) (⟨s₂ ^ 1, 1, rfl⟩ : Submonoid.powers s₂)) = 1
    dsimp only [IsLocalization.Away.lift]
    rw [Localization.mk_eq_mk', IsLocalization.lift_mk'_spec, map_pow, hev_s₂, one_pow, mul_one,
      mkConeEv_monomial k _ _ _ (sGen k 1) (mkExp 0 1 0 1) rfl,
      if_pos (by obtain ⟨h0, h1, h2, h3⟩ := mkExp_apply 0 1 0 1; omega)]
  · change IsLocalization.Away.lift (S := Localization.Away s₂) s₂ hs₂_u
      (Localization.mk (yZero k).1 (1 : Submonoid.powers s₂)) = 0
    dsimp only [IsLocalization.Away.lift]
    rw [Localization.mk_eq_mk', IsLocalization.lift_mk'_spec, Submonoid.coe_one, map_one,
      mul_zero, mkConeEv_monomial k _ _ _ (yZero k).1 (mkExp 0 1 0 0) rfl,
      if_neg (by obtain ⟨h0, h1, h2, h3⟩ := mkExp_apply 0 1 0 0; omega)]

lemma not_flat_fMor_tensor_ne_zero {R A K : Type u} [CommRing R] [CommRing A] [Algebra R A]
    [Field K] (r₀ : R) (a₀ : A) (evA : A →+* K)
    (ha : evA a₀ = 1) (hr : evA (algebraMap R A r₀) = 0) :
    a₀ ⊗ₜ[R] Ideal.Quotient.mk (Ideal.span {r₀}) (1 : R) ≠ 0 := by
  intro h0
  let ev0 : R →+* K := evA.comp (algebraMap R A)
  let evQ : R ⧸ Ideal.span {r₀} →+* K :=
    Ideal.Quotient.lift (Ideal.span {r₀}) ev0 fun r hmem => by
      rw [Ideal.mem_span_singleton] at hmem; obtain ⟨t, rfl⟩ := hmem
      change evA (algebraMap R A (r₀ * t)) = 0; rw [map_mul, map_mul, hr, zero_mul]
  let _ : Module R K := Module.compHom K ev0
  let bil : A →ₗ[R] (R ⧸ Ideal.span {r₀}) →ₗ[R] K :=
    { toFun := fun a =>
        { toFun := fun q => evA a * evQ q
          map_add' := fun q₁ q₂ => by rw [map_add, mul_add]
          map_smul' := fun r q => by
            obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective q
            change evA a * ev0 (r * t) = ev0 r * (evA a * ev0 t)
            rw [map_mul]; ring }
      map_add' := fun a₁ a₂ => LinearMap.ext fun q => by
        change evA (a₁ + a₂) * evQ q = evA a₁ * evQ q + evA a₂ * evQ q
        rw [map_add, add_mul]
      map_smul' := fun r a => LinearMap.ext fun q => by
        change evA (r • a) * evQ q = ev0 r * (evA a * evQ q)
        rw [Algebra.smul_def, map_mul]; change (ev0 r * evA a) * evQ q = _; ring }
  have h10 : (1 : K) = 0 := by
    have h := congr_arg (TensorProduct.lift bil) h0
    rw [map_zero] at h
    change evA a₀ * evQ 1 = 0 at h
    rwa [ha, evQ.map_one, mul_one] at h
  exact one_ne_zero h10

lemma not_flat_fMor_tensor_kill {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    [Module.Flat R A] (x₀ y₀ : R) (a b : A)
    (hinj : Function.Injective
      (LinearMap.mulLeft R (Ideal.Quotient.mk (Ideal.span {y₀}) x₀)))
    (hrel : x₀ • b = y₀ • a) :
    b ⊗ₜ[R] Ideal.Quotient.mk (Ideal.span {y₀}) (1 : R) = 0 := by
  let I : Ideal R := Ideal.span {y₀}
  let μx := LinearMap.mulLeft R (Ideal.Quotient.mk I x₀)
  let q1 : R ⧸ I := Ideal.Quotient.mk I 1
  refine Module.Flat.lTensor_preserves_injective_linearMap μx hinj (Eq.trans ?_ (map_zero _).symm)
  calc LinearMap.lTensor A μx (b ⊗ₜ[R] q1)
      = b ⊗ₜ[R] (x₀ • q1) := LinearMap.lTensor_tmul A (f := μx) b q1
    _ = (x₀ • b) ⊗ₜ[R] q1 := (TensorProduct.smul_tmul x₀ b q1).symm
    _ = (y₀ • a) ⊗ₜ[R] q1 := by rw [hrel]
    _ = a ⊗ₜ[R] (y₀ • q1) := TensorProduct.smul_tmul y₀ a q1
    _ = 0 := by
      have hy : y₀ • q1 = 0 := by
        change Ideal.Quotient.mk I (y₀ * 1) = 0
        rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span rfl
      rw [hy, TensorProduct.tmul_zero]

lemma not_flat_fMor (k : Type u) [Field k] : ¬ Flat (fMor k) := by
  classical
  intro hfl
  let s₂ := sGen k 2
  have hs₂ : s₂ ∈ 𝒜 k 1 := sGen_mem_𝒜 k 2
  let A₂ := HomogeneousLocalization.Away (𝒜 k) s₂
  have hcomp_fl : Flat (Proj.awayι (𝒜 k) s₂ hs₂ zero_lt_one ≫ fMor k) := inferInstance
  rw [Proj.awayι_toSpecZero] at hcomp_fl
  have : Module.Flat (𝒜 k 0) A₂ := by
    let φc : CommRingCat.of (𝒜 k 0) ⟶ CommRingCat.of A₂ :=
      CommRingCat.ofHom (algebraMap (𝒜 k 0) A₂)
    have hcomp' : Flat (Spec.map φc) := hcomp_fl
    exact (RingHom.flat_algebraMap_iff (R := 𝒜 k 0) (S := A₂)).mp
      ((HasRingHomProperty.Spec_iff (P := @Flat)).mp hcomp')
  let x₃ : A₂ := HomogeneousLocalization.Away.mk (𝒜 k) hs₂ 1 (sGen k 0)
    (by simpa using sGen_mem_𝒜 k 0)
  let y₃ : A₂ := HomogeneousLocalization.Away.mk (𝒜 k) hs₂ 1 (sGen k 1)
    (by simpa using sGen_mem_𝒜 k 1)
  have hrel : (xZero k) • y₃ = (yZero k) • x₃ := by
    apply awayToFrac_injective (sGen_ne_zero k 2) hs₂
    change awayToFrac (sGen_ne_zero k 2)
        (HomogeneousLocalization.fromZeroRingHom (𝒜 k) (Submonoid.powers s₂) (xZero k) * y₃) =
      awayToFrac (sGen_ne_zero k 2)
        (HomogeneousLocalization.fromZeroRingHom (𝒜 k) (Submonoid.powers s₂) (yZero k) * x₃)
    rw [map_mul, map_mul, awayToFrac_fromZero, awayToFrac_fromZero, awayToFrac_mk, awayToFrac_mk]
    have hxy : (xZero k).1.1 * (sGen k 1).1 = (yZero k).1.1 * (sGen k 0).1 :=
      congr_arg Subtype.val (show (xZero k : SRing k) * sGen k 1 = (yZero k : SRing k) * sGen k 0 by
        dsimp [xZero, yZero, sGen]; rw [mkS_mul, mkS_mul])
    rw [← mul_assoc, ← map_mul, hxy, map_mul, mul_assoc]
  obtain ⟨ev₂, hev_y₃, hev_y₀⟩ := not_flat_fMor_eval k
  exact not_flat_fMor_tensor_ne_zero (yZero k) y₃ ev₂ hev_y₃ hev_y₀
    (not_flat_fMor_tensor_kill (xZero k) (yZero k) x₃ y₃ (not_flat_fMor_mulX_inj k) hrel)

/-! #### Laurent embedding `Laur3 k →+* Frac4 k` and localized chart-image characterization -/

noncomputable def vecToFrac (k : Type u) [Field k] (v : Multiplicative (Fin 3 → ℤ)) : Frac4 k :=
  ∏ i : Fin 3, (p4ToFrac k (MvPolynomial.X i.castSucc)) ^ (v.toAdd i)

lemma vecToFrac_ne_zero (k : Type u) [Field k] (v : Multiplicative (Fin 3 → ℤ)) :
    vecToFrac k v ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ =>
    zpow_ne_zero _ (p4ToFrac_ne_zero (MvPolynomial.X_ne_zero _))

lemma vecToFrac_one (k : Type u) [Field k] : vecToFrac k 1 = 1 := by simp [vecToFrac]

lemma vecToFrac_mul (k : Type u) [Field k] (v₁ v₂ : Multiplicative (Fin 3 → ℤ)) :
    vecToFrac k (v₁ * v₂) = vecToFrac k v₁ * vecToFrac k v₂ := by
  dsimp [vecToFrac]; rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact zpow_add₀ (p4ToFrac_ne_zero (MvPolynomial.X_ne_zero _)) (v₁.toAdd i) (v₂.toAdd i)

noncomputable def laurentToFrac (k : Type u) [Field k] : Laur3 k →+* Frac4 k :=
  MonoidAlgebra.liftNCRingHom ((p4ToFrac k).comp MvPolynomial.C)
    { toFun := vecToFrac k, map_one' := vecToFrac_one k, map_mul' := vecToFrac_mul k }
    fun _ _ => Commute.all _ _

lemma laurentToFrac_single (k : Type u) [Field k] (v : Fin 3 → ℤ) (c : k) :
    laurentToFrac k (MonoidAlgebra.single (Multiplicative.ofAdd v) c) =
      p4ToFrac k (MvPolynomial.C c) * vecToFrac k (Multiplicative.ofAdd v) := by
  simp [laurentToFrac]

lemma laurentToFrac_injective (k : Type u) [Field k] : Function.Injective (laurentToFrac k) := by
  rw [injective_iff_map_eq_zero]; intro q hq
  by_contra hne
  let M : ℕ := q.coeff.support.sup fun v =>
    (v.toAdd 0).natAbs + (v.toAdd 1).natAbs + (v.toAdd 2).natAbs
  have hge : ∀ v ∈ q.coeff.support, ∀ i : Fin 3, 0 ≤ v.toAdd i + (M : ℤ) := fun v hv i => by
    have := Finset.le_sup (f := fun v : Multiplicative (Fin 3 → ℤ) =>
      (v.toAdd 0).natAbs + (v.toAdd 1).natAbs + (v.toAdd 2).natAbs) hv
    change (v.toAdd 0).natAbs + (v.toAdd 1).natAbs + (v.toAdd 2).natAbs ≤ M at this
    have hM : ((v.toAdd 0).natAbs : ℤ) + ((v.toAdd 1).natAbs : ℤ) +
        ((v.toAdd 2).natAbs : ℤ) ≤ (M : ℤ) := by exact_mod_cast this
    have h0 : -(v.toAdd 0) ≤ ((v.toAdd 0).natAbs : ℤ) := by omega
    have h1 : -(v.toAdd 1) ≤ ((v.toAdd 1).natAbs : ℤ) := by omega
    have h2 : -(v.toAdd 2) ≤ ((v.toAdd 2).natAbs : ℤ) := by omega
    have c0 : 0 ≤ v.toAdd 0 + (M : ℤ) := by omega
    have c1 : 0 ≤ v.toAdd 1 + (M : ℤ) := by omega
    have c2 : 0 ≤ v.toAdd 2 + (M : ℤ) := by omega
    rcases i with ⟨_ | _ | _ | m, hi⟩
    · exact c0
    · exact c1
    · exact c2
    · omega
  let shiftE : Multiplicative (Fin 3 → ℤ) → (Fin 4 →₀ ℕ) := fun v =>
    mkExp (v.toAdd 0 + M).toNat (v.toAdd 1 + M).toNat (v.toAdd 2 + M).toNat 0
  let pQ : P4 k := ∑ v ∈ q.coeff.support, MvPolynomial.monomial (shiftE v) (q.coeff v)
  have hmul : laurentToFrac k q *
      vecToFrac k (Multiplicative.ofAdd fun _ => (M : ℤ)) = p4ToFrac k pQ := by
    have hqs : q = ∑ v ∈ q.coeff.support, MonoidAlgebra.single v (q.coeff v) := by
      have h1 : q.coeff = ∑ v ∈ q.coeff.support, Finsupp.single v (q.coeff v) :=
        (Finsupp.sum_single q.coeff).symm
      have h2 : (∑ v ∈ q.coeff.support, MonoidAlgebra.single v (q.coeff v) : Laur3 k).coeff =
          ∑ v ∈ q.coeff.support, Finsupp.single v (q.coeff v) := by
        induction q.coeff.support using Finset.induction_on with
        | empty => rfl
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
      exact MonoidAlgebra.ext (Finsupp.ext fun u => by rw [h2, ← h1])
    conv_lhs => rw [hqs]
    rw [map_sum, Finset.sum_mul]; dsimp [pQ]; rw [map_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    change laurentToFrac k (MonoidAlgebra.single (Multiplicative.ofAdd v.toAdd) (q.coeff v)) * _ = _
    rw [laurentToFrac_single, mul_assoc, ← vecToFrac_mul, ← ofAdd_add,
      MvPolynomial.monomial_eq, map_mul, map_finsuppProd, Finsupp.prod_fintype _ _ (by simp)]
    congr 1; dsimp [vecToFrac]
    rw [Fin.prod_univ_three, Fin.prod_univ_four]
    obtain ⟨s0, s1, s2, s3⟩ := mkExp_apply (v.toAdd 0 + M).toNat (v.toAdd 1 + M).toNat
      (v.toAdd 2 + M).toNat 0
    have hpow : ∀ i : Fin 3,
        (p4ToFrac k (MvPolynomial.X i.castSucc)) ^ (v.toAdd i + (M : ℤ)) =
        p4ToFrac k (MvPolynomial.X i.castSucc) ^ (v.toAdd i + M).toNat := fun i => by
      rw [← zpow_natCast, Int.toNat_of_nonneg (hge v hv i)]
    rw [hpow 0, hpow 1, hpow 2]
    simp only [Fin.isValue, Fin.castSucc_zero, Fin.castSucc_one,
      show (2 : Fin 3).castSucc = (2 : Fin 4) from rfl,
      map_pow, shiftE, s0, s1, s2, s3, pow_zero, map_one, mul_one]
  rw [hq, zero_mul] at hmul
  have hpQ0 : pQ = 0 := p4ToFrac_injective k (hmul.symm.trans (map_zero _).symm)
  have hnec : q.coeff ≠ 0 := fun h0 => hne (MonoidAlgebra.ext h0)
  obtain ⟨v₀, hv₀⟩ := Finsupp.support_nonempty_iff.mpr hnec
  have hc0 : MvPolynomial.coeff (shiftE v₀) pQ = q.coeff v₀ := by
    dsimp [pQ]; rw [MvPolynomial.coeff_sum, Finset.sum_eq_single v₀]
    · simp [MvPolynomial.coeff_monomial]
    · intro v hv hvv₀
      have hneE : shiftE v ≠ shiftE v₀ := fun he => hvv₀ (Multiplicative.toAdd.injective (by
        funext i
        obtain ⟨a0, a1, a2, _⟩ := mkExp_apply (v.toAdd 0 + M).toNat (v.toAdd 1 + M).toNat
          (v.toAdd 2 + M).toNat 0
        obtain ⟨b0, b1, b2, _⟩ := mkExp_apply (v₀.toAdd 0 + M).toNat (v₀.toAdd 1 + M).toNat
          (v₀.toAdd 2 + M).toNat 0
        have h1 := hge v hv i; have h2 := hge v₀ hv₀ i
        fin_cases i
        · have hi := congr_arg (fun f : Fin 4 →₀ ℕ => f 0) he
          dsimp [shiftE] at hi; rw [a0, b0] at hi; dsimp at h1 h2 ⊢; omega
        · have hi := congr_arg (fun f : Fin 4 →₀ ℕ => f 1) he
          dsimp [shiftE] at hi; rw [a1, b1] at hi; dsimp at h1 h2 ⊢; omega
        · have hi := congr_arg (fun f : Fin 4 →₀ ℕ => f 2) he
          dsimp [shiftE] at hi; rw [a2, b2] at hi; dsimp at h1 h2 ⊢; omega))
      simp [MvPolynomial.coeff_monomial, hneE]
    · intro hn; exact (hn hv₀).elim
  rw [hpQ0, MvPolynomial.coeff_zero] at hc0
  exact Finsupp.mem_support_iff.mp hv₀ hc0.symm

lemma p4_zero_eq_laurent {k : Type u} [Field k] (r : 𝒜 k 0) :
    ∃ qr : Laur3 k, (∀ v ∈ qr.coeff.support, 0 ≤ v.toAdd 0 ∧ 0 ≤ v.toAdd 1 ∧ v.toAdd 2 = 0) ∧
      p4ToFrac k r.1.1 = laurentToFrac k qr := by
  classical
  let eToV : (Fin 4 →₀ ℕ) → Multiplicative (Fin 3 → ℤ) :=
    fun e => Multiplicative.ofAdd ![(e 0 : ℤ), (e 1 : ℤ), 0]
  let qr : Laur3 k := ∑ e ∈ r.1.1.support,
    MonoidAlgebra.single (eToV e) (MvPolynomial.coeff e r.1.1)
  refine ⟨qr, fun v hv => ?_, ?_⟩
  · have hsum : qr.coeff v = ∑ e ∈ r.1.1.support,
        (Finsupp.single (eToV e) (MvPolynomial.coeff e r.1.1)) v := by
      have hqrc : qr.coeff = ∑ e ∈ r.1.1.support,
          Finsupp.single (eToV e) (MvPolynomial.coeff e r.1.1) := by
        dsimp [qr]; induction r.1.1.support using Finset.induction_on with
        | empty => rfl
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
      rw [hqrc, Finsupp.finsetSum_apply]
    obtain ⟨e, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (hsum ▸ Finsupp.mem_support_iff.mp hv)
    rw [Finsupp.single_apply] at hne
    split_ifs at hne with h
    · subst h; exact ⟨Int.natCast_nonneg _, Int.natCast_nonneg _, rfl⟩
    · exact (hne rfl).elim
  · conv_lhs => rw [r.1.1.as_sum]
    dsimp [qr]; rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    obtain ⟨h2, h3⟩ := mem_𝒜_zero_exp r he
    dsimp [eToV]; rw [laurentToFrac_single, MvPolynomial.monomial_eq, map_mul, map_finsuppProd,
      Finsupp.prod_fintype _ _ (by simp)]
    congr 1; dsimp [vecToFrac]
    rw [Fin.prod_univ_four, Fin.prod_univ_three]; simp [h2, h3, map_pow]

lemma p4_monomial_div_eq_vec {k : Type u} [Field k] {e : Fin 4 →₀ ℕ}
    {h₀ h₁ h₂ d n : ℕ} (hed : e 3 = n * d) (c : k) :
    p4ToFrac k (MvPolynomial.monomial e c) *
      (p4ToFrac k (MvPolynomial.monomial (mkExp h₀ h₁ h₂ d) 1))⁻¹ ^ n =
    laurentToFrac k (MonoidAlgebra.single (Multiplicative.ofAdd
      ![(e 0 : ℤ) - n * h₀, (e 1 : ℤ) - n * h₁, (e 2 : ℤ) - n * h₂]) c) := by
  rw [laurentToFrac_single, MvPolynomial.monomial_eq, MvPolynomial.monomial_eq,
    map_mul, map_mul, map_one, map_one, one_mul, map_finsuppProd, map_finsuppProd,
    Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp)]
  dsimp [vecToFrac]
  rw [Fin.prod_univ_four, Fin.prod_univ_four, Fin.prod_univ_three]
  obtain ⟨m0, m1, m2, m3⟩ := mkExp_apply h₀ h₁ h₂ d
  simp only [m0, m1, m2, m3, map_pow, mul_assoc]; congr 1
  have hX : ∀ j : Fin 4, p4ToFrac k (MvPolynomial.X j) ≠ 0 :=
    fun _ => p4ToFrac_ne_zero (MvPolynomial.X_ne_zero _)
  have h0 := hX 0; have h1 := hX 1; have h2 := hX 2; have h3 := hX 3
  have hz : ∀ (j : Fin 4) (a b : ℕ),
      p4ToFrac k (MvPolynomial.X j) ^ ((a : ℤ) - (n : ℤ) * (b : ℤ)) =
        p4ToFrac k (MvPolynomial.X j) ^ a * (p4ToFrac k (MvPolynomial.X j) ^ b)⁻¹ ^ n := by
    intro j a b
    have hnb : (n : ℤ) * (b : ℤ) = ((b * n : ℕ) : ℤ) := by push_cast; ring
    rw [zpow_sub₀ (hX j), zpow_natCast, hnb, zpow_natCast, div_eq_mul_inv, inv_pow, ← pow_mul]
  have h3n : p4ToFrac k (MvPolynomial.X 3) ^ (d * n) ≠ 0 := pow_ne_zero _ h3
  change (p4ToFrac k (MvPolynomial.X 0)) ^ e 0 *
      ((p4ToFrac k (MvPolynomial.X 1)) ^ e 1 *
        ((p4ToFrac k (MvPolynomial.X 2)) ^ e 2 *
          ((p4ToFrac k (MvPolynomial.X 3)) ^ e 3 *
            ((p4ToFrac k (MvPolynomial.X 0)) ^ h₀ *
              ((p4ToFrac k (MvPolynomial.X 1)) ^ h₁ *
                ((p4ToFrac k (MvPolynomial.X 2)) ^ h₂ *
                  (p4ToFrac k (MvPolynomial.X 3)) ^ d)))⁻¹ ^ n))) =
    (p4ToFrac k (MvPolynomial.X 0)) ^ ((e 0 : ℤ) - n * h₀) *
      ((p4ToFrac k (MvPolynomial.X 1)) ^ ((e 1 : ℤ) - n * h₁) *
        (p4ToFrac k (MvPolynomial.X 2)) ^ ((e 2 : ℤ) - n * h₂))
  rw [hz 0, hz 1, hz 2, hed, show n * d = d * n by ring, mul_inv, mul_inv, mul_inv,
    mul_pow, mul_pow, mul_pow, inv_pow (p4ToFrac k (MvPolynomial.X 3) ^ d), ← pow_mul]
  calc _ = (p4ToFrac k (MvPolynomial.X 0) ^ e 0 * (p4ToFrac k (MvPolynomial.X 0) ^ h₀)⁻¹ ^ n) *
           (p4ToFrac k (MvPolynomial.X 1) ^ e 1 * (p4ToFrac k (MvPolynomial.X 1) ^ h₁)⁻¹ ^ n) *
           (p4ToFrac k (MvPolynomial.X 2) ^ e 2 * (p4ToFrac k (MvPolynomial.X 2) ^ h₂)⁻¹ ^ n) *
           (p4ToFrac k (MvPolynomial.X 3) ^ (d * n) *
             (p4ToFrac k (MvPolynomial.X 3) ^ (d * n))⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ h3n, mul_one]; ring

def conePred (h₀ h₁ h₂ d : ℕ) (v : Fin 3 → ℤ) : Prop :=
  ∃ n : ℕ, 0 ≤ v 0 + n * h₀ ∧ 0 ≤ v 1 + n * h₁ ∧ 0 ≤ v 2 + n * h₂ ∧
    v 2 + n * h₂ ≤ 2 * (n * d) ∧
    (n * d : ℤ) ≤ (v 0 + n * h₀) + (v 1 + n * h₁) + (v 2 + n * h₂)

lemma conePred_mono {h₀ h₁ h₂ d n n' : ℕ} (h1 : h₂ ≤ 2 * d) (h2 : d ≤ h₀ + h₁ + h₂)
    {v : Fin 3 → ℤ} (hnn : n ≤ n')
    (hn : 0 ≤ v 0 + n * h₀ ∧ 0 ≤ v 1 + n * h₁ ∧ 0 ≤ v 2 + n * h₂ ∧
      v 2 + n * h₂ ≤ 2 * (n * d) ∧
      (n * d : ℤ) ≤ (v 0 + n * h₀) + (v 1 + n * h₁) + (v 2 + n * h₂)) :
    0 ≤ v 0 + n' * h₀ ∧ 0 ≤ v 1 + n' * h₁ ∧ 0 ≤ v 2 + n' * h₂ ∧
      v 2 + n' * h₂ ≤ 2 * (n' * d) ∧
      (n' * d : ℤ) ≤ (v 0 + n' * h₀) + (v 1 + n' * h₁) + (v 2 + n' * h₂) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hnn
  push_cast
  have ht0 : (0 : ℤ) ≤ (t : ℤ) * h₀ := by positivity
  have ht1 : (0 : ℤ) ≤ (t : ℤ) * h₁ := by positivity
  have ht2 : (0 : ℤ) ≤ (t : ℤ) * h₂ := by positivity
  have hc1 : (t : ℤ) * h₂ ≤ 2 * ((t : ℤ) * d) := by
    have : (h₂ : ℤ) ≤ 2 * d := by exact_mod_cast h1
    nlinarith
  have hc2 : (t : ℤ) * d ≤ (t : ℤ) * h₀ + (t : ℤ) * h₁ + (t : ℤ) * h₂ := by
    have : (d : ℤ) ≤ h₀ + h₁ + h₂ := by exact_mod_cast h2
    nlinarith
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

lemma range_awayToFrac_twist {k : Type u} [Field k] {r : 𝒜 k 0} (hr : r ≠ 0)
    {m h₀ h₁ h₂ d : ℕ} (hm : 0 < m) (h1 : h₂ ≤ 2 * d) (h2 : d ≤ h₀ + h₁ + h₂) (z : Frac4 k) :
    (∃ u : HomogeneousLocalization.Away (𝒜 k) ((r : SRing k) ^ m * mkS k h₀ h₁ h₂ d h1 h2),
      awayToFrac (mul_ne_zero (pow_ne_zero m fun h0 => hr (Subtype.ext h0))
        (mkS_ne_zero k h₀ h₁ h₂ d h1 h2)) u = z) ↔
      ∃ (N : ℕ) (q : Laur3 k),
        (∀ v ∈ q.coeff.support, conePred h₀ h₁ h₂ d v.toAdd) ∧
        p4ToFrac k (r.1.1 ^ N) * z = laurentToFrac k q := by
  classical
  let h := mkS k h₀ h₁ h₂ d h1 h2
  let rh : SRing k := (r : SRing k) ^ m * h
  have hrp : p4ToFrac k r.1.1 ≠ 0 :=
    p4ToFrac_ne_zero fun h0 => hr (Subtype.ext (Subtype.ext h0))
  have hrh_deg : rh ∈ 𝒜 k d := by
    have hr0 : (r : SRing k) ^ m ∈ 𝒜 k 0 := by simpa using SetLike.pow_mem_graded m r.2
    simpa using SetLike.mul_mem_graded hr0 (mkS_mem_𝒜 k h₀ h₁ h₂ d h1 h2)
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨n, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (𝒜 k) hrh_deg u
    let mkV : (Fin 4 →₀ ℕ) → Multiplicative (Fin 3 → ℤ) := fun e =>
      Multiplicative.ofAdd ![(e 0 : ℤ) - n * h₀, (e 1 : ℤ) - n * h₁, (e 2 : ℤ) - n * h₂]
    let q : Laur3 k := ∑ e ∈ a.1.support,
      MonoidAlgebra.single (mkV e) (MvPolynomial.coeff e a.1)
    refine ⟨m * n, q, fun v hv => ?_, ?_⟩
    · have hqc : q.coeff = ∑ e ∈ a.1.support,
          Finsupp.single (mkV e) (MvPolynomial.coeff e a.1) := by
        dsimp [q]; induction a.1.support using Finset.induction_on with
        | empty => rfl
        | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, ← ih]; rfl
      have hsum : q.coeff v = ∑ e ∈ a.1.support,
          (Finsupp.single (mkV e) (MvPolynomial.coeff e a.1)) v := by
        rw [hqc, Finsupp.finsetSum_apply]
      obtain ⟨e, hea, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        (hsum ▸ Finsupp.mem_support_iff.mp hv)
      rw [Finsupp.single_apply] at hne
      split_ifs at hne with heq
      · subst heq
        have hg := a.2 e hea; have hd' : e 3 = n * d := ha e hea
        dsimp [goodExp] at hg; refine ⟨n, ?_⟩
        change 0 ≤ ((e 0 : ℤ) - n * h₀) + n * h₀ ∧ 0 ≤ ((e 1 : ℤ) - n * h₁) + n * h₁ ∧
          0 ≤ ((e 2 : ℤ) - n * h₂) + n * h₂ ∧ ((e 2 : ℤ) - n * h₂) + n * h₂ ≤ 2 * (n * d) ∧
          (n * d : ℤ) ≤ (((e 0 : ℤ) - n * h₀) + n * h₀) +
            (((e 1 : ℤ) - n * h₁) + n * h₁) + (((e 2 : ℤ) - n * h₂) + n * h₂)
        omega
      · exact (hne rfl).elim
    · rw [awayToFrac_mk]
      have hrhv : rh.1 = r.1.1 ^ m * h.1 := rfl
      rw [hrhv, map_mul, map_pow, mul_inv, mul_pow, inv_pow (p4ToFrac k (r.1.1 ^ m)),
        map_pow, ← pow_mul, ← inv_pow]
      have hcancel : p4ToFrac k r.1.1 ^ (m * n) *
          (p4ToFrac k a.1 * ((p4ToFrac k r.1.1)⁻¹ ^ (m * n) * (p4ToFrac k h.1)⁻¹ ^ n)) =
          p4ToFrac k a.1 * (p4ToFrac k h.1)⁻¹ ^ n := by
        have hrn : p4ToFrac k r.1.1 ^ (m * n) ≠ 0 := pow_ne_zero _ hrp
        rw [inv_pow (p4ToFrac k r.1.1)]
        calc _ = p4ToFrac k a.1 * (p4ToFrac k h.1)⁻¹ ^ n *
                 (p4ToFrac k r.1.1 ^ (m * n) * (p4ToFrac k r.1.1 ^ (m * n))⁻¹) := by ring
          _ = _ := by rw [mul_inv_cancel₀ hrn, mul_one]
      rw [hcancel]; conv_lhs => rw [a.1.as_sum]
      rw [map_sum, Finset.sum_mul]; dsimp [q]; rw [map_sum]
      exact Finset.sum_congr rfl fun e hea =>
        p4_monomial_div_eq_vec (ha e hea) (MvPolynomial.coeff e a.1)
  · rintro ⟨N, q, hq, hz⟩
    choose nv hnv using fun v : q.coeff.support => hq v.1 v.2
    let n : ℕ := max (q.coeff.support.attach.sup nv) N
    have hmn : N ≤ m * n := le_trans (le_max_right _ _) (Nat.le_mul_of_pos_left n hm)
    let mkE : Multiplicative (Fin 3 → ℤ) → (Fin 4 →₀ ℕ) := fun v =>
      mkExp (v.toAdd 0 + n * h₀).toNat (v.toAdd 1 + n * h₁).toNat
        (v.toAdd 2 + n * h₂).toNat (n * d)
    have hv_ok : ∀ v : q.coeff.support,
        0 ≤ v.1.toAdd 0 + n * h₀ ∧ 0 ≤ v.1.toAdd 1 + n * h₁ ∧ 0 ≤ v.1.toAdd 2 + n * h₂ ∧
        v.1.toAdd 2 + n * h₂ ≤ 2 * (n * d) ∧
        (n * d : ℤ) ≤ (v.1.toAdd 0 + n * h₀) + (v.1.toAdd 1 + n * h₁) +
          (v.1.toAdd 2 + n * h₂) := fun v =>
      conePred_mono h1 h2 (le_trans (Finset.le_sup (Finset.mem_attach _ v)) (le_max_left _ _))
        (hnv v)
    let a₀ : SRing k := ∑ v ∈ q.coeff.support.attach,
      ⟨MvPolynomial.monomial (mkE v.1) (q.coeff v.1), monomial_mem_SRing (by
        obtain ⟨p0, p1, p2, p3, p4⟩ := hv_ok v
        exact goodExp_mkExp (by omega) (by omega)) (q.coeff v.1)⟩
    have ha₀_deg : a₀ ∈ 𝒜 k (n * d) := Submodule.sum_mem _ fun v _ =>
      monomial_mem_𝒜 (by
        obtain ⟨p0, p1, p2, p3, p4⟩ := hv_ok v
        exact goodExp_mkExp (by omega) (by omega)) (q.coeff v.1)
        (mkExp_apply _ _ _ (n * d)).2.2.2
    let a : SRing k := (r : SRing k) ^ (m * n - N) * a₀
    have ha_deg : a ∈ 𝒜 k (n • d) := by
      have hr0 : (r : SRing k) ^ (m * n - N) ∈ 𝒜 k 0 := by
        simpa using SetLike.pow_mem_graded _ r.2
      simpa using SetLike.mul_mem_graded hr0 ha₀_deg
    refine ⟨HomogeneousLocalization.Away.mk (𝒜 k) hrh_deg n a ha_deg, ?_⟩
    have ha₀_eq : p4ToFrac k a₀.1 * (p4ToFrac k h.1)⁻¹ ^ n = laurentToFrac k q := by
      have hval : a₀.1 = ∑ v ∈ q.coeff.support.attach, MvPolynomial.monomial (mkE v.1) (q.coeff v.1) :=
        AddSubmonoidClass.coe_finsetSum _ _
      rw [hval, map_sum, Finset.sum_mul]
      have hqs : q = ∑ v ∈ q.coeff.support, MonoidAlgebra.single v (q.coeff v) := by
        have h1 : q.coeff = ∑ v ∈ q.coeff.support, Finsupp.single v (q.coeff v) :=
          (Finsupp.sum_single q.coeff).symm
        have h2 : (∑ v ∈ q.coeff.support, MonoidAlgebra.single v (q.coeff v) : Laur3 k).coeff =
            ∑ v ∈ q.coeff.support, Finsupp.single v (q.coeff v) := by
          induction q.coeff.support using Finset.induction_on with
          | empty => rfl
          | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
        exact MonoidAlgebra.ext (Finsupp.ext fun u => by rw [h2, ← h1])
      conv_rhs => rw [hqs]
      rw [map_sum, ← Finset.sum_attach (s := q.coeff.support)]
      refine Finset.sum_congr rfl fun v _ => ?_
      dsimp only [mkE, h, mkS]; rw [p4_monomial_div_eq_vec (mkExp_apply _ _ _ (n * d)).2.2.2]
      obtain ⟨p0, p1, p2, _, _⟩ := hv_ok v
      obtain ⟨e0, e1, e2, _⟩ := mkExp_apply (v.1.toAdd 0 + n * h₀).toNat
        (v.1.toAdd 1 + n * h₁).toNat (v.1.toAdd 2 + n * h₂).toNat (n * d)
      congr 2; apply Multiplicative.toAdd.injective; funext i
      dsimp [mkE]; fin_cases i
      · change ((mkExp _ _ _ _) 0 : ℤ) - n * h₀ = v.1.toAdd 0; rw [e0]; omega
      · change ((mkExp _ _ _ _) 1 : ℤ) - n * h₁ = v.1.toAdd 1; rw [e1]; omega
      · change ((mkExp _ _ _ _) 2 : ℤ) - n * h₂ = v.1.toAdd 2; rw [e2]; omega
    apply mul_left_cancel₀ (pow_ne_zero N hrp)
    rw [map_pow] at hz
    rw [hz, ← ha₀_eq, awayToFrac_mk]
    have hav : a.1 = r.1.1 ^ (m * n - N) * a₀.1 := rfl
    have hrhv : rh.1 = r.1.1 ^ m * h.1 := rfl
    rw [hav, hrhv, map_mul, map_mul, map_pow, map_pow, mul_inv, mul_pow, ← inv_pow, ← pow_mul]
    have hsplit : p4ToFrac k r.1.1 ^ N * p4ToFrac k r.1.1 ^ (m * n - N) =
        p4ToFrac k r.1.1 ^ (m * n) := by rw [← pow_add, Nat.add_sub_of_le hmn]
    have hrn : p4ToFrac k r.1.1 ^ (m * n) ≠ 0 := pow_ne_zero _ hrp
    calc p4ToFrac k r.1.1 ^ N *
          (p4ToFrac k r.1.1 ^ (m * n - N) * p4ToFrac k a₀.1 *
            ((p4ToFrac k r.1.1)⁻¹ ^ (m * n) * (p4ToFrac k h.1)⁻¹ ^ n))
        = (p4ToFrac k r.1.1 ^ N * p4ToFrac k r.1.1 ^ (m * n - N)) *
            (p4ToFrac k r.1.1)⁻¹ ^ (m * n) *
            (p4ToFrac k a₀.1 * (p4ToFrac k h.1)⁻¹ ^ n) := by ring
      _ = p4ToFrac k a₀.1 * (p4ToFrac k h.1)⁻¹ ^ n := by
          rw [hsplit, inv_pow, mul_inv_cancel₀ hrn, one_mul]

lemma fMor_preimage_basicOpen (k : Type u) [Field k] (r : 𝒜 k 0) (j : Fin 4) :
    ((fMor k) ⁻¹ᵁ PrimeSpectrum.basicOpen r) ⊓ UChart k j =
      Proj.basicOpen (𝒜 k) ((r : SRing k) * sGen k j) := by
  let ι := Proj.awayι (𝒜 k) (sGen k j) (sGen_mem_𝒜 k j) zero_lt_one
  have hrng : ι.opensRange = UChart k j :=
    Proj.opensRange_awayι (𝒜 k) (sGen k j) (sGen_mem_𝒜 k j) zero_lt_one
  have hrj : (r : SRing k) * sGen k j ∈ 𝒜 k 1 := by
    simpa using SetLike.mul_mem_graded r.2 (sGen_mem_𝒜 k j)
  have hmk_eq : HomogeneousLocalization.Away.mk (𝒜 k) (sGen_mem_𝒜 k j) 1
      ((r : SRing k) * sGen k j) (by simpa using hrj) =
      HomogeneousLocalization.fromZeroRingHom (𝒜 k) (Submonoid.powers (sGen k j)) r := by
    apply awayToFrac_injective (sGen_ne_zero k j) (sGen_mem_𝒜 k j)
    rw [awayToFrac_mk, awayToFrac_fromZero, pow_one]
    change p4ToFrac k (r.1.1 * (sGen k j).1) * (p4ToFrac k (sGen k j).1)⁻¹ = _
    rw [map_mul, mul_assoc,
      mul_inv_cancel₀ (p4ToFrac_ne_zero fun h0 => sGen_ne_zero k j (Subtype.ext h0)), mul_one]
  have hiff : ∀ P : Spec (.of (HomogeneousLocalization.Away (𝒜 k) (sGen k j))),
      ι.base P ∈ (fMor k) ⁻¹ᵁ PrimeSpectrum.basicOpen r ↔
        ι.base P ∈ Proj.basicOpen (𝒜 k) ((r : SRing k) * sGen k j) := fun P => by
    have hL : (ι.base P ∈ (fMor k) ⁻¹ᵁ PrimeSpectrum.basicOpen r) ↔
        HomogeneousLocalization.fromZeroRingHom (𝒜 k)
          (Submonoid.powers (sGen k j)) r ∉ P.asIdeal := by
      change P ∈ (ι ≫ fMor k) ⁻¹ᵁ PrimeSpectrum.basicOpen r ↔ _
      rw [Proj.awayι_toSpecZero]; rfl
    have hR : (ι.base P ∈ Proj.basicOpen (𝒜 k) ((r : SRing k) * sGen k j)) ↔
        HomogeneousLocalization.fromZeroRingHom (𝒜 k)
          (Submonoid.powers (sGen k j)) r ∉ P.asIdeal := by
      change P ∈ ι ⁻¹ᵁ Proj.basicOpen (𝒜 k) ((r : SRing k) * sGen k j) ↔ _
      rw [Proj.awayι_preimage_basicOpen (𝒜 k) (sGen_mem_𝒜 k j) zero_lt_one hrj zero_lt_one]
      change HomogeneousLocalization.Away.isLocalizationElem (sGen_mem_𝒜 k j) hrj ∉ P.asIdeal ↔ _
      have hiso_el : HomogeneousLocalization.Away.isLocalizationElem (sGen_mem_𝒜 k j) hrj =
          HomogeneousLocalization.Away.mk (𝒜 k) (sGen_mem_𝒜 k j) 1
            ((r : SRing k) * sGen k j) (by simpa using hrj) := by
        rw [HomogeneousLocalization.ext_iff_val]; simp [HomogeneousLocalization.Away.val_mk,
          HomogeneousLocalization.Away.isLocalizationElem]
      rw [hiso_el, hmk_eq]
    exact hL.trans hR.symm
  ext x; constructor
  · rintro ⟨hxr, hxj⟩
    rw [← hrng] at hxj; obtain ⟨P, rfl⟩ := hxj
    exact (hiff P).mp hxr
  · intro hx
    have hxj : x ∈ UChart k j := (Proj.basicOpen_mul (𝒜 k) (r : SRing k) (sGen k j) ▸ hx).2
    have hxj' := hxj; rw [← hrng] at hxj'; obtain ⟨P, rfl⟩ := hxj'
    exact ⟨(hiff P).mpr hx, hxj⟩

/-! ### Part C: General cocycle-glued line bundles and `LBun k : (XSch k).Modules` -/

section GluedLineBundle

variable {Z : Scheme.{u}} {m : ℕ}

def GluedSec (U : Fin m → Z.Opens) (g : ∀ i j : Fin m, Units Γ(Z, U i ⊓ U j))
    (W : Z.Opens) : Type u :=
  { σ : ∀ i : Fin m, Γ(Z, W ⊓ U i) // ∀ i j : Fin m,
      Z.presheaf.map (homOfLE (inf_le_inf_left W inf_le_left)).op (σ i) =
      Z.presheaf.map (homOfLE (inf_le_right : W ⊓ (U i ⊓ U j) ≤ U i ⊓ U j)).op (g i j).val *
        Z.presheaf.map (homOfLE (inf_le_inf_left W inf_le_right)).op (σ j) }

noncomputable instance gluedSecAddCommGroup (U : Fin m → Z.Opens)
    (g : ∀ i j : Fin m, Units Γ(Z, U i ⊓ U j)) (W : Z.Opens) :
    AddCommGroup (GluedSec U g W) where
  zero := ⟨fun _ => 0, fun _ _ => by simp⟩
  add a b := ⟨fun i => a.1 i + b.1 i, fun i j => by
    rw [map_add, map_add, a.2 i j, b.2 i j, mul_add]⟩
  neg a := ⟨fun i => -a.1 i, fun i j => by rw [map_neg, map_neg, a.2 i j, mul_neg]⟩
  sub a b := ⟨fun i => a.1 i - b.1 i, fun i j => by
    rw [map_sub, map_sub, a.2 i j, b.2 i j, mul_sub]⟩
  nsmul n a := ⟨fun i => n • a.1 i, fun i j => by
    rw [map_nsmul, map_nsmul, a.2 i j, mul_smul_comm]⟩
  zsmul n a := ⟨fun i => n • a.1 i, fun i j => by
    rw [map_zsmul, map_zsmul, a.2 i j, mul_smul_comm]⟩
  add_assoc _ _ _ := Subtype.ext (funext fun _ => add_assoc _ _ _)
  zero_add _ := Subtype.ext (funext fun _ => zero_add _)
  add_zero _ := Subtype.ext (funext fun _ => add_zero _)
  add_comm _ _ := Subtype.ext (funext fun _ => add_comm _ _)
  neg_add_cancel _ := Subtype.ext (funext fun _ => neg_add_cancel _)
  sub_eq_add_neg _ _ := Subtype.ext (funext fun _ => sub_eq_add_neg _ _)
  nsmul_zero _ := Subtype.ext (funext fun _ => zero_nsmul _)
  nsmul_succ _ _ := Subtype.ext (funext fun _ => succ_nsmul _ _)
  zsmul_zero' _ := Subtype.ext (funext fun _ => zero_zsmul _)
  zsmul_succ' _ _ := Subtype.ext (funext fun _ => SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := Subtype.ext (funext fun _ => SubNegMonoid.zsmul_neg' _ _)

lemma rmap_comp {Z : Scheme.{u}} {A B C : Z.Opens} (h₁ : A ≤ B) (h₂ : B ≤ C) (s : Γ(Z, C)) :
    Z.presheaf.map (homOfLE h₁).op (Z.presheaf.map (homOfLE h₂).op s) =
      Z.presheaf.map (homOfLE (h₁.trans h₂)).op s := by
  rw [← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]

noncomputable instance gluedSecModule (U : Fin m → Z.Opens)
    (g : ∀ i j : Fin m, Units Γ(Z, U i ⊓ U j)) (W : Z.Opens) :
    Module (Z.ringCatSheaf.obj.obj (op W)) (GluedSec U g W) where
  smul r a := ⟨fun i => Z.presheaf.map (homOfLE (inf_le_left : W ⊓ U i ≤ W)).op (r : Γ(Z, W)) * a.1 i,
    fun i j => by
      let r' : Γ(Z, W) := r
      change Z.presheaf.map _ (Z.presheaf.map _ r' * a.1 i) =
        Z.presheaf.map _ (g i j).val * Z.presheaf.map _ (Z.presheaf.map _ r' * a.1 j)
      rw [map_mul, map_mul, rmap_comp, rmap_comp, a.2 i j]; ring⟩
  one_smul a := Subtype.ext (funext fun _ => by change Z.presheaf.map _ 1 * _ = _; simp)
  mul_smul r s a := Subtype.ext (funext fun _ => by
    let r' : Γ(Z, W) := r; let s' : Γ(Z, W) := s
    change Z.presheaf.map _ (r' * s') * a.1 _ =
      Z.presheaf.map _ r' * (Z.presheaf.map _ s' * a.1 _)
    rw [map_mul, mul_assoc])
  smul_zero _ := Subtype.ext (funext fun _ => mul_zero _)
  smul_add _ _ _ := Subtype.ext (funext fun _ => mul_add _ _ _)
  add_smul r s a := Subtype.ext (funext fun _ => by
    let r' : Γ(Z, W) := r; let s' : Γ(Z, W) := s
    change Z.presheaf.map _ (r' + s') * a.1 _ =
      Z.presheaf.map _ r' * a.1 _ + Z.presheaf.map _ s' * a.1 _
    rw [map_add, add_mul])
  zero_smul _ := Subtype.ext (funext fun _ => by
    change Z.presheaf.map _ 0 * _ = 0; rw [map_zero, zero_mul])

noncomputable def gluedRes (U : Fin m → Z.Opens) (g : ∀ i j : Fin m, Units Γ(Z, U i ⊓ U j))
    {W₁ W₂ : Z.Opens} (h : W₁ ≤ W₂) : GluedSec U g W₂ →+ GluedSec U g W₁ where
  toFun a := ⟨fun i => Z.presheaf.map (homOfLE (inf_le_inf_right (U i) h)).op (a.1 i),
    fun i j => by
      have := congr_arg (Z.presheaf.map (homOfLE (inf_le_inf_right (U i ⊓ U j) h)).op) (a.2 i j)
      rw [map_mul, rmap_comp, rmap_comp, rmap_comp] at this
      rw [rmap_comp, rmap_comp]; exact this⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)

noncomputable def gluedAbPresheaf (U : Fin m → Z.Opens)
    (g : ∀ i j : Fin m, Units Γ(Z, U i ⊓ U j)) : (Opens Z)ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj W := AddCommGrpCat.of (GluedSec U g W.unop)
  map f := AddCommGrpCat.ofHom (gluedRes U g (leOfHom f.unop))
  map_id W := AddCommGrpCat.ext fun a => Subtype.ext (funext fun i => by
    change Z.presheaf.map (𝟙 (op (W.unop ⊓ U i))) (a.1 i) = a.1 i
    rw [Z.presheaf.map_id]; rfl)
  map_comp _ _ := AddCommGrpCat.ext fun a => Subtype.ext (funext fun _ => (rmap_comp _ _ _).symm)

noncomputable instance instModuleGluedAbPresheaf (U : Fin m → Z.Opens)
    (g : ∀ i j : Fin m, Units Γ(Z, U i ⊓ U j)) (W : (Opens Z)ᵒᵖ) :
    Module (Z.ringCatSheaf.obj.obj W) ((gluedAbPresheaf U g).obj W) :=
  inferInstanceAs (Module (Z.ringCatSheaf.obj.obj (op W.unop)) (GluedSec U g W.unop))

noncomputable def gluedLineBundle (U : Fin m → Z.Opens)
    (g : ∀ i j : Fin m, Units Γ(Z, U i ⊓ U j)) : Z.Modules where
  val := PresheafOfModules.ofPresheaf (gluedAbPresheaf U g)
    (fun {W₂ W₁} f r a => Subtype.ext (funext fun i => by
      let r' : Γ(Z, W₂.unop) := r
      have h1 := map_mul (ConcreteCategory.hom
        (Z.presheaf.map (homOfLE (inf_le_inf_right (U i) (leOfHom f.unop))).op))
        (Z.presheaf.map (homOfLE (inf_le_left : W₂.unop ⊓ U i ≤ W₂.unop)).op r') (a.1 i)
      have h2 : Z.presheaf.map f r' = Z.presheaf.map (homOfLE (leOfHom f.unop)).op r' :=
        congr_arg (fun mor => Z.presheaf.map mor r') (Subsingleton.elim f _)
      have h3 : Z.presheaf.map (homOfLE (inf_le_left : W₁.unop ⊓ U i ≤ W₁.unop)).op
          (Z.presheaf.map f r') =
          Z.presheaf.map (homOfLE ((inf_le_inf_right (U i) (leOfHom f.unop)).trans
            (inf_le_left : W₂.unop ⊓ U i ≤ W₂.unop))).op r' := by
        rw [h2, rmap_comp]
      exact h1.trans (congr_arg (· * Z.presheaf.map
        (homOfLE (inf_le_inf_right (U i) (leOfHom f.unop))).op (a.1 i))
        ((rmap_comp _ _ r').trans h3.symm))))
  isSheaf := by
    rw [Presheaf.isSheaf_iff_isSheaf_comp _ _ (forget AddCommGrpCat.{u}),
      isSheaf_iff_isSheaf_of_type]
    intro W S hS fam hfam
    have hZsh : Presieve.IsSheaf (Opens.grothendieckTopology Z)
        (Z.presheaf ⋙ forget CommRingCat.{u}) :=
      (isSheaf_iff_isSheaf_of_type _ _).mp
        (Presheaf.isSheaf_comp_of_isSheaf _ Z.presheaf (forget CommRingCat.{u}) Z.sheaf.2)
    have hcomp_i : ∀ i : Fin m, ∃! si : Γ(Z, W ⊓ U i),
        ∀ (V : Z.Opens) (fV : V ⟶ W) (hfV : S.arrows fV),
          Z.presheaf.map (homOfLE (inf_le_inf_right (U i) (leOfHom fV))).op si =
            (fam fV hfV).1 i := by
      intro i
      let Si : Sieve (W ⊓ U i) := Sieve.pullback (homOfLE inf_le_left) S
      have hSi : Si ∈ Opens.grothendieckTopology Z (W ⊓ U i) :=
        (Opens.grothendieckTopology Z).pullback_stable (homOfLE inf_le_left) hS
      let fami : Si.arrows.FamilyOfElements (Z.presheaf ⋙ forget CommRingCat.{u}) :=
        fun V fV hfV => Z.presheaf.map (homOfLE (le_inf (le_refl V)
          ((leOfHom fV).trans inf_le_right))).op ((fam (fV ≫ homOfLE inf_le_left) hfV).1 i)
      have hfami : fami.Compatible := fun _ _ Q g₁ g₂ f₁ _ hf₁ hf₂ _ => by
        have hQ := congr_arg (fun t : GluedSec U g Q => t.1 i)
          (hfam g₁ g₂ hf₁ hf₂ (Subsingleton.elim _ _))
        have hg₁ : g₁ = homOfLE (leOfHom g₁) := Subsingleton.elim _ _
        have hg₂ : g₂ = homOfLE (leOfHom g₂) := Subsingleton.elim _ _
        change Z.presheaf.map g₁.op (Z.presheaf.map _ _) = Z.presheaf.map g₂.op (Z.presheaf.map _ _)
        change Z.presheaf.map (homOfLE (inf_le_inf_right (U i) (leOfHom g₁))).op _ =
          Z.presheaf.map (homOfLE (inf_le_inf_right (U i) (leOfHom g₂))).op _ at hQ
        rw [hg₁, hg₂, rmap_comp, rmap_comp]
        have := congr_arg (Z.presheaf.map (homOfLE (le_inf le_rfl
          ((leOfHom g₁).trans ((leOfHom f₁).trans inf_le_right)))).op) hQ
        rwa [rmap_comp, rmap_comp] at this
      obtain ⟨si, hsi_gl, hsi_un⟩ := hZsh Si hSi fami hfami
      refine ⟨si, fun V fV hfV => ?_, fun si' hsi' => hsi_un si' fun V fV hfV => ?_⟩
      · have hm : Si.arrows (homOfLE (inf_le_inf_right (U i) (leOfHom fV))) :=
          S.downward_closed hfV (homOfLE inf_le_left)
        have h1 : Z.presheaf.map (homOfLE (inf_le_inf_right (U i) (leOfHom fV))).op si =
            fami _ hm := hsi_gl _ hm
        rw [h1]; dsimp [fami]
        have h2 := congr_arg (fun t : GluedSec U g (V ⊓ U i) => t.1 i)
          (hfam (𝟙 _) (homOfLE inf_le_left) hm hfV (Subsingleton.elim _ _))
        change Z.presheaf.map _ _ = Z.presheaf.map _ _ at h2
        have h3 := congr_arg (Z.presheaf.map (homOfLE (le_inf le_rfl inf_le_right)).op) h2
        rw [rmap_comp, rmap_comp] at h3
        refine h3.trans ?_
        change Z.presheaf.map (𝟙 (op (V ⊓ U i))) _ = _; rw [Z.presheaf.map_id]; rfl
      · dsimp [fami]; rw [← hsi' V (fV ≫ homOfLE inf_le_left) hfV, rmap_comp]; rfl
    choose si hsi hsi_u using hcomp_i
    have hcoc_s : ∀ i j : Fin m,
        Z.presheaf.map (homOfLE (inf_le_inf_left W inf_le_left)).op (si i) =
        Z.presheaf.map (homOfLE (inf_le_right : W ⊓ (U i ⊓ U j) ≤ U i ⊓ U j)).op (g i j).val *
          Z.presheaf.map (homOfLE (inf_le_inf_left W inf_le_right)).op (si j) := by
      intro i j
      refine TopCat.Presheaf.section_ext Z.sheaf (W ⊓ (U i ⊓ U j)) _ _ fun x hx => ?_
      obtain ⟨V, fV, hfV, hxV⟩ := hS x hx.1
      have hloc : Z.presheaf.map (homOfLE (inf_le_inf_right _ (leOfHom fV))).op
          (Z.presheaf.map (homOfLE (inf_le_inf_left W inf_le_left)).op (si i)) =
          Z.presheaf.map (homOfLE (inf_le_inf_right _ (leOfHom fV))).op
            (Z.presheaf.map (homOfLE (inf_le_right : W ⊓ (U i ⊓ U j) ≤ U i ⊓ U j)).op (g i j).val *
              Z.presheaf.map (homOfLE (inf_le_inf_left W inf_le_right)).op (si j)) := by
        rw [map_mul, rmap_comp, rmap_comp, rmap_comp]
        have hi := congr_arg (Z.presheaf.map
          (homOfLE (inf_le_inf_left V (inf_le_left : U i ⊓ U j ≤ U i))).op) (hsi i V fV hfV)
        have hj := congr_arg (Z.presheaf.map
          (homOfLE (inf_le_inf_left V (inf_le_right : U i ⊓ U j ≤ U j))).op) (hsi j V fV hfV)
        rw [rmap_comp] at hi hj; rw [hi, hj]; exact (fam fV hfV).2 i j
      have hg1 := Z.presheaf.germ_res_apply (homOfLE (inf_le_inf_right _ (leOfHom fV)))
        x ⟨hxV, hx.2⟩ (Z.presheaf.map (homOfLE (inf_le_inf_left W inf_le_left)).op (si i))
      have hg2 := Z.presheaf.germ_res_apply (homOfLE (inf_le_inf_right _ (leOfHom fV)))
        x ⟨hxV, hx.2⟩
        (Z.presheaf.map (homOfLE (inf_le_right : W ⊓ (U i ⊓ U j) ≤ U i ⊓ U j)).op (g i j).val *
          Z.presheaf.map (homOfLE (inf_le_inf_left W inf_le_right)).op (si j))
      exact hg1.symm.trans ((congr_arg _ hloc).trans hg2)
    exact ⟨⟨si, hcoc_s⟩, fun V fV hfV => Subtype.ext (funext fun i => hsi i V fV hfV),
      fun t ht => Subtype.ext (funext fun i => hsi_u i (t.1 i) fun V fV hfV =>
        congr_arg (fun a : GluedSec U g V => a.1 i) (ht fV hfV))⟩

noncomputable def gluedTriv (U : Fin m → Z.Opens)
    (g : ∀ i j : Fin m, Units Γ(Z, U i ⊓ U j))
    (hdiag : ∀ i : Fin m, (g i i).val = 1)
    (hcoc : ∀ (i j l : Fin m) (O : Z.Opens)
      (hij : O ≤ U i ⊓ U j) (hjl : O ≤ U j ⊓ U l) (hil : O ≤ U i ⊓ U l),
      Z.presheaf.map (homOfLE hij).op (g i j).val *
        Z.presheaf.map (homOfLE hjl).op (g j l).val =
        Z.presheaf.map (homOfLE hil).op (g i l).val)
    (i₀ : Fin m) (W : Z.Opens) (hW : W ≤ U i₀) :
    (Z.ringCatSheaf.obj.obj (op W)) ≃ₗ[Z.ringCatSheaf.obj.obj (op W)] GluedSec U g W where
  toFun r := ⟨fun j =>
      Z.presheaf.map (homOfLE (le_inf inf_le_right (inf_le_left.trans hW))).op (g j i₀).val *
        Z.presheaf.map (homOfLE (inf_le_left : W ⊓ U j ≤ W)).op (r : Γ(Z, W)),
    fun i j => by
      let r' : Γ(Z, W) := r
      change Z.presheaf.map _ (Z.presheaf.map _ _ * Z.presheaf.map _ r') =
        Z.presheaf.map _ _ * Z.presheaf.map _ (Z.presheaf.map _ _ * Z.presheaf.map _ r')
      rw [map_mul, map_mul, rmap_comp, rmap_comp, rmap_comp, rmap_comp, ← mul_assoc,
        hcoc i j i₀ (W ⊓ (U i ⊓ U j)) inf_le_right
          (le_inf (inf_le_right.trans inf_le_right) (inf_le_left.trans hW))
          (le_inf (inf_le_right.trans inf_le_left) (inf_le_left.trans hW))]⟩
  invFun σ := Z.presheaf.map (homOfLE (le_inf le_rfl hW)).op (σ.1 i₀)
  map_add' r s := Subtype.ext (funext fun _ => by
    let r' : Γ(Z, W) := r; let s' : Γ(Z, W) := s
    change Z.presheaf.map _ (g _ i₀).val * Z.presheaf.map _ (r' + s') =
      Z.presheaf.map _ (g _ i₀).val * Z.presheaf.map _ r' +
        Z.presheaf.map _ (g _ i₀).val * Z.presheaf.map _ s'
    rw [map_add, mul_add])
  map_smul' r s := Subtype.ext (funext fun _ => by
    let r' : Γ(Z, W) := r; let s' : Γ(Z, W) := s
    change Z.presheaf.map _ _ * Z.presheaf.map _ (r' * s') =
      Z.presheaf.map _ r' * (Z.presheaf.map _ _ * Z.presheaf.map _ s')
    rw [map_mul]; ring)
  left_inv r := by
    let r' : Γ(Z, W) := r
    change Z.presheaf.map _ (Z.presheaf.map _ (g i₀ i₀).val * Z.presheaf.map _ r') = r'
    rw [map_mul, rmap_comp, rmap_comp, hdiag i₀, map_one, one_mul]
    change Z.presheaf.map (𝟙 (op W)) r' = r'; rw [Z.presheaf.map_id]; rfl
  right_inv σ := Subtype.ext (funext fun j => by
    dsimp only; rw [rmap_comp]
    have heq := congr_arg (Z.presheaf.map
      (homOfLE (le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans hW)))).op) (σ.2 j i₀)
    rw [map_mul, rmap_comp, rmap_comp, rmap_comp] at heq
    refine heq.symm.trans ?_
    change Z.presheaf.map (𝟙 (op (W ⊓ U j))) (σ.1 j) = σ.1 j; rw [Z.presheaf.map_id]; rfl)

lemma gluedTriv_nat (U : Fin m → Z.Opens) (g : ∀ i j : Fin m, Units Γ(Z, U i ⊓ U j))
    (hdiag : ∀ i, (g i i).val = 1)
    (hcoc : ∀ (i j l : Fin m) (O : Z.Opens)
      (hij : O ≤ U i ⊓ U j) (hjl : O ≤ U j ⊓ U l) (hil : O ≤ U i ⊓ U l),
      Z.presheaf.map (homOfLE hij).op (g i j).val *
        Z.presheaf.map (homOfLE hjl).op (g j l).val =
        Z.presheaf.map (homOfLE hil).op (g i l).val)
    (i₀ : Fin m) {W₁ W₂ : Z.Opens} (h₁₂ : W₁ ≤ W₂) (h₂ : W₂ ≤ U i₀) (r : Γ(Z, W₂)) :
    (gluedRes U g h₁₂) (gluedTriv U g hdiag hcoc i₀ W₂ h₂ r) =
      gluedTriv U g hdiag hcoc i₀ W₁ (h₁₂.trans h₂) (Z.presheaf.map (homOfLE h₁₂).op r) :=
  Subtype.ext (funext fun j => by
    change Z.presheaf.map _ (Z.presheaf.map _ (g j i₀).val * Z.presheaf.map _ r) =
      Z.presheaf.map _ (g j i₀).val * Z.presheaf.map _ (Z.presheaf.map _ r)
    rw [map_mul, rmap_comp, rmap_comp, rmap_comp])

noncomputable def gluedTrivIso (U : Fin m → Z.Opens) (g : ∀ i j : Fin m, Units Γ(Z, U i ⊓ U j))
    (hdiag : ∀ i, (g i i).val = 1)
    (hcoc : ∀ (i j l : Fin m) (O : Z.Opens)
      (hij : O ≤ U i ⊓ U j) (hjl : O ≤ U j ⊓ U l) (hil : O ≤ U i ⊓ U l),
      Z.presheaf.map (homOfLE hij).op (g i j).val *
        Z.presheaf.map (homOfLE hjl).op (g j l).val =
        Z.presheaf.map (homOfLE hil).op (g i l).val)
    (i₀ : Fin m) (W : Z.Opens) (hW : W ≤ U i₀) :
    ModuleCat.of (Z.ringCatSheaf.obj.obj (op W)) (Z.ringCatSheaf.obj.obj (op W)) ≅
      (gluedLineBundle U g).val.obj (op W) where
  hom := by
    dsimp only [gluedLineBundle, PresheafOfModules.ofPresheaf, gluedAbPresheaf]
    exact ModuleCat.ofHom (gluedTriv U g hdiag hcoc i₀ W hW).toLinearMap
  inv := by
    dsimp only [gluedLineBundle, PresheafOfModules.ofPresheaf, gluedAbPresheaf]
    exact ModuleCat.ofHom (gluedTriv U g hdiag hcoc i₀ W hW).symm.toLinearMap
  hom_inv_id := by
    dsimp only [gluedLineBundle, PresheafOfModules.ofPresheaf, gluedAbPresheaf]
    exact ModuleCat.hom_ext (LinearMap.ext (gluedTriv U g hdiag hcoc i₀ W hW).left_inv)
  inv_hom_id := by
    dsimp only [gluedLineBundle, PresheafOfModules.ofPresheaf, gluedAbPresheaf]
    exact ModuleCat.hom_ext (LinearMap.ext (gluedTriv U g hdiag hcoc i₀ W hW).right_inv)

noncomputable def gluedTrivSec (U : Fin m → Z.Opens) (g : ∀ i j : Fin m, Units Γ(Z, U i ⊓ U j))
    (hdiag : ∀ i, (g i i).val = 1)
    (hcoc : ∀ (i j l : Fin m) (O : Z.Opens)
      (hij : O ≤ U i ⊓ U j) (hjl : O ≤ U j ⊓ U l) (hil : O ≤ U i ⊓ U l),
      Z.presheaf.map (homOfLE hij).op (g i j).val *
        Z.presheaf.map (homOfLE hjl).op (g j l).val =
        Z.presheaf.map (homOfLE hil).op (g i l).val)
    (i₀ : Fin m) (W : Z.Opens) (hW : W ≤ U i₀) :
    Γ(Z, W) ≃+ Γ(gluedLineBundle U g, W) where
  toFun r := (gluedTrivIso U g hdiag hcoc i₀ W hW).hom r
  invFun s := (gluedTrivIso U g hdiag hcoc i₀ W hW).inv s
  left_inv r := congr_arg (fun φ => φ r) (gluedTrivIso U g hdiag hcoc i₀ W hW).hom_inv_id
  right_inv s := congr_arg (fun φ => φ s) (gluedTrivIso U g hdiag hcoc i₀ W hW).inv_hom_id
  map_add' r s := map_add (gluedTrivIso U g hdiag hcoc i₀ W hW).hom.hom r s

lemma gluedTrivSec_smul (U : Fin m → Z.Opens) (g : ∀ i j : Fin m, Units Γ(Z, U i ⊓ U j))
    (hdiag : ∀ i, (g i i).val = 1)
    (hcoc : ∀ (i j l : Fin m) (O : Z.Opens)
      (hij : O ≤ U i ⊓ U j) (hjl : O ≤ U j ⊓ U l) (hil : O ≤ U i ⊓ U l),
      Z.presheaf.map (homOfLE hij).op (g i j).val *
        Z.presheaf.map (homOfLE hjl).op (g j l).val =
        Z.presheaf.map (homOfLE hil).op (g i l).val)
    (i₀ : Fin m) (W : Z.Opens) (hW : W ≤ U i₀) (r s : Γ(Z, W)) :
    gluedTrivSec U g hdiag hcoc i₀ W hW (r * s) =
      r • gluedTrivSec U g hdiag hcoc i₀ W hW s :=
  (gluedTrivIso U g hdiag hcoc i₀ W hW).hom.hom.map_smul r s

lemma gluedTrivSec_nat (U : Fin m → Z.Opens) (g : ∀ i j : Fin m, Units Γ(Z, U i ⊓ U j))
    (hdiag : ∀ i, (g i i).val = 1)
    (hcoc : ∀ (i j l : Fin m) (O : Z.Opens)
      (hij : O ≤ U i ⊓ U j) (hjl : O ≤ U j ⊓ U l) (hil : O ≤ U i ⊓ U l),
      Z.presheaf.map (homOfLE hij).op (g i j).val *
        Z.presheaf.map (homOfLE hjl).op (g j l).val =
        Z.presheaf.map (homOfLE hil).op (g i l).val)
    (i₀ : Fin m) {W₁ W₂ : Z.Opens} (h₁₂ : W₁ ≤ W₂) (h₂ : W₂ ≤ U i₀) (r : Γ(Z, W₂)) :
    (gluedLineBundle U g).presheaf.map (homOfLE h₁₂).op
        (gluedTrivSec U g hdiag hcoc i₀ W₂ h₂ r) =
      gluedTrivSec U g hdiag hcoc i₀ W₁ (h₁₂.trans h₂) (Z.presheaf.map (homOfLE h₁₂).op r) := by
  dsimp only [gluedTrivSec, gluedTrivIso, gluedLineBundle, Scheme.Modules.presheaf,
    PresheafOfModules.presheaf, PresheafOfModules.ofPresheaf, gluedAbPresheaf]
  exact gluedTriv_nat U g hdiag hcoc i₀ h₁₂ h₂ r

lemma gluedTrivSec_change (U : Fin m → Z.Opens) (g : ∀ i j : Fin m, Units Γ(Z, U i ⊓ U j))
    (hdiag : ∀ i, (g i i).val = 1)
    (hcoc : ∀ (i j l : Fin m) (O : Z.Opens)
      (hij : O ≤ U i ⊓ U j) (hjl : O ≤ U j ⊓ U l) (hil : O ≤ U i ⊓ U l),
      Z.presheaf.map (homOfLE hij).op (g i j).val *
        Z.presheaf.map (homOfLE hjl).op (g j l).val =
        Z.presheaf.map (homOfLE hil).op (g i l).val)
    (i₁ i₂ : Fin m) {W : Z.Opens} (h₁ : W ≤ U i₁) (h₂ : W ≤ U i₂)
    (s : Γ(gluedLineBundle U g, W)) :
    (gluedTrivSec U g hdiag hcoc i₁ W h₁).symm s =
      Z.presheaf.map (homOfLE (le_inf h₁ h₂)).op (g i₁ i₂).val *
        (gluedTrivSec U g hdiag hcoc i₂ W h₂).symm s := by
  set r₂ : Γ(Z, W) := (gluedTrivSec U g hdiag hcoc i₂ W h₂).symm s
  have hs : s = gluedTrivSec U g hdiag hcoc i₂ W h₂ r₂ :=
    ((gluedTrivSec U g hdiag hcoc i₂ W h₂).apply_symm_apply s).symm
  apply (gluedTrivSec U g hdiag hcoc i₁ W h₁).injective
  rw [(gluedTrivSec U g hdiag hcoc i₁ W h₁).apply_symm_apply, hs]
  have hmain : gluedTriv U g hdiag hcoc i₂ W h₂ r₂ =
      gluedTriv U g hdiag hcoc i₁ W h₁
        (Z.presheaf.map (homOfLE (le_inf h₁ h₂)).op (g i₁ i₂).val * r₂) :=
    Subtype.ext (funext fun l => by
      change Z.presheaf.map _ (g l i₂).val * Z.presheaf.map _ r₂ =
        Z.presheaf.map _ (g l i₁).val *
          Z.presheaf.map _ (Z.presheaf.map (homOfLE (le_inf h₁ h₂)).op (g i₁ i₂).val * r₂)
      rw [map_mul, ← mul_assoc, rmap_comp,
        hcoc l i₁ i₂ (W ⊓ U l) (le_inf inf_le_right (inf_le_left.trans h₁))
          (le_inf (inf_le_left.trans h₁) (inf_le_left.trans h₂))
          (le_inf inf_le_right (inf_le_left.trans h₂))])
  dsimp only [gluedTrivSec, gluedTrivIso, gluedLineBundle, Scheme.Modules.presheaf,
    PresheafOfModules.presheaf, PresheafOfModules.ofPresheaf, gluedAbPresheaf]
  exact hmain

noncomputable def gluedOverTrivIso {Z : Scheme.{u}} {m : ℕ} (U : Fin m → Z.Opens)
    (g : ∀ i j : Fin m, (Γ(Z, U i ⊓ U j))ˣ)
    (hdiag : ∀ i, (g i i).val = 1)
    (hcoc : ∀ (i j l : Fin m) (O : Z.Opens)
      (hij : O ≤ U i ⊓ U j) (hjl : O ≤ U j ⊓ U l) (hil : O ≤ U i ⊓ U l),
      Z.presheaf.map (homOfLE hij).op (g i j).val *
        Z.presheaf.map (homOfLE hjl).op (g j l).val =
      Z.presheaf.map (homOfLE hil).op (g i l).val)
    (i₀ : Fin m) :
    SheafOfModules.unit (Z.ringCatSheaf.over (U i₀)) ≅
      (gluedLineBundle U g).over (U i₀) :=
  let M : Z.Modules := gluedLineBundle U g
  { hom := ⟨{ app := fun V : (Over (U i₀))ᵒᵖ =>
                letI : Module ((Z.ringCatSheaf.over (U i₀)).obj.obj V)
                    (M.val.obj (op V.unop.left)) :=
                  inferInstanceAs (Module (Z.ringCatSheaf.obj.obj (op V.unop.left))
                    (M.val.obj (op V.unop.left)))
                ModuleCat.ofHom
                  (X := (Z.ringCatSheaf.over (U i₀)).obj.obj V)
                  (Y := M.val.obj (op V.unop.left))
                  (gluedTrivIso U g hdiag hcoc i₀ V.unop.left (leOfHom V.unop.hom)).hom.hom
              naturality := fun {V₂ V₁} f => ModuleCat.hom_ext (LinearMap.ext fun r => by
                have h1 := gluedTrivSec_nat U g hdiag hcoc i₀ (leOfHom f.unop.left)
                  (leOfHom V₂.unop.hom) r
                have hmor : (f.unop.left : V₁.unop.left ⟶ V₂.unop.left) =
                    homOfLE (leOfHom f.unop.left) := Subsingleton.elim _ _
                change (gluedTrivSec U g hdiag hcoc i₀ V₁.unop.left (leOfHom V₁.unop.hom))
                    (Z.presheaf.map f.unop.left.op r) =
                  M.presheaf.map f.unop.left.op
                    (gluedTrivSec U g hdiag hcoc i₀ V₂.unop.left (leOfHom V₂.unop.hom) r)
                rw [hmor]; exact h1.symm) }⟩
    inv := ⟨{ app := fun V : (Over (U i₀))ᵒᵖ =>
                letI : Module ((Z.ringCatSheaf.over (U i₀)).obj.obj V)
                    (M.val.obj (op V.unop.left)) :=
                  inferInstanceAs (Module (Z.ringCatSheaf.obj.obj (op V.unop.left))
                    (M.val.obj (op V.unop.left)))
                ModuleCat.ofHom
                  (X := M.val.obj (op V.unop.left))
                  (Y := (Z.ringCatSheaf.over (U i₀)).obj.obj V)
                  (gluedTrivIso U g hdiag hcoc i₀ V.unop.left (leOfHom V.unop.hom)).inv.hom
              naturality := fun {V₂ V₁} f => ModuleCat.hom_ext (LinearMap.ext fun σ => by
                let e₁ := gluedTrivSec U g hdiag hcoc i₀ V₁.unop.left (leOfHom V₁.unop.hom)
                let e₂ := gluedTrivSec U g hdiag hcoc i₀ V₂.unop.left (leOfHom V₂.unop.hom)
                have hmor : (f.unop.left : V₁.unop.left ⟶ V₂.unop.left) =
                    homOfLE (leOfHom f.unop.left) := Subsingleton.elim _ _
                have hL : e₁ (Z.presheaf.map f.unop.left.op (e₂.symm σ)) =
                    M.presheaf.map f.unop.left.op σ := by
                  rw [hmor, ← gluedTrivSec_nat U g hdiag hcoc i₀
                    (leOfHom f.unop.left) (leOfHom V₂.unop.hom) (e₂.symm σ)]
                  exact congr_arg (M.presheaf.map (homOfLE (leOfHom f.unop.left)).op)
                    (e₂.apply_symm_apply σ)
                exact (e₁.injective (hL.trans (e₁.apply_symm_apply _).symm)).symm) }⟩
    hom_inv_id := by
      apply SheafOfModules.hom_ext; ext V : 2
      refine LinearMap.ext fun r => ?_
      exact (gluedTrivSec U g hdiag hcoc i₀ V.unop.left (leOfHom V.unop.hom)).left_inv r
    inv_hom_id := by
      apply SheafOfModules.hom_ext; ext V : 2
      refine LinearMap.ext fun σ => ?_
      exact (gluedTrivSec U g hdiag hcoc i₀ V.unop.left (leOfHom V.unop.hom)).right_inv σ }

lemma isLineBundle_glued (U : Fin m → Z.Opens) (hcov : ⨆ i : Fin m, U i = ⊤)
    (g : ∀ i j : Fin m, Units Γ(Z, U i ⊓ U j))
    (hdiag : ∀ i, (g i i).val = 1)
    (hcoc : ∀ (i j l : Fin m) (O : Z.Opens)
      (hij : O ≤ U i ⊓ U j) (hjl : O ≤ U j ⊓ U l) (hil : O ≤ U i ⊓ U l),
      Z.presheaf.map (homOfLE hij).op (g i j).val *
        Z.presheaf.map (homOfLE hjl).op (g j l).val =
        Z.presheaf.map (homOfLE hil).op (g i l).val) :
    IsLineBundle (gluedLineBundle U g) := by
  let M : Z.Modules := gluedLineBundle U g
  let mkIso := gluedOverTrivIso U g hdiag hcoc
  have hpiIso : ∀ i₀ : Fin m,
      IsIso ((M.over (U i₀)).freeHomEquiv.symm
        (fun _ : PUnit.{u + 1} => (M.over (U i₀)).unitHomEquiv (mkIso i₀).hom)) := by
    intro i₀
    let π := (M.over (U i₀)).freeHomEquiv.symm
      (fun _ : PUnit.{u + 1} => (M.over (U i₀)).unitHomEquiv (mkIso i₀).hom)
    let πinv : M.over (U i₀) ⟶ SheafOfModules.free PUnit.{u + 1} :=
      (mkIso i₀).inv ≫ SheafOfModules.ιFree PUnit.unit
    have hιπ : SheafOfModules.ιFree PUnit.unit ≫ π = (mkIso i₀).hom :=
      (M.over (U i₀)).unitHomEquiv.injective
        (congr_fun ((M.over (U i₀)).freeHomEquiv.apply_symm_apply _) PUnit.unit)
    refine ⟨πinv, ?_, ?_⟩
    · apply (SheafOfModules.free (R := Z.ringCatSheaf.over (U i₀))
        PUnit.{u + 1}).freeHomEquiv.injective
      funext ⟨⟩
      change (SheafOfModules.free PUnit.{u + 1}).unitHomEquiv
          (SheafOfModules.ιFree PUnit.unit ≫ π ≫ πinv) =
        (SheafOfModules.free PUnit.{u + 1}).unitHomEquiv
          (SheafOfModules.ιFree PUnit.unit ≫ 𝟙 _)
      dsimp [πinv]
      rw [← Category.assoc, ← Category.assoc, hιπ, Iso.hom_inv_id, Category.id_comp,
        Category.comp_id]
    · dsimp [πinv]; rw [Category.assoc, hιπ, Iso.inv_hom_id]
  let locGen : M.LocalGeneratorsData :=
    { I := ULift.{u} (Fin m)
      X := fun i => U i.down
      coversTop := fun T x hxT => by
        obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp (show x ∈ ⨆ i, U i by rw [hcov]; trivial)
        exact ⟨T ⊓ U i, homOfLE inf_le_left,
          ⟨ULift.up i, ⟨homOfLE inf_le_right⟩⟩,
          ⟨hxT, hxi⟩⟩
      generators := fun i =>
        { I := PUnit.{u + 1}
          s := fun _ => (M.over (U i.down)).unitHomEquiv (mkIso i.down).hom
          epi := by have := hpiIso i.down; infer_instance } }
  exact ⟨locGen, { isIso := fun i => hpiIso i.down }, fun _ => ⟨inferInstance⟩⟩

end GluedLineBundle

def frameExp : Fin 4 → (Fin 3 → ℤ)
  | 0 => ![-2, 0, 0]
  | 1 => ![0, -2, 0]
  | 2 => ![0, 0, -2]
  | 3 => ![0, 0, -1]

noncomputable def rawTrans (k : Type u) [Field k] (i j : Fin 4) :
    HomogeneousLocalization.Away (𝒜 k) (sGen k i * sGen k j) :=
  have hij : sGen k i * sGen k j ∈ 𝒜 k 2 :=
    SetLike.mul_mem_graded (sGen_mem_𝒜 k i) (sGen_mem_𝒜 k j)
  match i, j with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 => 1
  | 0, 1 => HomogeneousLocalization.Away.mk (𝒜 k) hij 2
      (mkS k 4 0 0 4 (by omega) (by omega)) (mkS_mem_𝒜 k 4 0 0 4 _ _)
  | 1, 0 => HomogeneousLocalization.Away.mk (𝒜 k) hij 2
      (mkS k 0 4 0 4 (by omega) (by omega)) (mkS_mem_𝒜 k 0 4 0 4 _ _)
  | 0, 2 => HomogeneousLocalization.Away.mk (𝒜 k) hij 2
      (mkS k 4 0 0 4 (by omega) (by omega)) (mkS_mem_𝒜 k 4 0 0 4 _ _)
  | 2, 0 => HomogeneousLocalization.Away.mk (𝒜 k) hij 2
      (mkS k 0 0 4 4 (by omega) (by omega)) (mkS_mem_𝒜 k 0 0 4 4 _ _)
  | 1, 2 => HomogeneousLocalization.Away.mk (𝒜 k) hij 2
      (mkS k 0 4 0 4 (by omega) (by omega)) (mkS_mem_𝒜 k 0 4 0 4 _ _)
  | 2, 1 => HomogeneousLocalization.Away.mk (𝒜 k) hij 2
      (mkS k 0 0 4 4 (by omega) (by omega)) (mkS_mem_𝒜 k 0 0 4 4 _ _)
  | 0, 3 => HomogeneousLocalization.Away.mk (𝒜 k) hij 1
      (mkS k 3 0 1 2 (by omega) (by omega)) (mkS_mem_𝒜 k 3 0 1 2 _ _)
  | 3, 0 => HomogeneousLocalization.Away.mk (𝒜 k) hij 2
      (mkS k 0 0 5 4 (by omega) (by omega)) (mkS_mem_𝒜 k 0 0 5 4 _ _)
  | 1, 3 => HomogeneousLocalization.Away.mk (𝒜 k) hij 1
      (mkS k 0 3 1 2 (by omega) (by omega)) (mkS_mem_𝒜 k 0 3 1 2 _ _)
  | 3, 1 => HomogeneousLocalization.Away.mk (𝒜 k) hij 2
      (mkS k 0 0 5 4 (by omega) (by omega)) (mkS_mem_𝒜 k 0 0 5 4 _ _)
  | 2, 3 => HomogeneousLocalization.Away.mk (𝒜 k) hij 1
      (mkS k 0 0 4 2 (by omega) (by omega)) (mkS_mem_𝒜 k 0 0 4 2 _ _)
  | 3, 2 => HomogeneousLocalization.Away.mk (𝒜 k) hij 1
      (mkS k 0 0 2 2 (by omega) (by omega)) (mkS_mem_𝒜 k 0 0 2 2 _ _)

lemma awayToFrac_rawTrans (k : Type u) [Field k] (i j : Fin 4) :
    awayToFrac (mul_ne_zero (sGen_ne_zero k i) (sGen_ne_zero k j)) (rawTrans k i j) =
      vecToFrac k (Multiplicative.ofAdd (frameExp j - frameExp i)) := by
  have hmk : ∀ (a b c d n h₀ h₁ h₂ : ℕ) (h1 : c ≤ 2 * d) (h2 : d ≤ a + b + c)
      (g1 : h₂ ≤ 2 * 2) (g2 : 2 ≤ h₀ + h₁ + h₂) (hd : d = n * 2) (v : Fin 3 → ℤ)
      (hv0 : (a : ℤ) - n * h₀ = v 0) (hv1 : (b : ℤ) - n * h₁ = v 1) (hv2 : (c : ℤ) - n * h₂ = v 2),
      p4ToFrac k (mkS k a b c d h1 h2).1 * (p4ToFrac k (mkS k h₀ h₁ h₂ 2 g1 g2).1)⁻¹ ^ n =
        vecToFrac k (Multiplicative.ofAdd v) := by
    intro a b c d n h₀ h₁ h₂ h1 h2 g1 g2 hd v hv0 hv1 hv2
    dsimp [mkS]
    rw [p4_monomial_div_eq_vec (by rw [(mkExp_apply a b c d).2.2.2]; exact hd),
      laurentToFrac_single, map_one, map_one, one_mul]
    obtain ⟨e0, e1, e2, _⟩ := mkExp_apply a b c d
    congr 2; funext l; fin_cases l
    · change ((mkExp a b c d 0 : ℤ) - n * h₀) = v 0; rw [e0]; exact hv0
    · change ((mkExp a b c d 1 : ℤ) - n * h₁) = v 1; rw [e1]; exact hv1
    · change ((mkExp a b c d 2 : ℤ) - n * h₂) = v 2; rw [e2]; exact hv2
  have hs : ∀ (i j : Fin 4) (h₀ h₁ h₂ : ℕ) (g1 : h₂ ≤ 2 * 2) (g2 : 2 ≤ h₀ + h₁ + h₂),
      sGen k i * sGen k j = mkS k h₀ h₁ h₂ 2 g1 g2 →
      ∀ (a b c d n : ℕ) (h1 : c ≤ 2 * d) (h2 : d ≤ a + b + c) (hd : d = n * 2),
      (a : ℤ) - n * h₀ = (frameExp j - frameExp i) 0 →
      (b : ℤ) - n * h₁ = (frameExp j - frameExp i) 1 →
      (c : ℤ) - n * h₂ = (frameExp j - frameExp i) 2 →
      p4ToFrac k (mkS k a b c d h1 h2).1 * (p4ToFrac k (sGen k i * sGen k j).1)⁻¹ ^ n =
        vecToFrac k (Multiplicative.ofAdd (frameExp j - frameExp i)) := by
    intro i j h₀ h₁ h₂ g1 g2 heq a b c d n h1 h2 hd v0 v1 v2
    rw [congr_arg Subtype.val heq]; exact hmk a b c d n h₀ h₁ h₂ h1 h2 g1 g2 hd _ v0 v1 v2
  have hdiag0 : ∀ i : Fin 4,
      awayToFrac (mul_ne_zero (sGen_ne_zero k i) (sGen_ne_zero k i)) 1 =
        vecToFrac k (Multiplicative.ofAdd (frameExp i - frameExp i)) := fun i => by
    rw [map_one, sub_self]; exact (vecToFrac_one k).symm
  let sA : Fin 4 → ℕ := fun | 0 => 1 | 1 => 0 | 2 => 0 | 3 => 0
  let sB : Fin 4 → ℕ := fun | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 0
  let sC : Fin 4 → ℕ := fun | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2
  have sX : ∀ j : Fin 4, sGen k j = mkS k (sA j) (sB j) (sC j) 1
      (by fin_cases j <;> (dsimp [sA, sB, sC]; omega))
      (by fin_cases j <;> (dsimp [sA, sB, sC]; omega)) := fun j => by fin_cases j <;> rfl
  have sM : ∀ i j : Fin 4, sGen k i * sGen k j =
      mkS k (sA i + sA j) (sB i + sB j) (sC i + sC j) 2
        (by fin_cases i <;> fin_cases j <;> (dsimp [sA, sB, sC]; omega))
        (by fin_cases i <;> fin_cases j <;> (dsimp [sA, sB, sC]; omega)) := fun i j => by
    rw [sX i, sX j, mkS_mul]
  have hs' : ∀ (i j : Fin 4) {a b c d n : ℕ} {h1 : c ≤ 2 * d} {h2 : d ≤ a + b + c}
      {hdeg : mkS k a b c d h1 h2 ∈ 𝒜 k (n • 2)},
      d = n * 2 ∧
      (a : ℤ) - n * (sA i + sA j) = frameExp j 0 - frameExp i 0 ∧
      (b : ℤ) - n * (sB i + sB j) = frameExp j 1 - frameExp i 1 ∧
      (c : ℤ) - n * (sC i + sC j) = frameExp j 2 - frameExp i 2 →
      awayToFrac (mul_ne_zero (sGen_ne_zero k i) (sGen_ne_zero k j))
        (HomogeneousLocalization.Away.mk (𝒜 k)
          (SetLike.mul_mem_graded (sGen_mem_𝒜 k i) (sGen_mem_𝒜 k j)) n
          (mkS k a b c d h1 h2) hdeg) =
        vecToFrac k (Multiplicative.ofAdd (frameExp j - frameExp i)) := by
    rintro i j a b c d n h1 h2 hdeg ⟨hd, v0, v1, v2⟩
    rw [awayToFrac_mk]; exact hs i j _ _ _ _ _ (sM i j) a b c d n h1 h2 hd v0 v1 v2
  match i, j with
  | 0, 0 => exact hdiag0 0
  | 1, 1 => exact hdiag0 1
  | 2, 2 => exact hdiag0 2
  | 3, 3 => exact hdiag0 3
  | 0, 1 => exact hs' 0 1 (by dsimp [sA, sB, sC, frameExp]; omega)
  | 0, 2 => exact hs' 0 2 (by dsimp [sA, sB, sC, frameExp]; omega)
  | 0, 3 => exact hs' 0 3 (by dsimp [sA, sB, sC, frameExp]; omega)
  | 1, 0 => exact hs' 1 0 (by dsimp [sA, sB, sC, frameExp]; omega)
  | 1, 2 => exact hs' 1 2 (by dsimp [sA, sB, sC, frameExp]; omega)
  | 1, 3 => exact hs' 1 3 (by dsimp [sA, sB, sC, frameExp]; omega)
  | 2, 0 => exact hs' 2 0 (by dsimp [sA, sB, sC, frameExp]; omega)
  | 2, 1 => exact hs' 2 1 (by dsimp [sA, sB, sC, frameExp]; omega)
  | 2, 3 => exact hs' 2 3 (by dsimp [sA, sB, sC, frameExp]; omega)
  | 3, 0 => exact hs' 3 0 (by dsimp [sA, sB, sC, frameExp]; omega)
  | 3, 1 => exact hs' 3 1 (by dsimp [sA, sB, sC, frameExp]; omega)
  | 3, 2 => exact hs' 3 2 (by dsimp [sA, sB, sC, frameExp]; omega)

noncomputable def chartToAway {k : Type u} [Field k] {d : ℕ} (f : SRing k)
    (hf : f ∈ 𝒜 k d) (hd : 0 < d) {W : (XSch k).Opens} (hW : W = Proj.basicOpen (𝒜 k) f) :
    Γ(XSch k, W) ≃+* HomogeneousLocalization.Away (𝒜 k) f :=
  ((XSch k).presheaf.mapIso (eqToIso hW.symm).op ≪≫
    (Proj.basicOpenIsoAway (𝒜 k) f hf hd).symm).commRingCatIsoToRingEquiv

lemma awayToFrac_chartToAway_res {k : Type u} [Field k] {d₁ d₂ d' : ℕ}
    {f₁ f₂ g : SRing k} (hf₁0 : f₁ ≠ 0) (hf₂0 : f₂ ≠ 0)
    (hf₁ : f₁ ∈ 𝒜 k d₁) (hd₁ : 0 < d₁) (hf₂ : f₂ ∈ 𝒜 k d₂) (hd₂ : 0 < d₂)
    (hg : g ∈ 𝒜 k d') (hfg : f₁ = f₂ * g)
    {W₁ W₂ : (XSch k).Opens} (hW₁ : W₁ = Proj.basicOpen (𝒜 k) f₁)
    (hW₂ : W₂ = Proj.basicOpen (𝒜 k) f₂) (hle : W₁ ≤ W₂) (s : Γ(XSch k, W₂)) :
    awayToFrac hf₁0 (chartToAway f₁ hf₁ hd₁ hW₁ ((XSch k).presheaf.map (homOfLE hle).op s)) =
      awayToFrac hf₂0 (chartToAway f₂ hf₂ hd₂ hW₂ s) := by
  set u := chartToAway f₂ hf₂ hd₂ hW₂ s
  have hs : s = (chartToAway f₂ hf₂ hd₂ hW₂).symm u := (RingEquiv.symm_apply_apply _ _).symm
  suffices h : chartToAway f₁ hf₁ hd₁ hW₁
      ((XSch k).presheaf.map (homOfLE hle).op ((chartToAway f₂ hf₂ hd₂ hW₂).symm u)) =
      HomogeneousLocalization.awayMap (𝒜 k) hg hfg u by
    rw [hs, h, awayToFrac_awayMap hf₂0 hf₁0 hf₂ hg hfg]
  apply (Proj.basicOpenIsoAway (𝒜 k) f₁ hf₁ hd₁).commRingCatIsoToRingEquiv.injective
  have hcomm := congr_arg (fun φ => φ u) (Proj.awayMap_awayToSection (𝒜 k) hg hfg)
  change (Proj.basicOpenIsoAway (𝒜 k) f₁ hf₁ hd₁).hom
      (HomogeneousLocalization.awayMap (𝒜 k) hg hfg u) =
      (XSch k).presheaf.map (homOfLE _).op ((Proj.basicOpenIsoAway (𝒜 k) f₂ hf₂ hd₂).hom u) at hcomm
  symm; refine hcomm.trans ?_
  have h1 : (Proj.basicOpenIsoAway (𝒜 k) f₁ hf₁ hd₁).hom
      (chartToAway f₁ hf₁ hd₁ hW₁
        ((XSch k).presheaf.map (homOfLE hle).op ((chartToAway f₂ hf₂ hd₂ hW₂).symm u))) =
      (XSch k).presheaf.map (eqToHom hW₁.symm).op
        ((XSch k).presheaf.map (homOfLE hle).op
          ((XSch k).presheaf.map (eqToHom hW₂).op
            ((Proj.basicOpenIsoAway (𝒜 k) f₂ hf₂ hd₂).hom u))) :=
    congr_arg (fun φ => φ ((XSch k).presheaf.map (eqToHom hW₁.symm).op
      ((XSch k).presheaf.map (homOfLE hle).op ((chartToAway f₂ hf₂ hd₂ hW₂).symm u))))
      (Proj.basicOpenIsoAway (𝒜 k) f₁ hf₁ hd₁).inv_hom_id
  refine Eq.trans ?_ h1.symm
  simp only [← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp]
  exact congr_arg (fun mor : Proj.basicOpen (𝒜 k) f₁ ⟶ Proj.basicOpen (𝒜 k) f₂ =>
    (XSch k).presheaf.map mor.op ((Proj.basicOpenIsoAway (𝒜 k) f₂ hf₂ hd₂).hom u))
    (Subsingleton.elim _ _)

noncomputable def gij (k : Type u) [Field k] (i j : Fin 4) :
    Units Γ(XSch k, UChart k i ⊓ UChart k j) := by
  let e := chartToAway (sGen k i * sGen k j)
    (SetLike.mul_mem_graded (sGen_mem_𝒜 k i) (sGen_mem_𝒜 k j)) (by omega)
    (show UChart k i ⊓ UChart k j = _ from (Proj.basicOpen_mul (𝒜 k) (sGen k i) (sGen k j)).symm)
  have heji_eq : UChart k i ⊓ UChart k j = Proj.basicOpen (𝒜 k) (sGen k j * sGen k i) := by
    rw [mul_comm]; exact (Proj.basicOpen_mul (𝒜 k) (sGen k i) (sGen k j)).symm
  let eji := chartToAway (sGen k j * sGen k i)
    (SetLike.mul_mem_graded (sGen_mem_𝒜 k j) (sGen_mem_𝒜 k i)) (by omega) heji_eq
  have hmul1 : e.symm (rawTrans k i j) * eji.symm (rawTrans k j i) = 1 := by
    apply e.injective
    apply awayToFrac_injective (mul_ne_zero (sGen_ne_zero k i) (sGen_ne_zero k j))
      (SetLike.mul_mem_graded (sGen_mem_𝒜 k i) (sGen_mem_𝒜 k j))
    rw [map_mul, map_one, map_mul, map_one, e.apply_symm_apply, awayToFrac_rawTrans]
    have hinv := awayToFrac_chartToAway_res
      (mul_ne_zero (sGen_ne_zero k i) (sGen_ne_zero k j))
      (mul_ne_zero (sGen_ne_zero k j) (sGen_ne_zero k i))
      (SetLike.mul_mem_graded (sGen_mem_𝒜 k i) (sGen_mem_𝒜 k j)) (by omega)
      (SetLike.mul_mem_graded (sGen_mem_𝒜 k j) (sGen_mem_𝒜 k i)) (by omega)
      (SetLike.one_mem_graded (𝒜 k)) (by rw [mul_one, mul_comm])
      (show UChart k i ⊓ UChart k j = _ from (Proj.basicOpen_mul (𝒜 k) (sGen k i) (sGen k j)).symm)
      (show UChart k i ⊓ UChart k j = _ from by
        rw [mul_comm]; exact (Proj.basicOpen_mul (𝒜 k) (sGen k i) (sGen k j)).symm)
      (le_rfl : UChart k i ⊓ UChart k j ≤ UChart k i ⊓ UChart k j) (eji.symm (rawTrans k j i))
    have hid : (XSch k).presheaf.map (homOfLE (le_rfl : UChart k i ⊓ UChart k j ≤ _)).op
        (eji.symm (rawTrans k j i)) = eji.symm (rawTrans k j i) := by
      change (XSch k).presheaf.map (𝟙 _) _ = _; rw [(XSch k).presheaf.map_id]; rfl
    rw [hid, eji.apply_symm_apply] at hinv
    rw [hinv, awayToFrac_rawTrans, ← vecToFrac_mul, ← ofAdd_add, sub_add_sub_cancel,
      sub_self, ofAdd_zero, vecToFrac_one]
  exact ⟨e.symm (rawTrans k i j), eji.symm (rawTrans k j i), hmul1,
    (mul_comm (eji.symm (rawTrans k j i)) (e.symm (rawTrans k i j))).trans hmul1⟩

lemma awayToFrac_gij (k : Type u) [Field k] (i j : Fin 4) :
    awayToFrac (mul_ne_zero (sGen_ne_zero k i) (sGen_ne_zero k j))
      (chartToAway (sGen k i * sGen k j)
        (SetLike.mul_mem_graded (sGen_mem_𝒜 k i) (sGen_mem_𝒜 k j)) (by omega)
        (show UChart k i ⊓ UChart k j = _ from (Proj.basicOpen_mul (𝒜 k) (sGen k i) (sGen k j)).symm)
        (gij k i j).val) =
      vecToFrac k (Multiplicative.ofAdd (frameExp j - frameExp i)) := by
  dsimp [gij]; rw [RingEquiv.apply_symm_apply, awayToFrac_rawTrans]; rfl

lemma gij_diag (k : Type u) [Field k] (i : Fin 4) : (gij k i i).val = 1 := by
  have hraw : rawTrans k i i = 1 := by fin_cases i <;> rfl
  change (chartToAway (sGen k i * sGen k i)
    (SetLike.mul_mem_graded (sGen_mem_𝒜 k i) (sGen_mem_𝒜 k i)) (by omega)
    (show UChart k i ⊓ UChart k i = _ from
      (Proj.basicOpen_mul (𝒜 k) (sGen k i) (sGen k i)).symm)).symm (rawTrans k i i) = 1
  rw [hraw, map_one]

lemma gij_cocycle (k : Type u) [Field k] (i j l : Fin 4) (O : (XSch k).Opens)
    (hij : O ≤ UChart k i ⊓ UChart k j) (hjl : O ≤ UChart k j ⊓ UChart k l)
    (hil : O ≤ UChart k i ⊓ UChart k l) :
    (XSch k).presheaf.map (homOfLE hij).op (gij k i j).val *
      (XSch k).presheaf.map (homOfLE hjl).op (gij k j l).val =
      (XSch k).presheaf.map (homOfLE hil).op (gij k i l).val := by
  let W3 : (XSch k).Opens := UChart k i ⊓ UChart k j ⊓ UChart k l
  have hOW : O ≤ W3 := le_inf hij (hjl.trans inf_le_right)
  have h3 : (XSch k).presheaf.map (homOfLE (inf_le_left : W3 ≤ _)).op (gij k i j).val *
      (XSch k).presheaf.map (homOfLE (le_inf (inf_le_left.trans inf_le_right) inf_le_right)).op
        (gij k j l).val =
      (XSch k).presheaf.map (homOfLE (le_inf (inf_le_left.trans inf_le_left) inf_le_right)).op
        (gij k i l).val := by
    let f3 := sGen k i * sGen k j * sGen k l
    have hf30 : f3 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (sGen_ne_zero k i) (sGen_ne_zero k j)) (sGen_ne_zero k l)
    have hf3 : f3 ∈ 𝒜 k 3 := SetLike.mul_mem_graded
      (SetLike.mul_mem_graded (sGen_mem_𝒜 k i) (sGen_mem_𝒜 k j)) (sGen_mem_𝒜 k l)
    have hW3 : W3 = Proj.basicOpen (𝒜 k) f3 := by
      dsimp [W3, f3, UChart]; rw [Proj.basicOpen_mul, Proj.basicOpen_mul]
    let e3 := chartToAway f3 hf3 (by omega) hW3
    apply e3.injective; apply awayToFrac_injective hf30 hf3
    dsimp only [e3]
    have r1 := awayToFrac_chartToAway_res hf30
      (mul_ne_zero (sGen_ne_zero k i) (sGen_ne_zero k j)) hf3 (by omega)
      (SetLike.mul_mem_graded (sGen_mem_𝒜 k i) (sGen_mem_𝒜 k j)) (by omega)
      (sGen_mem_𝒜 k l) rfl hW3 (show UChart k i ⊓ UChart k j = _ from (Proj.basicOpen_mul _ _ _).symm)
      (inf_le_left : W3 ≤ UChart k i ⊓ UChart k j) (gij k i j).val
    have r2 := awayToFrac_chartToAway_res hf30
      (mul_ne_zero (sGen_ne_zero k j) (sGen_ne_zero k l)) hf3 (by omega)
      (SetLike.mul_mem_graded (sGen_mem_𝒜 k j) (sGen_mem_𝒜 k l)) (by omega)
      (sGen_mem_𝒜 k i) (by dsimp [f3]; ring) hW3 (show UChart k j ⊓ UChart k l = _ from (Proj.basicOpen_mul _ _ _).symm)
      (le_inf (inf_le_left.trans inf_le_right) inf_le_right : W3 ≤ UChart k j ⊓ UChart k l)
      (gij k j l).val
    have r3 := awayToFrac_chartToAway_res hf30
      (mul_ne_zero (sGen_ne_zero k i) (sGen_ne_zero k l)) hf3 (by omega)
      (SetLike.mul_mem_graded (sGen_mem_𝒜 k i) (sGen_mem_𝒜 k l)) (by omega)
      (sGen_mem_𝒜 k j) (by dsimp [f3]; ring) hW3 (show UChart k i ⊓ UChart k l = _ from (Proj.basicOpen_mul _ _ _).symm)
      (le_inf (inf_le_left.trans inf_le_left) inf_le_right : W3 ≤ UChart k i ⊓ UChart k l)
      (gij k i l).val
    rw [map_mul, map_mul, r1, r2, r3,
      awayToFrac_gij, awayToFrac_gij, awayToFrac_gij, ← vecToFrac_mul, ← ofAdd_add]
    congr 2; abel
  have hres := congr_arg ((XSch k).presheaf.map (homOfLE hOW).op) h3
  rwa [map_mul, rmap_comp, rmap_comp, rmap_comp] at hres

noncomputable abbrev LBun (k : Type u) [Field k] : (XSch k).Modules :=
  gluedLineBundle (UChart k) (gij k)

lemma isLineBundle_LBun (k : Type u) [Field k] : IsLineBundle (LBun k) :=
  isLineBundle_glued (UChart k) (iSup_UChart k) (gij k) (gij_diag k) (gij_cocycle k)

/-! ### Part D: Nonvanishing origin fiber cohomology `H^0(f⁻¹(s₀), L|_{f⁻¹(s₀)}) ≠ 0` -/

noncomputable def evalOrigin (k : Type u) [Field k] : 𝒜 k 0 →+* k where
  toFun r := MvPolynomial.coeff 0 r.1.1
  map_zero' := MvPolynomial.coeff_zero 0
  map_one' := MvPolynomial.coeff_zero_one
  map_add' r s := MvPolynomial.coeff_add 0 r.1.1 s.1.1
  map_mul' r s := by
    change MvPolynomial.coeff 0 (r.1.1 * s.1.1) = MvPolynomial.coeff 0 r.1.1 * MvPolynomial.coeff 0 s.1.1
    simp only [← MvPolynomial.constantCoeff_eq, map_mul]

noncomputable def originPt (k : Type u) [Field k] : YSch k :=
  ⟨RingHom.ker (evalOrigin k), RingHom.ker_isPrime (evalOrigin k)⟩

lemma xZero_mem_origin (k : Type u) [Field k] : xZero k ∈ (originPt k).asIdeal := by
  change MvPolynomial.coeff 0 (MvPolynomial.monomial (mkExp 1 0 0 0) (1 : k)) = 0
  rw [MvPolynomial.coeff_monomial, if_neg (fun h => by
    have := congr_arg (fun f : Fin 4 →₀ ℕ => f 0) h
    simp [(mkExp_apply 1 0 0 0).1] at this)]

lemma yZero_mem_origin (k : Type u) [Field k] : yZero k ∈ (originPt k).asIdeal := by
  change MvPolynomial.coeff 0 (MvPolynomial.monomial (mkExp 0 1 0 0) (1 : k)) = 0
  rw [MvPolynomial.coeff_monomial, if_neg (fun h => by
    have := congr_arg (fun f : Fin 4 →₀ ℕ => f 1) h
    simp [(mkExp_apply 0 1 0 0).2.1] at this)]

lemma fiber_kill_origin_ideal (k : Type u) [Field k] {r : 𝒜 k 0}
    (hr : r ∈ (originPt k).asIdeal) (j : Fin 4) :
    ((fMor k).fiberι (originPt k)).app (UChart k j)
      ((chartToAway (sGen k j) (sGen_mem_𝒜 k j) zero_lt_one rfl).symm
        (HomogeneousLocalization.fromZeroRingHom (𝒜 k) (Submonoid.powers (sGen k j)) r)) = 0 := by
  let s₀ := originPt k
  let ι := (fMor k).fiberι s₀
  let rU : Γ(XSch k, UChart k j) :=
    (chartToAway (sGen k j) (sGen_mem_𝒜 k j) zero_lt_one rfl).symm
      (HomogeneousLocalization.fromZeroRingHom (𝒜 k) (Submonoid.powers (sGen k j)) r)
  let rY : Γ(YSch k, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of (𝒜 k 0))).inv r
  have hres0 : ((YSch k).fromSpecResidueField s₀).appTop rY = 0 := by
    let κ := (YSch k).residueField s₀
    let eκ := Scheme.ΓSpecIso κ
    suffices h : eκ.hom (((YSch k).fromSpecResidueField s₀).appTop rY) = 0 by
      simpa using congr_arg eκ.inv h
    by_contra hne
    have hunit : IsUnit (((YSch k).fromSpecResidueField s₀).appTop rY) := by
      simpa using (Ne.isUnit hne).map eκ.inv.hom
    let pt : Spec κ := IsLocalRing.closedPoint κ
    have hpt : pt ∈ (Spec κ).basicOpen (((YSch k).fromSpecResidueField s₀).appTop rY) := by
      rw [(Spec κ).basicOpen_of_isUnit hunit]; trivial
    change pt ∈ (Spec κ).basicOpen (((YSch k).fromSpecResidueField s₀).app ⊤ rY) at hpt
    rw [← Scheme.preimage_basicOpen] at hpt
    have hsp : ((YSch k).fromSpecResidueField s₀).base pt = s₀ :=
      Scheme.fromSpecResidueField_apply s₀ pt
    change ((YSch k).fromSpecResidueField s₀).base pt ∈ (YSch k).basicOpen rY at hpt
    rw [hsp, basicOpen_eq_of_affine] at hpt
    exact hpt hr
  have hf_rY : (XSch k).presheaf.map (homOfLE (le_top : UChart k j ≤ ⊤)).op
      ((fMor k).appTop rY) = rU := by
    let ιj := Proj.awayι (𝒜 k) (sGen k j) (sGen_mem_𝒜 k j) zero_lt_one
    have hcomm := Proj.awayι_toSpecZero (𝒜 k) (sGen k j) (sGen_mem_𝒜 k j) zero_lt_one
    let Aj := CommRingCat.of (HomogeneousLocalization.Away (𝒜 k) (sGen k j))
    let φj : CommRingCat.of (𝒜 k 0) ⟶ Aj :=
      CommRingCat.ofHom (algebraMap (𝒜 k 0) (HomogeneousLocalization.Away (𝒜 k) (sGen k j)))
    have happ := congr_arg (fun ψ : Spec Aj ⟶ YSch k =>
      (Scheme.ΓSpecIso Aj).hom (ψ.appTop rY)) hcomm
    have hrhs : (Scheme.ΓSpecIso Aj).hom ((Spec.map φj).appTop rY) =
        HomogeneousLocalization.fromZeroRingHom (𝒜 k) (Submonoid.powers (sGen k j)) r := by
      have h1 := congr_arg (fun ψ => (Scheme.ΓSpecIso Aj).hom (ψ r))
        (Scheme.ΓSpecIso_inv_naturality φj).symm
      change (Scheme.ΓSpecIso Aj).hom ((Spec.map φj).appTop rY) =
        ((Scheme.ΓSpecIso Aj).inv ≫ (Scheme.ΓSpecIso Aj).hom) (φj r) at h1
      rw [Iso.inv_hom_id] at h1; exact h1
    rw [hrhs] at happ
    let isoAw := Proj.basicOpenIsoAway (𝒜 k) (sGen k j) (sGen_mem_𝒜 k j) zero_lt_one
    let isoSp := Proj.basicOpenIsoSpec (𝒜 k) (sGen k j) (sGen_mem_𝒜 k j) zero_lt_one
    have hι_fac : isoSp.inv ≫ (UChart k j).ι = ιj := rfl
    have happ_lhs : (Scheme.ΓSpecIso Aj).hom (ιj.appTop ((fMor k).appTop rY)) =
        isoAw.inv ((XSch k).presheaf.map (homOfLE (le_top : UChart k j ≤ ⊤)).op
          ((fMor k).appTop rY)) := by
      have hι_app : ιj.appTop ((fMor k).appTop rY) =
          isoSp.inv.appTop ((UChart k j).ι.appTop ((fMor k).appTop rY)) := by
        rw [← hι_fac]; rfl
      have htop_res : (UChart k j).ι.appTop ((fMor k).appTop rY) =
          (UChart k j).topIso.inv
            ((XSch k).presheaf.map (homOfLE (le_top : UChart k j ≤ ⊤)).op
              ((fMor k).appTop rY)) := by
        change (XSch k).presheaf.map (homOfLE (le_top : (UChart k j).ι ''ᵁ ⊤ ≤ ⊤)).op
          ((fMor k).appTop rY) =
          (XSch k).presheaf.map (eqToHom (UChart k j).ι_image_top).op
            ((XSch k).presheaf.map (homOfLE (le_top : UChart k j ≤ ⊤)).op ((fMor k).appTop rY))
        symm
        rw [← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp]
        exact congr_arg (fun m : (UChart k j).ι ''ᵁ ⊤ ⟶ ⊤ =>
          (XSch k).presheaf.map m.op ((fMor k).appTop rY)) (Subsingleton.elim _ _)
      rw [hι_app, htop_res]
      have hkey : (UChart k j).topIso.inv ≫ isoSp.inv.appTop ≫ (Scheme.ΓSpecIso Aj).hom =
          isoAw.inv := by
        dsimp only [XSch, UChart] at isoSp isoAw ⊢
        rw [← cancel_epi isoAw.hom, Iso.hom_inv_id, ← cancel_epi (Scheme.ΓSpecIso Aj).hom]
        have hbt : isoSp.hom.appTop =
            (Scheme.ΓSpecIso Aj).hom ≫ isoAw.hom ≫ (UChart k j).topIso.inv :=
          Proj.basicOpenToSpec_app_top (𝒜 k) (sGen k j)
        have hid : isoSp.hom.appTop ≫ isoSp.inv.appTop = 𝟙 _ := by
          rw [← Scheme.Hom.comp_appTop, isoSp.inv_hom_id, Scheme.Hom.id_appTop]
        dsimp only [XSch, UChart] at hbt hid ⊢
        simp only [← Category.assoc] at hbt ⊢
        rw [← hbt]
        calc isoSp.hom.appTop ≫ isoSp.inv.appTop ≫ (Scheme.ΓSpecIso Aj).hom
            = (isoSp.hom.appTop ≫ isoSp.inv.appTop) ≫ (Scheme.ΓSpecIso Aj).hom :=
              (Category.assoc _ _ _).symm
          _ = (Scheme.ΓSpecIso Aj).hom ≫ 𝟙 _ := by
              rw [hid, Category.id_comp, Category.comp_id]
      exact congr_arg (fun ψ => ψ ((XSch k).presheaf.map
        (homOfLE (le_top : UChart k j ≤ ⊤)).op ((fMor k).appTop rY))) hkey
    change (Scheme.ΓSpecIso Aj).hom (ιj.appTop ((fMor k).appTop rY)) = _ at happ
    rw [happ_lhs] at happ
    apply isoAw.commRingCatIsoToRingEquiv.symm.injective
    refine happ.trans ?_
    symm
    exact isoAw.commRingCatIsoToRingEquiv.symm_apply_apply
      (HomogeneousLocalization.fromZeroRingHom (𝒜 k) (Submonoid.powers (sGen k j)) r)
  change ι.app (UChart k j) rU = 0
  rw [← hf_rY]
  have hnat := congr_arg (fun φ => φ ((fMor k).appTop rY))
    (ι.naturality (homOfLE (le_top : UChart k j ≤ ⊤)).op)
  change ι.app (UChart k j) _ =
    ((fMor k).fiber s₀).presheaf.map (homOfLE le_top).op ((ι ≫ fMor k).appTop rY) at hnat
  refine hnat.trans ?_
  rw [Scheme.Hom.fiber_fac, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hres0,
    map_zero, map_zero]

lemma origin_chart_one_zero (k : Type u) [Field k] (i : Fin 4) (r : 𝒜 k 0)
    (hr : r ∈ (originPt k).asIdeal)
    (hid : (r : SRing k) * sGen k 2 ^ 2 = sGen k i * sGen k 3) :
    (1 : Γ((fMor k).fiber (originPt k),
      ((fMor k).fiberι (originPt k)) ⁻¹ᵁ (UChart k i ⊓ UChart k 3))) = 0 := by
  classical
  let ι := (fMor k).fiberι (originPt k)
  let hdeg_i3 : sGen k i * sGen k 3 ∈ 𝒜 k (1 + 1) :=
    SetLike.mul_mem_graded (sGen_mem_𝒜 k i) (sGen_mem_𝒜 k 3)
  let hne_i3 : sGen k i * sGen k 3 ≠ 0 := mul_ne_zero (sGen_ne_zero k i) (sGen_ne_zero k 3)
  have hUi3 : UChart k i ⊓ UChart k 3 = Proj.basicOpen (𝒜 k) (sGen k i * sGen k 3) :=
    (Proj.basicOpen_mul (𝒜 k) (sGen k i) (sGen k 3)).symm
  let eUi := chartToAway (sGen k i) (sGen_mem_𝒜 k i) zero_lt_one (show UChart k i = _ from rfl)
  let eUi3 := chartToAway (sGen k i * sGen k 3) hdeg_i3 (by omega) hUi3
  let rSec : Γ(XSch k, UChart k i) :=
    eUi.symm (HomogeneousLocalization.fromZeroRingHom (𝒜 k) (Submonoid.powers (sGen k i)) r)
  let invR : Γ(XSch k, UChart k i ⊓ UChart k 3) := eUi3.symm
    (HomogeneousLocalization.Away.mk (𝒜 k) hdeg_i3 1 (sGen k 2 ^ 2)
      (by simpa using SetLike.pow_mem_graded 2 (sGen_mem_𝒜 k 2)))
  have h1 : (XSch k).presheaf.map (homOfLE inf_le_left).op rSec * invR = 1 := by
    apply eUi3.injective
    apply awayToFrac_injective hne_i3 hdeg_i3
    let ψ : Γ(XSch k, UChart k i ⊓ UChart k 3) →+* Frac4 k :=
      (awayToFrac hne_i3).comp eUi3.toRingHom
    change ψ ((XSch k).presheaf.map (homOfLE inf_le_left).op rSec * invR) = ψ 1
    rw [ψ.map_mul, ψ.map_one]
    dsimp only [ψ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    have hL : awayToFrac hne_i3 (eUi3 ((XSch k).presheaf.map (homOfLE inf_le_left).op rSec)) =
        p4ToFrac k r.1.1 := by
      have hUi : UChart k i = Proj.basicOpen (𝒜 k) (sGen k i) := rfl
      refine (awayToFrac_chartToAway_res hne_i3 (sGen_ne_zero k i) hdeg_i3 (by omega)
        (sGen_mem_𝒜 k i) zero_lt_one (sGen_mem_𝒜 k 3) rfl hUi3 hUi
        (inf_le_left : UChart k i ⊓ UChart k 3 ≤ _) rSec).trans ?_
      exact (congr_arg (awayToFrac (sGen_ne_zero k i)) (eUi.apply_symm_apply _)).trans
        (awayToFrac_fromZero _ r)
    have hR : awayToFrac hne_i3 (eUi3 invR) =
        p4ToFrac k (sGen k 2 ^ 2).1 * (p4ToFrac k (sGen k i * sGen k 3).1)⁻¹ := by
      dsimp only [invR]
      rw [RingEquiv.apply_symm_apply, awayToFrac_mk, pow_one]
    rw [hL, hR, ← mul_assoc, ← map_mul,
      show r.1.1 * (sGen k 2 ^ 2).1 = (sGen k i * sGen k 3).1 from congr_arg Subtype.val hid,
      mul_inv_cancel₀ (p4ToFrac_ne_zero fun h0 => hne_i3 (Subtype.ext h0))]
  have hkill : ι.app (UChart k i ⊓ UChart k 3)
      ((XSch k).presheaf.map (homOfLE inf_le_left).op rSec) = 0 := by
    have hn := congr_arg (fun φ => φ rSec)
      (ι.naturality (homOfLE (inf_le_left : UChart k i ⊓ UChart k 3 ≤ UChart k i)).op)
    change ι.app _ _ = ((fMor k).fiber (originPt k)).presheaf.map _ (ι.app (UChart k i) rSec) at hn
    have hk0 : ι.app (UChart k i) rSec = 0 := fiber_kill_origin_ideal k hr i
    exact hn.trans (by rw [hk0, map_zero])
  have hm := congr_arg (ι.app (UChart k i ⊓ UChart k 3)) h1
  rw [map_one, map_mul, hkill, zero_mul] at hm
  exact hm.symm

lemma origin_chart_g23_eq (k : Type u) [Field k] :
    let eU2 := chartToAway (sGen k 2) (sGen_mem_𝒜 k 2) zero_lt_one (show UChart k 2 = _ from rfl)
    let tSec : Γ(XSch k, UChart k 2) := eU2.symm
      (HomogeneousLocalization.Away.mk (𝒜 k) (sGen_mem_𝒜 k 2) 1 (sGen k 3)
        (by simpa [pow_one] using sGen_mem_𝒜 k 3))
    (gij k 2 3).val =
      (XSch k).presheaf.map (homOfLE (inf_le_left : UChart k 2 ⊓ UChart k 3 ≤ _)).op tSec := by
  classical
  intro eU2 tSec
  have hdeg23 : sGen k 2 * sGen k 3 ∈ 𝒜 k (1 + 1) :=
    SetLike.mul_mem_graded (sGen_mem_𝒜 k 2) (sGen_mem_𝒜 k 3)
  have hne23 : sGen k 2 * sGen k 3 ≠ 0 := mul_ne_zero (sGen_ne_zero k 2) (sGen_ne_zero k 3)
  have hU23 : UChart k 2 ⊓ UChart k 3 = Proj.basicOpen (𝒜 k) (sGen k 2 * sGen k 3) :=
    (Proj.basicOpen_mul (𝒜 k) (sGen k 2) (sGen k 3)).symm
  let eU23 := chartToAway (sGen k 2 * sGen k 3) hdeg23 (by omega) hU23
  apply eU23.injective
  apply awayToFrac_injective hne23 hdeg23
  have hU2 : UChart k 2 = Proj.basicOpen (𝒜 k) (sGen k 2) := rfl
  refine (awayToFrac_gij k 2 3).trans (Eq.trans ?_
    (awayToFrac_chartToAway_res hne23 (sGen_ne_zero k 2) hdeg23 (by omega)
      (sGen_mem_𝒜 k 2) zero_lt_one (sGen_mem_𝒜 k 3) rfl hU23 hU2
      (inf_le_left : UChart k 2 ⊓ UChart k 3 ≤ _) tSec).symm)
  symm
  refine (congr_arg (awayToFrac (sGen_ne_zero k 2)) (eU2.apply_symm_apply _)).trans ?_
  refine (awayToFrac_mk (sGen_ne_zero k 2) (sGen_mem_𝒜 k 2) 1 (sGen k 3) _).trans ?_
  dsimp [sGen, mkS]
  rw [p4_monomial_div_eq_vec (n := 1) (by simp [(mkExp_apply 0 0 2 1).2.2.2]),
    laurentToFrac_single, map_one, map_one, one_mul]
  obtain ⟨a0, a1, a2, _⟩ := mkExp_apply 0 0 2 1
  congr 2; funext l
  fin_cases l <;> simp [frameExp, a0, a1, a2]

lemma origin_chart_rels (k : Type u) [Field k] :
    let ι := (fMor k).fiberι (originPt k)
    let eU2 := chartToAway (sGen k 2) (sGen_mem_𝒜 k 2) zero_lt_one (show UChart k 2 = _ from rfl)
    let tSec : Γ(XSch k, UChart k 2) := eU2.symm
      (HomogeneousLocalization.Away.mk (𝒜 k) (sGen_mem_𝒜 k 2) 1 (sGen k 3)
        (by simpa [pow_one] using sGen_mem_𝒜 k 3))
    ι.app (UChart k 0 ⊓ UChart k 2)
      ((XSch k).presheaf.map (homOfLE inf_le_right).op tSec * (gij k 0 2).val) = 0 ∧
    ι.app (UChart k 1 ⊓ UChart k 2)
      ((XSch k).presheaf.map (homOfLE inf_le_right).op tSec * (gij k 1 2).val) = 0 ∧
    (1 : Γ((fMor k).fiber (originPt k), ι ⁻¹ᵁ (UChart k 0 ⊓ UChart k 3))) = 0 ∧
    (1 : Γ((fMor k).fiber (originPt k), ι ⁻¹ᵁ (UChart k 1 ⊓ UChart k 3))) = 0 ∧
    ι.app (UChart k 2 ⊓ UChart k 3) (gij k 2 3).val =
      ι.app (UChart k 2 ⊓ UChart k 3) ((XSch k).presheaf.map (homOfLE inf_le_left).op tSec) := by
  classical
  let s₀ := originPt k
  let ι := (fMor k).fiberι s₀
  let Z := (fMor k).fiber s₀
  let eU : ∀ j : Fin 4, Γ(XSch k, UChart k j) ≃+*
      HomogeneousLocalization.Away (𝒜 k) (sGen k j) := fun j =>
    chartToAway (sGen k j) (sGen_mem_𝒜 k j) zero_lt_one rfl
  let eUij : ∀ i j : Fin 4, Γ(XSch k, UChart k i ⊓ UChart k j) ≃+*
      HomogeneousLocalization.Away (𝒜 k) (sGen k i * sGen k j) := fun i j =>
    chartToAway (sGen k i * sGen k j)
      (SetLike.mul_mem_graded (sGen_mem_𝒜 k i) (sGen_mem_𝒜 k j)) (by omega)
      (show UChart k i ⊓ UChart k j = _ from (Proj.basicOpen_mul (𝒜 k) (sGen k i) (sGen k j)).symm)
  let tSec : Γ(XSch k, UChart k 2) := (eU 2).symm
    (HomogeneousLocalization.Away.mk (𝒜 k) (sGen_mem_𝒜 k 2) 1 (sGen k 3)
      (by simpa using sGen_mem_𝒜 k 3))
  have ht_frac : awayToFrac (sGen_ne_zero k 2) (eU 2 tSec) =
      vecToFrac k (Multiplicative.ofAdd ![0, 0, 1]) := by
    dsimp [tSec]; rw [RingEquiv.apply_symm_apply, awayToFrac_mk]
    dsimp [sGen, mkS]
    rw [p4_monomial_div_eq_vec (n := 1) (by simp [(mkExp_apply 0 0 2 1).2.2.2]),
      laurentToFrac_single, map_one, map_one, one_mul]
    obtain ⟨a0, a1, a2, _⟩ := mkExp_apply 0 0 2 1
    congr 2; funext l; fin_cases l <;> simp [a0, a1, a2]
  have hkill_ij : ∀ (i j : Fin 4) (r : 𝒜 k 0), r ∈ s₀.asIdeal →
      ι.app (UChart k i ⊓ UChart k j)
        ((XSch k).presheaf.map (homOfLE inf_le_left).op
          ((eU i).symm (HomogeneousLocalization.fromZeroRingHom (𝒜 k)
            (Submonoid.powers (sGen k i)) r))) = 0 := fun i j r hr => by
    have hn := congr_arg (fun φ => φ ((eU i).symm
      (HomogeneousLocalization.fromZeroRingHom (𝒜 k) (Submonoid.powers (sGen k i)) r)))
      (ι.naturality (homOfLE (inf_le_left : UChart k i ⊓ UChart k j ≤ UChart k i)).op)
    change ι.app _ _ = Z.presheaf.map _ (ι.app (UChart k i) _) at hn
    have hk0 : ι.app (UChart k i)
        ((eU i).symm (HomogeneousLocalization.fromZeroRingHom (𝒜 k) _ r)) = 0 :=
      fiber_kill_origin_ideal k hr i
    exact hn.trans (by rw [hk0, map_zero])
  have h02_zero : ι.app (UChart k 0 ⊓ UChart k 2)
      ((XSch k).presheaf.map (homOfLE inf_le_right).op tSec * (gij k 0 2).val) = 0 := by
    let q02 : Γ(XSch k, UChart k 0 ⊓ UChart k 2) := (eUij 0 2).symm
      (HomogeneousLocalization.Away.mk (𝒜 k)
        (SetLike.mul_mem_graded (sGen_mem_𝒜 k 0) (sGen_mem_𝒜 k 2)) 1
        (mkS k 2 0 0 2 (by omega) (by omega)) (mkS_mem_𝒜 k 2 0 0 2 _ _))
    have hfac : (XSch k).presheaf.map (homOfLE inf_le_right).op tSec * (gij k 0 2).val =
        (XSch k).presheaf.map (homOfLE inf_le_left).op
          ((eU 0).symm (HomogeneousLocalization.fromZeroRingHom (𝒜 k) _ (xZero k))) * q02 := by
      apply (eUij 0 2).injective
      apply awayToFrac_injective (mul_ne_zero (sGen_ne_zero k 0) (sGen_ne_zero k 2))
        (SetLike.mul_mem_graded (sGen_mem_𝒜 k 0) (sGen_mem_𝒜 k 2))
      dsimp only [eUij]
      rw [map_mul, map_mul, map_mul, map_mul,
        awayToFrac_chartToAway_res (mul_ne_zero (sGen_ne_zero k 0) (sGen_ne_zero k 2))
          (sGen_ne_zero k 2) (SetLike.mul_mem_graded (sGen_mem_𝒜 k 0) (sGen_mem_𝒜 k 2)) (by omega)
          (sGen_mem_𝒜 k 2) zero_lt_one (sGen_mem_𝒜 k 0) (mul_comm _ _)
          (show UChart k 0 ⊓ UChart k 2 = _ from (Proj.basicOpen_mul (𝒜 k) (sGen k 0) (sGen k 2)).symm)
          (show UChart k 2 = _ from rfl)
          (inf_le_right : UChart k 0 ⊓ UChart k 2 ≤ _),
        ht_frac, awayToFrac_gij,
        awayToFrac_chartToAway_res (mul_ne_zero (sGen_ne_zero k 0) (sGen_ne_zero k 2))
          (sGen_ne_zero k 0) (SetLike.mul_mem_graded (sGen_mem_𝒜 k 0) (sGen_mem_𝒜 k 2)) (by omega)
          (sGen_mem_𝒜 k 0) zero_lt_one (sGen_mem_𝒜 k 2) rfl
          (show UChart k 0 ⊓ UChart k 2 = _ from (Proj.basicOpen_mul (𝒜 k) (sGen k 0) (sGen k 2)).symm)
          (show UChart k 0 = _ from rfl)
          (inf_le_left : UChart k 0 ⊓ UChart k 2 ≤ _),
        RingEquiv.apply_symm_apply, awayToFrac_fromZero,
        RingEquiv.apply_symm_apply, awayToFrac_mk, pow_one]
      dsimp [xZero, sGen, mkS, frameExp, vecToFrac]
      have hmp : ∀ e : Fin 4 →₀ ℕ, p4ToFrac k (MvPolynomial.monomial e (1 : k)) =
          p4ToFrac k (MvPolynomial.X 0) ^ e 0 * p4ToFrac k (MvPolynomial.X 1) ^ e 1 *
          p4ToFrac k (MvPolynomial.X 2) ^ e 2 * p4ToFrac k (MvPolynomial.X 3) ^ e 3 := fun e => by
        rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul, Finsupp.prod_of_support_subset e
          (Finset.subset_univ _) _ (fun _ _ => pow_zero _), map_prod, Fin.prod_univ_four]
        simp only [map_pow]
      have hcs : ∀ a : Fin 3, (MvPolynomial.X (Fin.castSucc a) : P4 k) =
          (MvPolynomial.X (⟨a.1, by omega⟩ : Fin 4) : P4 k) := fun _ => rfl
      simp only [map_mul, hmp, Fin.prod_univ_three, hcs]
      obtain ⟨a0, a1, a2, a3⟩ := mkExp_apply 1 0 0 0
      obtain ⟨b0, b1, b2, b3⟩ := mkExp_apply 2 0 0 2
      obtain ⟨c0, c1, c2, c3⟩ := mkExp_apply 1 0 0 1
      obtain ⟨d0, d1, d2, d3⟩ := mkExp_apply 0 0 1 1
      simp only [a0, a1, a2, a3, b0, b1, b2, b3, c0, c1, c2, c3, d0, d1, d2, d3]
      have h2eq : (⟨(2 : Fin 3).1, by omega⟩ : Fin 4) = 2 := rfl
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, h2eq]
      have hX0 : p4ToFrac k (MvPolynomial.X 0) ≠ 0 := p4ToFrac_ne_zero (MvPolynomial.X_ne_zero _)
      have hX2 : p4ToFrac k (MvPolynomial.X 2) ≠ 0 := p4ToFrac_ne_zero (MvPolynomial.X_ne_zero _)
      have hX3 : p4ToFrac k (MvPolynomial.X 3) ≠ 0 := p4ToFrac_ne_zero (MvPolynomial.X_ne_zero _)
      norm_num; field_simp [hX0, hX2, hX3]
    rw [hfac, map_mul, hkill_ij 0 2 (xZero k) (xZero_mem_origin k), zero_mul]
  have h12_zero : ι.app (UChart k 1 ⊓ UChart k 2)
      ((XSch k).presheaf.map (homOfLE inf_le_right).op tSec * (gij k 1 2).val) = 0 := by
    let q12 : Γ(XSch k, UChart k 1 ⊓ UChart k 2) := (eUij 1 2).symm
      (HomogeneousLocalization.Away.mk (𝒜 k)
        (SetLike.mul_mem_graded (sGen_mem_𝒜 k 1) (sGen_mem_𝒜 k 2)) 1
        (mkS k 0 2 0 2 (by omega) (by omega)) (mkS_mem_𝒜 k 0 2 0 2 _ _))
    have hfac : (XSch k).presheaf.map (homOfLE inf_le_right).op tSec * (gij k 1 2).val =
        (XSch k).presheaf.map (homOfLE inf_le_left).op
          ((eU 1).symm (HomogeneousLocalization.fromZeroRingHom (𝒜 k) _ (yZero k))) * q12 := by
      apply (eUij 1 2).injective
      apply awayToFrac_injective (mul_ne_zero (sGen_ne_zero k 1) (sGen_ne_zero k 2))
        (SetLike.mul_mem_graded (sGen_mem_𝒜 k 1) (sGen_mem_𝒜 k 2))
      dsimp only [eUij]
      rw [map_mul, map_mul, map_mul, map_mul,
        awayToFrac_chartToAway_res (mul_ne_zero (sGen_ne_zero k 1) (sGen_ne_zero k 2))
          (sGen_ne_zero k 2) (SetLike.mul_mem_graded (sGen_mem_𝒜 k 1) (sGen_mem_𝒜 k 2)) (by omega)
          (sGen_mem_𝒜 k 2) zero_lt_one (sGen_mem_𝒜 k 1) (mul_comm _ _)
          (show UChart k 1 ⊓ UChart k 2 = _ from (Proj.basicOpen_mul (𝒜 k) (sGen k 1) (sGen k 2)).symm)
          (show UChart k 2 = _ from rfl)
          (inf_le_right : UChart k 1 ⊓ UChart k 2 ≤ _),
        ht_frac, awayToFrac_gij,
        awayToFrac_chartToAway_res (mul_ne_zero (sGen_ne_zero k 1) (sGen_ne_zero k 2))
          (sGen_ne_zero k 1) (SetLike.mul_mem_graded (sGen_mem_𝒜 k 1) (sGen_mem_𝒜 k 2)) (by omega)
          (sGen_mem_𝒜 k 1) zero_lt_one (sGen_mem_𝒜 k 2) rfl
          (show UChart k 1 ⊓ UChart k 2 = _ from (Proj.basicOpen_mul (𝒜 k) (sGen k 1) (sGen k 2)).symm)
          (show UChart k 1 = _ from rfl)
          (inf_le_left : UChart k 1 ⊓ UChart k 2 ≤ _),
        RingEquiv.apply_symm_apply, awayToFrac_fromZero,
        RingEquiv.apply_symm_apply, awayToFrac_mk, pow_one]
      dsimp [yZero, sGen, mkS, frameExp, vecToFrac]
      have hmp : ∀ e : Fin 4 →₀ ℕ, p4ToFrac k (MvPolynomial.monomial e (1 : k)) =
          p4ToFrac k (MvPolynomial.X 0) ^ e 0 * p4ToFrac k (MvPolynomial.X 1) ^ e 1 *
          p4ToFrac k (MvPolynomial.X 2) ^ e 2 * p4ToFrac k (MvPolynomial.X 3) ^ e 3 := fun e => by
        rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul, Finsupp.prod_of_support_subset e
          (Finset.subset_univ _) _ (fun _ _ => pow_zero _), map_prod, Fin.prod_univ_four]
        simp only [map_pow]
      have hcs : ∀ a : Fin 3, (MvPolynomial.X (Fin.castSucc a) : P4 k) =
          (MvPolynomial.X (⟨a.1, by omega⟩ : Fin 4) : P4 k) := fun _ => rfl
      simp only [map_mul, hmp, Fin.prod_univ_three, hcs]
      obtain ⟨a0, a1, a2, a3⟩ := mkExp_apply 0 1 0 0
      obtain ⟨b0, b1, b2, b3⟩ := mkExp_apply 0 2 0 2
      obtain ⟨c0, c1, c2, c3⟩ := mkExp_apply 0 1 0 1
      obtain ⟨d0, d1, d2, d3⟩ := mkExp_apply 0 0 1 1
      simp only [a0, a1, a2, a3, b0, b1, b2, b3, c0, c1, c2, c3, d0, d1, d2, d3]
      have h2eq : (⟨(2 : Fin 3).1, by omega⟩ : Fin 4) = 2 := rfl
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, h2eq]
      have hX1 : p4ToFrac k (MvPolynomial.X 1) ≠ 0 := p4ToFrac_ne_zero (MvPolynomial.X_ne_zero _)
      have hX2 : p4ToFrac k (MvPolynomial.X 2) ≠ 0 := p4ToFrac_ne_zero (MvPolynomial.X_ne_zero _)
      have hX3 : p4ToFrac k (MvPolynomial.X 3) ≠ 0 := p4ToFrac_ne_zero (MvPolynomial.X_ne_zero _)
      norm_num; field_simp [hX1, hX2, hX3]
    rw [hfac, map_mul, hkill_ij 1 2 (yZero k) (yZero_mem_origin k), zero_mul]
  have h03_one : (1 : Γ(Z, ι ⁻¹ᵁ (UChart k 0 ⊓ UChart k 3))) = 0 :=
    origin_chart_one_zero k 0 (xZero k) (xZero_mem_origin k)
      (by dsimp [xZero, sGen]; simp only [mkS_pow, mkS_mul])
  have h13_one : (1 : Γ(Z, ι ⁻¹ᵁ (UChart k 1 ⊓ UChart k 3))) = 0 :=
    origin_chart_one_zero k 1 (yZero k) (yZero_mem_origin k)
      (by dsimp [yZero, sGen]; simp only [mkS_pow, mkS_mul])
  have h23_eq : (gij k 2 3).val =
      (XSch k).presheaf.map (homOfLE (inf_le_left : UChart k 2 ⊓ UChart k 3 ≤ _)).op tSec :=
    origin_chart_g23_eq k
  exact ⟨h02_zero, h12_zero, h03_one, h13_one, congr_arg (ι.app (UChart k 2 ⊓ UChart k 3)) h23_eq⟩

theorem not_isZero_origin_fiber_H0 (k : Type u) [Field k] :
    ¬ IsZero (sheafCohomology ((fMor k).fiber (originPt k))
      ((Scheme.Modules.pullback ((fMor k).fiberι (originPt k))).obj (LBun k)) 0) := by
  let s₀ := originPt k
  let Z := (fMor k).fiber s₀
  let ι : Z ⟶ XSch k := (fMor k).fiberι s₀
  let adj := Scheme.Modules.pullbackPushforwardAdjunction ι
  have hex_pull : ∃ (LZ : Z.Modules) (η : LBun k ⟶ (Scheme.Modules.pushforward ι).obj LZ),
      (∀ (N : Z.Modules) (φ : LBun k ⟶ (Scheme.Modules.pushforward ι).obj N),
        ∃ ψ : LZ ⟶ N, η ≫ (Scheme.Modules.pushforward ι).map ψ = φ) ∧
      (LZ = (Scheme.Modules.pullback ι).obj (LBun k)) :=
    ⟨(Scheme.Modules.pullback ι).obj (LBun k), adj.unit.app (LBun k), fun N φ =>
      ⟨(adj.homEquiv (LBun k) N).symm φ,
        ((adj.homEquiv (LBun k) N).apply_symm_apply φ)⟩, rfl⟩
  rcases hex_pull with ⟨LZ, η, hη_univ, hLZ_eq⟩
  let eSec : ∀ j : Fin 4, Γ(LBun k, UChart k j) := fun j =>
    gluedTrivSec (UChart k) (gij k) (gij_diag k) (gij_cocycle k) j (UChart k j) le_rfl 1
  have heSec_trans : ∀ i j : Fin 4,
      (LBun k).presheaf.map (homOfLE (inf_le_right : UChart k i ⊓ UChart k j ≤ _)).op (eSec j) =
      (gij k i j).val •
        (LBun k).presheaf.map (homOfLE (inf_le_left : UChart k i ⊓ UChart k j ≤ _)).op (eSec i) := by
    intro i j
    have hL := gluedTrivSec_nat (UChart k) (gij k) (gij_diag k) (gij_cocycle k) j
      (inf_le_right : UChart k i ⊓ UChart k j ≤ UChart k j) le_rfl 1
    have hR := gluedTrivSec_nat (UChart k) (gij k) (gij_diag k) (gij_cocycle k) i
      (inf_le_left : UChart k i ⊓ UChart k j ≤ UChart k i) le_rfl 1
    change (LBun k).presheaf.map _ (eSec j) = _ at hL
    change (LBun k).presheaf.map _ (eSec i) = _ at hR
    rw [hL, hR,
      show ((XSch k).presheaf.map (homOfLE (inf_le_right : UChart k i ⊓ UChart k j ≤ _)).op) 1 = 1
        from map_one _,
      show ((XSch k).presheaf.map (homOfLE (inf_le_left : UChart k i ⊓ UChart k j ≤ _)).op) 1 = 1
        from map_one _,
      ← gluedTrivSec_smul, mul_one]
    apply (gluedTrivSec (UChart k) (gij k) (gij_diag k) (gij_cocycle k) i
      (UChart k i ⊓ UChart k j) inf_le_left).symm.injective
    rw [AddEquiv.symm_apply_apply,
      gluedTrivSec_change (UChart k) (gij k) (gij_diag k) (gij_cocycle k) i j inf_le_left inf_le_right,
      AddEquiv.symm_apply_apply, mul_one]
    change (XSch k).presheaf.map (𝟙 _) (gij k i j).val = (gij k i j).val
    rw [(XSch k).presheaf.map_id]; rfl
  let ZU : Fin 4 → Z.Opens := fun j => ι ⁻¹ᵁ UChart k j
  have hZU_cov : ⨆ j : Fin 4, ZU j = ⊤ := by
    ext z; simp only [Opens.coe_top, Set.mem_univ, iff_true]
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (show ι.base z ∈ ⨆ j, UChart k j by rw [iSup_UChart]; trivial)
    exact Opens.mem_iSup.mpr ⟨j, hj⟩
  let ηApp : ∀ U : (XSch k).Opens, Γ(LBun k, U) →+ Γ(LZ, ι ⁻¹ᵁ U) := fun U =>
    (η.val.app (op U)).hom.toAddMonoidHom
  have hη_nat : ∀ {U₁ U₂ : (XSch k).Opens} (h : U₁ ≤ U₂) (x : Γ(LBun k, U₂)),
      ηApp U₁ ((LBun k).presheaf.map (homOfLE h).op x) =
        LZ.presheaf.map (homOfLE (fun _ hz => h hz : ι ⁻¹ᵁ U₁ ≤ ι ⁻¹ᵁ U₂)).op (ηApp U₂ x) := fun h x =>
    congr_arg (fun φ => φ x) (η.val.naturality (homOfLE h).op)
  have hη_smul : ∀ (U : (XSch k).Opens) (a : Γ(XSch k, U)) (x : Γ(LBun k, U)),
      ηApp U (a • x) = ι.app U a • ηApp U x := fun U a x =>
    (η.val.app (op U)).hom.map_smul a x
  classical
  let smZ : ∀ (W : Z.Opens), Γ(Z, W) → Γ(LZ, W) → Γ(LZ, W) := fun W a x =>
    ((show Z.ringCatSheaf.obj.obj (op W) from a) •
      (show LZ.val.obj (op W) from x) : LZ.val.obj (op W))
  have hsmZ_mul : ∀ (W : Z.Opens) (a b : Γ(Z, W)) (x : Γ(LZ, W)),
      smZ W a (smZ W b x) = smZ W (a * b) x := fun W a b x =>
    (mul_smul (show Z.ringCatSheaf.obj.obj (op W) from a)
      (show Z.ringCatSheaf.obj.obj (op W) from b) (show LZ.val.obj (op W) from x)).symm
  have hsmZ_one : ∀ (W : Z.Opens) (x : Γ(LZ, W)), smZ W 1 x = x := fun W x =>
    one_smul (Z.ringCatSheaf.obj.obj (op W)) (show LZ.val.obj (op W) from x)
  have hsmZ_zero : ∀ (W : Z.Opens) (x : Γ(LZ, W)), smZ W 0 x = 0 := fun W x =>
    zero_smul (Z.ringCatSheaf.obj.obj (op W)) (show LZ.val.obj (op W) from x)
  let eZ : ∀ j : Fin 4, Γ(LZ, ZU j) := fun j => ηApp (UChart k j) (eSec j)
  have heZ_trans : ∀ i j : Fin 4,
      LZ.presheaf.map (homOfLE (inf_le_right : ZU i ⊓ ZU j ≤ ZU j)).op (eZ j) =
      smZ (ZU i ⊓ ZU j) (ι.app (UChart k i ⊓ UChart k j) (gij k i j).val)
        (LZ.presheaf.map (homOfLE (inf_le_left : ZU i ⊓ ZU j ≤ ZU i)).op (eZ i)) := by
    intro i j
    exact (hη_nat (inf_le_right : UChart k i ⊓ UChart k j ≤ UChart k j) (eSec j)).symm.trans
      ((congr_arg (ηApp (UChart k i ⊓ UChart k j)) (heSec_trans i j)).trans
        ((hη_smul (UChart k i ⊓ UChart k j) (gij k i j).val _).trans
          (congr_arg (smZ (ZU i ⊓ ZU j) (ι.app (UChart k i ⊓ UChart k j) (gij k i j).val))
            (hη_nat (inf_le_left : UChart k i ⊓ UChart k j ≤ UChart k i) (eSec i)))))
  let eU2 := chartToAway (sGen k 2) (sGen_mem_𝒜 k 2) zero_lt_one (show UChart k 2 = _ from rfl)
  let tSec : Γ(XSch k, UChart k 2) := eU2.symm
    (HomogeneousLocalization.Away.mk (𝒜 k) (sGen_mem_𝒜 k 2) 1 (sGen k 3)
      (by simpa [pow_one] using sGen_mem_𝒜 k 3))
  obtain ⟨h02_zero, h12_zero, h03_one, h13_one, h23_eq⟩ := origin_chart_rels k
  let sf : ∀ j : Fin 4, LZ.presheaf.obj (op (ZU j))
    | 0 => 0
    | 1 => 0
    | 2 => smZ (ZU 2) (ι.app (UChart k 2) tSec) (eZ 2)
    | 3 => eZ 3
  have hsf_comp : ∀ i j : Fin 4,
      LZ.presheaf.map (homOfLE (inf_le_left : ZU i ⊓ ZU j ≤ ZU i)).op (sf i) =
      LZ.presheaf.map (homOfLE (inf_le_right : ZU i ⊓ ZU j ≤ ZU j)).op (sf j) := by
    suffices hlt : ∀ i j : Fin 4, i < j →
        LZ.presheaf.map (homOfLE (inf_le_left : ZU i ⊓ ZU j ≤ ZU i)).op (sf i) =
        LZ.presheaf.map (homOfLE (inf_le_right : ZU i ⊓ ZU j ≤ ZU j)).op (sf j) by
      intro i j
      rcases lt_trichotomy i j with h | rfl | h
      · exact hlt i j h
      · rfl
      · have hsw := congr_arg (LZ.presheaf.map (homOfLE (inf_comm (ZU i) (ZU j)).le).op)
          (hlt j i h).symm
        simpa only [← AddCommGrpCat.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]
          using hsw
    have hsmul_res : ∀ {A B : (XSch k).Opens} (h : A ≤ B) (r : Γ(XSch k, B))
        (m : Γ(LZ, ι ⁻¹ᵁ B)),
        LZ.presheaf.map (homOfLE (fun _ hz => h hz : ι ⁻¹ᵁ A ≤ ι ⁻¹ᵁ B)).op
          (smZ (ι ⁻¹ᵁ B) (ι.app B r) m) =
        smZ (ι ⁻¹ᵁ A) (ι.app A ((XSch k).presheaf.map (homOfLE h).op r))
          (LZ.presheaf.map (homOfLE (fun _ hz => h hz : ι ⁻¹ᵁ A ≤ ι ⁻¹ᵁ B)).op m) := by
      intro A B h r m
      have h1 : LZ.presheaf.map (homOfLE (fun _ hz => h hz : ι ⁻¹ᵁ A ≤ ι ⁻¹ᵁ B)).op
          (smZ (ι ⁻¹ᵁ B) (ι.app B r) m) =
        smZ (ι ⁻¹ᵁ A) (Z.presheaf.map (homOfLE (fun _ hz => h hz : ι ⁻¹ᵁ A ≤ ι ⁻¹ᵁ B)).op
          (ι.app B r))
          (LZ.presheaf.map (homOfLE (fun _ hz => h hz : ι ⁻¹ᵁ A ≤ ι ⁻¹ᵁ B)).op m) :=
        LZ.val.map_smul (homOfLE (fun _ hz => h hz : ι ⁻¹ᵁ A ≤ ι ⁻¹ᵁ B)).op (ι.app B r) m
      have h2 := congr_arg (fun φ => φ r) (ι.naturality (homOfLE h).op)
      change ι.app A ((XSch k).presheaf.map (homOfLE h).op r) =
        Z.presheaf.map (homOfLE (fun _ hz => h hz : ι ⁻¹ᵁ A ≤ ι ⁻¹ᵁ B)).op (ι.app B r) at h2
      rw [h2]; exact h1
    intro i j hij
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    have hij' : i < j := hij
    interval_cases i <;> interval_cases j <;> try omega
    · dsimp only [sf]; rw [map_zero, map_zero]
    · dsimp only [sf, ZU]; rw [map_zero]; symm
      refine (hsmul_res (inf_le_right : UChart k 0 ⊓ UChart k 2 ≤ _) tSec (eZ 2)).trans ?_
      refine (congr_arg (smZ (ι ⁻¹ᵁ (UChart k 0 ⊓ UChart k 2)) _) (heZ_trans 0 2)).trans ?_
      exact (hsmZ_mul _ _ _ _).trans
        (by rw [← map_mul, h02_zero]; exact hsmZ_zero (ZU 0 ⊓ ZU 2) _)
    · dsimp only [sf]; rw [map_zero]; symm
      have h03' : (1 : Γ(Z, ZU 0 ⊓ ZU 3)) = 0 := h03_one
      exact (hsmZ_one (ZU 0 ⊓ ZU 3) _).symm.trans (by rw [h03', hsmZ_zero])
    · dsimp only [sf, ZU]; rw [map_zero]; symm
      refine (hsmul_res (inf_le_right : UChart k 1 ⊓ UChart k 2 ≤ _) tSec (eZ 2)).trans ?_
      refine (congr_arg (smZ (ι ⁻¹ᵁ (UChart k 1 ⊓ UChart k 2)) _) (heZ_trans 1 2)).trans ?_
      exact (hsmZ_mul _ _ _ _).trans
        (by rw [← map_mul, h12_zero]; exact hsmZ_zero (ZU 1 ⊓ ZU 2) _)
    · dsimp only [sf]; rw [map_zero]; symm
      have h13' : (1 : Γ(Z, ZU 1 ⊓ ZU 3)) = 0 := h13_one
      exact (hsmZ_one (ZU 1 ⊓ ZU 3) _).symm.trans (by rw [h13', hsmZ_zero])
    · dsimp only [sf, ZU]
      refine (hsmul_res (inf_le_left : UChart k 2 ⊓ UChart k 3 ≤ _) tSec (eZ 2)).trans ?_
      exact (congr_arg (fun r => smZ (ι ⁻¹ᵁ (UChart k 2 ⊓ UChart k 3)) r _) h23_eq.symm).trans
        (heZ_trans 2 3).symm
  obtain ⟨σ, hσ⟩ := sheaf_fin_glue (toAbSheaf LZ) ZU ⊤ hZU_cov sf hsf_comp
  rw [← hLZ_eq]
  refine not_isZero_sheafCohomology_zero_of_ne_zero (M := LZ) σ fun hσ0 => ?_
  have heZ3_0 : eZ 3 = 0 := by
    have h3 := hσ 3; rw [hσ0] at h3; exact h3.symm.trans (map_zero _)
  let evS3 : SRing k →+* k := mkConeEv k (fun e => e 0 = 0 ∧ e 1 = 0 ∧ e 2 = 2 * e 3)
    ⟨rfl, rfl, rfl⟩ (fun h1 h2 => by
      simp only [Finsupp.coe_add, Pi.add_apply]; omega)
  have hevS3_s3 : evS3 (sGen k 3) = 1 := by
    have hok : mkExp 0 0 2 1 0 = 0 ∧ mkExp 0 0 2 1 1 = 0 ∧
        mkExp 0 0 2 1 2 = 2 * mkExp 0 0 2 1 3 := by
      obtain ⟨a0, a1, a2, a3⟩ := mkExp_apply 0 0 2 1; omega
    change (∑ e ∈ (MvPolynomial.monomial (mkExp 0 0 2 1) (1 : k)).support.filter
        (fun e => e 0 = 0 ∧ e 1 = 0 ∧ e 2 = 2 * e 3),
        MvPolynomial.coeff e (MvPolynomial.monomial (mkExp 0 0 2 1) (1 : k))) = 1
    rw [MvPolynomial.support_monomial, if_neg one_ne_zero, Finset.filter_singleton,
      if_pos hok, Finset.sum_singleton, MvPolynomial.coeff_monomial, if_pos rfl]
  let _ : Algebra (SRing k) k := RingHom.toAlgebra evS3
  let ev3 : HomogeneousLocalization.Away (𝒜 k) (sGen k 3) →+* k :=
    (IsLocalization.Away.lift (S := Localization.Away (sGen k 3)) (sGen k 3)
      (show IsUnit (evS3 (sGen k 3)) by rw [hevS3_s3]; exact isUnit_one)).comp
      (awayValHom (sGen k 3))
  have hev3_zero : ev3.comp (HomogeneousLocalization.fromZeroRingHom (𝒜 k)
      (Submonoid.powers (sGen k 3))) = evalOrigin k := by
    ext r
    have hmk : awayValHom (sGen k 3)
        (HomogeneousLocalization.fromZeroRingHom (𝒜 k) (Submonoid.powers (sGen k 3)) r) =
        algebraMap (SRing k) (Localization.Away (sGen k 3)) r.1 :=
      Localization.mk_one_eq_algebraMap r.1
    change IsLocalization.Away.lift (sGen k 3) (show IsUnit (evS3 (sGen k 3)) by rw [hevS3_s3]; exact isUnit_one) (awayValHom (sGen k 3)
      (HomogeneousLocalization.fromZeroRingHom (𝒜 k) (Submonoid.powers (sGen k 3)) r)) =
      MvPolynomial.coeff 0 r.1.1
    rw [hmk, IsLocalization.Away.lift_eq]
    dsimp only [evS3, mkConeEv, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    by_cases h0 : (0 : Fin 4 →₀ ℕ) ∈ r.1.1.support
    · rw [Finset.sum_eq_single 0]
      · intro e he hne; exfalso; apply hne
        rcases Finset.mem_filter.mp he with ⟨her, he0, he1, he2⟩
        have he3 := (mem_𝒜_zero_exp r her).2
        ext i; fin_cases i <;> simp [he0, he1, he2, he3]
      · intro hn; exact (hn (Finset.mem_filter.mpr ⟨h0, by simp⟩)).elim
    · rw [MvPolynomial.notMem_support_iff.mp h0]
      refine Finset.sum_eq_zero fun e he => ?_
      exfalso; apply h0
      rcases Finset.mem_filter.mp he with ⟨her, he0, he1, he2⟩
      have he3 := (mem_𝒜_zero_exp r her).2
      have : e = 0 := by ext i; fin_cases i <;> simp [he0, he1, he2, he3]
      rwa [← this]
  let pX : Spec (.of k) ⟶ XSch k :=
    Spec.map (CommRingCat.ofHom ev3) ≫ Proj.awayι (𝒜 k) (sGen k 3) (sGen_mem_𝒜 k 3) zero_lt_one
  let pY : Spec (.of k) ⟶ YSch k := Spec.map (CommRingCat.ofHom (evalOrigin k))
  have hpXY : pX ≫ fMor k = pY := by
    dsimp [pX, pY]
    rw [Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hev3_zero]
  let pt0 : Spec (.of k) := IsLocalRing.closedPoint k
  have hpY_pt : pY.base pt0 = s₀ := by
    apply PrimeSpectrum.ext; ext r
    have hbot : pt0.asIdeal = (⊥ : Ideal k) :=
      (Ideal.eq_bot_or_top pt0.asIdeal).resolve_right pt0.isPrime.ne_top
    change evalOrigin k r ∈ pt0.asIdeal ↔ evalOrigin k r = 0
    rw [hbot, Ideal.mem_bot]
  let P : Scheme.{u} := Spec ((Spec (.of k)).residueField pt0)
  let pZ : P ⟶ Z := pullback.lift
    ((Spec (.of k)).fromSpecResidueField pt0 ≫ pX)
    (Spec.map (pY.residueFieldMap pt0) ≫ Spec.map ((YSch k).residueFieldCongr hpY_pt.symm).hom)
    (by rw [Category.assoc, hpXY, Category.assoc,
          Scheme.residueFieldCongr_fromSpecResidueField,
          Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField])
  let qX : P ⟶ XSch k := pZ ≫ ι
  have hqX : qX = (Spec (.of k)).fromSpecResidueField pt0 ≫ pX := pullback.lift_fst _ _ _
  have hqU3 : qX ⁻¹ᵁ UChart k 3 = ⊤ := by
    ext w; simp only [Opens.coe_top, Set.mem_univ, iff_true]
    have hqw : qX w = pX (((Spec (.of k)).fromSpecResidueField pt0) w) := by rw [hqX]; rfl
    change qX w ∈ (Proj.basicOpen (𝒜 k) (sGen k 3) : Set (XSch k))
    rw [hqw, ← Proj.opensRange_awayι (𝒜 k) (sGen k 3) (sGen_mem_𝒜 k 3) zero_lt_one]
    exact ⟨(Spec.map (CommRingCat.ofHom ev3))
      (((Spec (.of k)).fromSpecResidueField pt0) w), rfl⟩
  have hqInf : ∀ W : (XSch k).Opens, qX ⁻¹ᵁ (W ⊓ UChart k 3) = qX ⁻¹ᵁ W := fun W => by
    change (qX ⁻¹ᵁ W) ⊓ (qX ⁻¹ᵁ UChart k 3) = qX ⁻¹ᵁ W; rw [hqU3, inf_top_eq]
  let NP : Z.Modules := (Scheme.Modules.pushforward pZ).obj (SheafOfModules.unit P.ringCatSheaf)
  let evFun : ∀ W : (XSch k).Opens, GluedSec (UChart k) (gij k) W → Γ(P, qX ⁻¹ᵁ W) :=
    fun W s => P.presheaf.map (eqToHom (hqInf W).symm).op (qX.app (W ⊓ UChart k 3) (s.1 3))
  have hevFun_add : ∀ (W : (XSch k).Opens) (a b : GluedSec (UChart k) (gij k) W),
      evFun W (a + b) = evFun W a + evFun W b := fun W a b => by
    dsimp only [evFun]
    change P.presheaf.map _ (qX.app _ (a.1 3 + b.1 3)) = _
    rw [map_add, map_add]
  have hevFun_smul : ∀ (W : (XSch k).Opens) (r : Γ(XSch k, W))
      (s : GluedSec (UChart k) (gij k) W),
      evFun W ((show (XSch k).ringCatSheaf.obj.obj (op W) from r) • s) =
        qX.app W r * evFun W s := fun W r s => by
    dsimp only [evFun]
    change P.presheaf.map _ (qX.app _ ((XSch k).presheaf.map _ r * s.1 3)) = _
    rw [map_mul, map_mul]; congr 1
    have hn := congr_arg (fun φ => φ r)
      (qX.naturality (homOfLE (inf_le_left : W ⊓ UChart k 3 ≤ W)).op)
    change qX.app _ ((XSch k).presheaf.map _ r) = P.presheaf.map _ (qX.app W r) at hn
    rw [hn, ← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp]
    refine (congr_arg (fun mor : qX ⁻¹ᵁ W ⟶ qX ⁻¹ᵁ W =>
      P.presheaf.map mor.op (qX.app W r))
      (Subsingleton.elim _ (𝟙 (qX ⁻¹ᵁ W)))).trans ?_
    rw [op_id, P.presheaf.map_id]; rfl
  have hevFun_nat : ∀ {W₁ W₂ : (XSch k).Opens} (h : W₁ ≤ W₂)
      (s : GluedSec (UChart k) (gij k) W₂),
      evFun W₁ (gluedRes (UChart k) (gij k) h s) =
        P.presheaf.map (homOfLE (fun _ hz => h hz : qX ⁻¹ᵁ W₁ ≤ qX ⁻¹ᵁ W₂)).op (evFun W₂ s) :=
    fun {W₁ W₂} h s => by
      dsimp only [evFun, gluedRes, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      have hn := congr_arg (fun φ => φ (s.1 3))
        (qX.naturality (homOfLE (inf_le_inf_right (UChart k 3) h)).op)
      change qX.app _ ((XSch k).presheaf.map _ (s.1 3)) =
        P.presheaf.map _ (qX.app _ (s.1 3)) at hn
      have hmap_comp : ∀ {A B C : P.Opens} (f : A ⟶ B) (g : B ⟶ C) (z : Γ(P, C)),
          P.presheaf.map f.op (P.presheaf.map g.op z) = P.presheaf.map (f ≫ g).op z :=
        fun f g z => by rw [op_comp, Functor.map_comp, CommRingCat.comp_apply]
      refine (congr_arg (P.presheaf.map (eqToHom (hqInf W₁).symm).op) hn).trans ?_
      refine (hmap_comp (eqToHom (hqInf W₁).symm)
        (homOfLE (fun _ hz => ⟨h hz.1, hz.2⟩ : qX ⁻¹ᵁ (W₁ ⊓ UChart k 3) ≤ qX ⁻¹ᵁ (W₂ ⊓ UChart k 3)))
        (qX.app (W₂ ⊓ UChart k 3) (s.1 3))).trans ?_
      refine Eq.trans ?_ (hmap_comp (homOfLE (fun _ hz => h hz : qX ⁻¹ᵁ W₁ ≤ qX ⁻¹ᵁ W₂))
        (eqToHom (hqInf W₂).symm) (qX.app (W₂ ⊓ UChart k 3) (s.1 3))).symm
      exact congr_arg (fun mor : qX ⁻¹ᵁ W₁ ⟶ qX ⁻¹ᵁ (W₂ ⊓ UChart k 3) =>
        P.presheaf.map mor.op (qX.app (W₂ ⊓ UChart k 3) (s.1 3))) (Subsingleton.elim _ _)
  let evMod : LBun k ⟶ (Scheme.Modules.pushforward ι).obj NP :=
    ⟨{ app := fun W =>
         letI : Module ((XSch k).ringCatSheaf.obj.obj W) (Γ(P, qX ⁻¹ᵁ W.unop)) :=
           Module.compHom _ (qX.app W.unop).hom
         ModuleCat.ofHom
           (X := (LBun k).val.obj W)
           (Y := ((Scheme.Modules.pushforward ι).obj NP).val.obj W)
           { toFun := fun s => evFun W.unop s
             map_add' := fun a b => hevFun_add W.unop a b
             map_smul' := fun r s => hevFun_smul W.unop r s }
       naturality := fun {W₂ W₁} f => ModuleCat.hom_ext (LinearMap.ext fun s =>
         (hevFun_nat (leOfHom f.unop) s).trans
           (congr_arg (fun mor : qX ⁻¹ᵁ W₁.unop ⟶ qX ⁻¹ᵁ W₂.unop =>
             P.presheaf.map mor.op (evFun W₂.unop s)) (Subsingleton.elim _ _))) }⟩
  obtain ⟨evZ, hfac⟩ := hη_univ NP evMod
  have hev_e3 : evZ.val.app (op (ZU 3)) (eZ 3) = evMod.val.app (op (UChart k 3)) (eSec 3) :=
    congr_arg (fun φ : LBun k ⟶ (Scheme.Modules.pushforward ι).obj NP =>
      φ.val.app (op (UChart k 3)) (eSec 3)) hfac
  have h0L : evZ.val.app (op (ZU 3)) (eZ 3) = 0 :=
    (congr_arg (evZ.val.app (op (ZU 3))) heZ3_0).trans (evZ.val.app (op (ZU 3))).hom.map_zero
  rw [h0L] at hev_e3
  have hone : evMod.val.app (op (UChart k 3)) (eSec 3) = (1 : Γ(P, qX ⁻¹ᵁ UChart k 3)) := by
    have hs3 : (eSec 3).1 3 = 1 := by
      change (XSch k).presheaf.map _ (gij k 3 3).val * (XSch k).presheaf.map _ 1 = 1
      rw [gij_diag, map_one, map_one, mul_one]
    change P.presheaf.map _ (qX.app _ ((eSec 3).1 3)) = 1
    rw [hs3, map_one, map_one]
  rw [hone] at hev_e3
  have : Nontrivial Γ(P, ⊤) :=
    (Scheme.ΓSpecIso ((Spec (.of k)).residueField pt0)).commRingCatIsoToRingEquiv.nontrivial
  have hnt3 : Nontrivial Γ(P, qX ⁻¹ᵁ UChart k 3) :=
    (P.presheaf.mapIso (eqToIso hqU3.symm).op).commRingCatIsoToRingEquiv.nontrivial
  rcases hnt3 with ⟨a, b, hab⟩
  have h10 : (1 : Γ(P, qX ⁻¹ᵁ UChart k 3)) = 0 := hev_e3.symm
  exact hab (by rw [← mul_one a, ← mul_one b, h10, mul_zero, mul_zero])

/-! ### Part E: All-degree vanishing `R^i f_* L = 0` via Cartan-Serre and Mayer-Vietoris -/

def MP0 (v : Fin 3 → ℤ) : Prop := 0 ≤ v 1 ∧ 0 ≤ v 2 ∧ -2 ≤ v 0 + v 1 + v 2
def MP1 (v : Fin 3 → ℤ) : Prop := 0 ≤ v 0 ∧ 0 ≤ v 2 ∧ -2 ≤ v 0 + v 1 + v 2
def MP2 (v : Fin 3 → ℤ) : Prop := 0 ≤ v 0 ∧ 0 ≤ v 1 ∧ -2 ≤ v 0 + v 1 + v 2
def MP3 (v : Fin 3 → ℤ) : Prop := 0 ≤ v 0 ∧ 0 ≤ v 1 ∧ v 2 ≤ -1
def MP01 (v : Fin 3 → ℤ) : Prop := 0 ≤ v 2 ∧ -2 ≤ v 0 + v 1 + v 2
def MP02 (v : Fin 3 → ℤ) : Prop := 0 ≤ v 1 ∧ -2 ≤ v 0 + v 1 + v 2
def MP12 (v : Fin 3 → ℤ) : Prop := 0 ≤ v 0 ∧ -2 ≤ v 0 + v 1 + v 2
def MP012 (v : Fin 3 → ℤ) : Prop := -2 ≤ v 0 + v 1 + v 2
def MP23 (v : Fin 3 → ℤ) : Prop := 0 ≤ v 0 ∧ 0 ≤ v 1
def MPW0 (v : Fin 3 → ℤ) : Prop := 0 ≤ v 0 ∧ 0 ≤ v 1 ∧ 0 ≤ v 2

def rClosed (P : (Fin 3 → ℤ) → Prop) : Prop :=
  ∀ {v w : Fin 3 → ℤ}, P v → 0 ≤ w 0 → 0 ≤ w 1 → w 2 = 0 → P (v + w)

lemma cone_shifts (v : Fin 3 → ℤ) :
    (conePred 1 0 0 1 (v - frameExp 0) ↔ MP0 v) ∧
    (conePred 0 1 0 1 (v - frameExp 1) ↔ MP1 v) ∧
    (conePred 0 0 1 1 (v - frameExp 2) ↔ MP2 v) ∧
    (conePred 0 0 2 1 (v - frameExp 3) ↔ MP3 v) ∧
    (conePred 1 1 0 2 (v - frameExp 0) ↔ MP01 v) ∧
    (conePred 1 0 1 2 (v - frameExp 0) ↔ MP02 v) ∧
    (conePred 0 1 1 2 (v - frameExp 1) ↔ MP12 v) ∧
    (conePred 1 1 2 4 (v - frameExp 0) ↔ MP012 v) ∧
    (conePred 0 0 3 2 (v - frameExp 2) ↔ MP23 v) := by
  have wnat : ∀ a : ℤ, ∃ n : ℕ, a ≤ n := fun a => ⟨a.natAbs, by omega⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [conePred, MP0, frameExp, Pi.sub_apply]
    refine ⟨fun ⟨n, h⟩ => by dsimp at h; omega, fun h => ?_⟩
    obtain ⟨n, hn⟩ := wnat (max (-(v 0 + 2)) (v 2)); exact ⟨n, by dsimp; omega⟩
  · simp only [conePred, MP1, frameExp, Pi.sub_apply]
    refine ⟨fun ⟨n, h⟩ => by dsimp at h; omega, fun h => ?_⟩
    obtain ⟨n, hn⟩ := wnat (max (-(v 1 + 2)) (v 2)); exact ⟨n, by dsimp; omega⟩
  · simp only [conePred, MP2, frameExp, Pi.sub_apply]
    refine ⟨fun ⟨n, h⟩ => by dsimp at h; omega, fun h => ?_⟩
    obtain ⟨n, hn⟩ := wnat (max (-(v 2 + 2)) (v 2 + 2)); exact ⟨n, by dsimp; omega⟩
  · simp only [conePred, MP3, frameExp, Pi.sub_apply]
    refine ⟨fun ⟨n, h⟩ => by dsimp at h; omega, fun h => ?_⟩
    obtain ⟨n, hn⟩ := wnat (-(v 2 + 1)); exact ⟨n, by dsimp; omega⟩
  · simp only [conePred, MP01, frameExp, Pi.sub_apply]
    refine ⟨fun ⟨n, h⟩ => by dsimp at h; omega, fun h => ?_⟩
    obtain ⟨n, hn⟩ := wnat (max (max (-(v 0 + 2)) (-v 1)) (v 2)); exact ⟨n, by dsimp; omega⟩
  · simp only [conePred, MP02, frameExp, Pi.sub_apply]
    refine ⟨fun ⟨n, h⟩ => by dsimp at h; omega, fun h => ?_⟩
    obtain ⟨n, hn⟩ := wnat (max (max (-(v 0 + 2)) (-v 2)) (v 2)); exact ⟨n, by dsimp; omega⟩
  · simp only [conePred, MP12, frameExp, Pi.sub_apply]
    refine ⟨fun ⟨n, h⟩ => by dsimp at h; omega, fun h => ?_⟩
    obtain ⟨n, hn⟩ := wnat (max (max (-(v 1 + 2)) (-v 2)) (v 2)); exact ⟨n, by dsimp; omega⟩
  · simp only [conePred, MP012, frameExp, Pi.sub_apply]
    refine ⟨fun ⟨n, h⟩ => by dsimp at h; omega, fun h => ?_⟩
    obtain ⟨n, hn⟩ := wnat (max (max (-(v 0 + 2)) (-v 1)) (max (-v 2) (v 2)))
    exact ⟨n, by dsimp; omega⟩
  · simp only [conePred, MP23, frameExp, Pi.sub_apply]
    refine ⟨fun ⟨n, h⟩ => by dsimp at h; omega, fun h => ?_⟩
    obtain ⟨n, hn⟩ := wnat (max (-(v 2 + 2)) (v 2 + 2)); exact ⟨n, by dsimp; omega⟩

def inLocMod {k : Type u} [Field k] (r : 𝒜 k 0) (P : (Fin 3 → ℤ) → Prop) (z : Frac4 k) : Prop :=
  ∃ (N : ℕ) (q : Laur3 k), (∀ v ∈ q.coeff.support, P v.toAdd) ∧
    p4ToFrac k (r.1.1 ^ N) * z = laurentToFrac k q

lemma mul_rpow_laur {k : Type u} [Field k] (r : 𝒜 k 0) {P : (Fin 3 → ℤ) → Prop}
    (hP : rClosed P) (K : ℕ) {q : Laur3 k} (hq : ∀ v ∈ q.coeff.support, P v.toAdd) :
    ∃ q' : Laur3 k, (∀ v ∈ q'.coeff.support, P v.toAdd) ∧
      p4ToFrac k (r.1.1 ^ K) * laurentToFrac k q = laurentToFrac k q' := by
  classical
  induction K with
  | zero => exact ⟨q, hq, by simp⟩
  | succ K ih =>
    obtain ⟨q₁, hq₁, heq₁⟩ := ih
    obtain ⟨qr, hqr, hreq⟩ := p4_zero_eq_laurent r
    refine ⟨qr * q₁, fun v hv => ?_, by rw [pow_succ', map_mul, mul_assoc, heq₁, hreq, ← map_mul]⟩
    have hsm : ∃ v₁ ∈ qr.coeff.support, ∃ v₂ ∈ q₁.coeff.support, v₁ * v₂ = v := by
      classical
      have hne := Finsupp.mem_support_iff.mp hv
      rw [MonoidAlgebra.mul_def] at hne
      have hne' : (qr.coeff.sum fun a₁ b₁ => q₁.coeff.sum fun a₂ b₂ =>
          Finsupp.single (a₁ * a₂) (b₁ * b₂)) v ≠ 0 := by
        have hce : ∀ (S : Finset (Multiplicative (Fin 3 → ℤ)))
            (F : Multiplicative (Fin 3 → ℤ) → Laur3 k),
            (∑ x ∈ S, F x).coeff = ∑ x ∈ S, (F x).coeff := fun S F => by
          induction S using Finset.induction_on with
          | empty => rfl
          | insert x T hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, ← ih]; rfl
        dsimp [Finsupp.sum] at hne ⊢
        rwa [hce, Finset.sum_congr rfl fun a₁ _ => hce _ _] at hne
      dsimp [Finsupp.sum] at hne'
      rw [Finsupp.finsetSum_apply] at hne'
      obtain ⟨v₁, hv₁, hne1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne'
      rw [Finsupp.finsetSum_apply] at hne1
      obtain ⟨v₂, hv₂, hne2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne1
      rw [Finsupp.single_apply] at hne2
      split_ifs at hne2 with heq
      · exact ⟨v₁, hv₁, v₂, hv₂, heq⟩
      · exact (hne2 rfl).elim
    obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := hsm
    obtain ⟨w0, w1, w2⟩ := hqr v₁ hv₁
    rw [toAdd_mul, add_comm]
    exact hP (hq₁ v₂ hv₂) w0 w1 w2

lemma bump_locMod {k : Type u} [Field k] (r : 𝒜 k 0) {P : (Fin 3 → ℤ) → Prop}
    (hP : rClosed P) {N N' : ℕ} (hNN : N ≤ N') {q : Laur3 k} (hq : ∀ v ∈ q.coeff.support, P v.toAdd)
    {z : Frac4 k} (hz : p4ToFrac k (r.1.1 ^ N) * z = laurentToFrac k q) :
    ∃ q' : Laur3 k, (∀ v ∈ q'.coeff.support, P v.toAdd) ∧
      p4ToFrac k (r.1.1 ^ N') * z = laurentToFrac k q' := by
  obtain ⟨q', hq', heq⟩ := mul_rpow_laur r hP (N' - N) hq
  exact ⟨q', hq', by rw [show N' = (N' - N) + N by omega, pow_add, map_mul, mul_assoc, hz, heq]⟩

noncomputable def laurShift {k : Type u} [Field k] (w : Fin 3 → ℤ) (q : Laur3 k) : Laur3 k :=
  q * MonoidAlgebra.single (Multiplicative.ofAdd w) 1

lemma laurentToFrac_shift {k : Type u} [Field k] (w : Fin 3 → ℤ) (q : Laur3 k) :
    laurentToFrac k (laurShift w q) =
      laurentToFrac k q * vecToFrac k (Multiplicative.ofAdd w) := by
  dsimp [laurShift]; rw [map_mul, laurentToFrac_single, map_one, map_one, one_mul]

lemma support_laurShift {k : Type u} [Field k] (w : Fin 3 → ℤ) (q : Laur3 k)
    {v : Multiplicative (Fin 3 → ℤ)} (hv : v ∈ (laurShift w q).coeff.support) :
    Multiplicative.ofAdd (v.toAdd - w) ∈ q.coeff.support := by
  classical
  have hne := Finsupp.mem_support_iff.mp hv
  dsimp [laurShift] at hne
  rw [MonoidAlgebra.mul_def] at hne
  dsimp [Finsupp.sum] at hne
  have hce : ∀ (S : Finset (Multiplicative (Fin 3 → ℤ)))
      (F : Multiplicative (Fin 3 → ℤ) → Laur3 k),
      (∑ x ∈ S, F x).coeff = ∑ x ∈ S, (F x).coeff := fun S F => by
    induction S using Finset.induction_on with
    | empty => rfl
    | insert x T hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, ← ih]; rfl
  rw [hce, Finset.sum_congr rfl fun a₁ _ => hce _ _, Finsupp.finsetSum_apply] at hne
  obtain ⟨v₁, hv₁, hne1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [Finsupp.finsetSum_apply] at hne1
  obtain ⟨v₂, hv₂, hne2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne1
  have hv₂' : v₂ = Multiplicative.ofAdd w :=
    Finset.mem_singleton.mp (Finsupp.support_single_subset hv₂)
  rw [hv₂', Finsupp.single_eq_same, mul_one] at hne2
  change Finsupp.single (v₁ * Multiplicative.ofAdd w) (q.coeff v₁) v ≠ 0 at hne2
  rw [Finsupp.single_apply] at hne2
  split_ifs at hne2 with heq
  · have hveq : v.toAdd = v₁.toAdd + w := by rw [← heq]; rfl
    rw [hveq, add_sub_cancel_right]; exact hv₁
  · exact (hne2 rfl).elim

noncomputable def secToFrac {k : Type u} [Field k] {r : 𝒜 k 0} (hr : r ≠ 0)
    {m h₀ h₁ h₂ d : ℕ} (h1 : h₂ ≤ 2 * d) (h2 : d ≤ h₀ + h₁ + h₂) (hd : 0 < d)
    (j : Fin 4) {W : (XSch k).Opens}
    (hW : W = Proj.basicOpen (𝒜 k) ((r : SRing k) ^ m * mkS k h₀ h₁ h₂ d h1 h2))
    (hWU : W ≤ UChart k j) :
    Γ(LBun k, W) →+ Frac4 k :=
  let rh : SRing k := (r : SRing k) ^ m * mkS k h₀ h₁ h₂ d h1 h2
  have hrh0 : rh ≠ 0 := mul_ne_zero (pow_ne_zero m fun h0 => hr (Subtype.ext h0))
    (mkS_ne_zero k h₀ h₁ h₂ d h1 h2)
  have hrh_deg : rh ∈ 𝒜 k d := by
    have hr0 : (r : SRing k) ^ m ∈ 𝒜 k 0 := by simpa using SetLike.pow_mem_graded m r.2
    simpa using SetLike.mul_mem_graded hr0 (mkS_mem_𝒜 k h₀ h₁ h₂ d h1 h2)
  let eW := chartToAway rh hrh_deg hd hW
  let tr := (gluedTrivSec (UChart k) (gij k) (gij_diag k) (gij_cocycle k) j W hWU).symm
  { toFun := fun s => vecToFrac k (Multiplicative.ofAdd (frameExp j)) * awayToFrac hrh0 (eW (tr s))
    map_zero' := by rw [map_zero, map_zero, map_zero, mul_zero]
    map_add' := fun _ _ => by rw [map_add, map_add, map_add, mul_add] }

lemma secToFrac_injective {k : Type u} [Field k] {r : 𝒜 k 0} (hr : r ≠ 0)
    {m h₀ h₁ h₂ d : ℕ} (h1 : h₂ ≤ 2 * d) (h2 : d ≤ h₀ + h₁ + h₂) (hd : 0 < d)
    (j : Fin 4) {W : (XSch k).Opens}
    (hW : W = Proj.basicOpen (𝒜 k) ((r : SRing k) ^ m * mkS k h₀ h₁ h₂ d h1 h2))
    (hWU : W ≤ UChart k j) :
    Function.Injective (secToFrac hr h1 h2 hd j hW hWU) := by
  rw [injective_iff_map_eq_zero]; intro s hs
  dsimp [secToFrac] at hs
  have h0 := (mul_eq_zero.mp hs).resolve_left (vecToFrac_ne_zero k _)
  have hrh_deg : (r : SRing k) ^ m * mkS k h₀ h₁ h₂ d h1 h2 ∈ 𝒜 k d := by
    have hr0 : (r : SRing k) ^ m ∈ 𝒜 k 0 := by simpa using SetLike.pow_mem_graded m r.2
    simpa using SetLike.mul_mem_graded hr0 (mkS_mem_𝒜 k h₀ h₁ h₂ d h1 h2)
  have h1' := awayToFrac_injective _ hrh_deg (h0.trans (map_zero _).symm)
  have h2' := (chartToAway _ hrh_deg hd hW).injective (h1'.trans (map_zero _).symm)
  exact (gluedTrivSec (UChart k) (gij k) (gij_diag k) (gij_cocycle k) j W hWU).symm.injective
    (h2'.trans (map_zero _).symm)

lemma secToFrac_range {k : Type u} [Field k] {r : 𝒜 k 0} (hr : r ≠ 0)
    {m h₀ h₁ h₂ d : ℕ} (hm : 0 < m) (h1 : h₂ ≤ 2 * d) (h2 : d ≤ h₀ + h₁ + h₂) (hd : 0 < d)
    (j : Fin 4) {W : (XSch k).Opens}
    (hW : W = Proj.basicOpen (𝒜 k) ((r : SRing k) ^ m * mkS k h₀ h₁ h₂ d h1 h2))
    (hWU : W ≤ UChart k j) {P : (Fin 3 → ℤ) → Prop}
    (hP : ∀ v, conePred h₀ h₁ h₂ d (v - frameExp j) ↔ P v) (z : Frac4 k) :
    (∃ s : Γ(LBun k, W), secToFrac hr h1 h2 hd j hW hWU s = z) ↔ inLocMod r P z := by
  have hrng := range_awayToFrac_twist hr hm h1 h2
    (vecToFrac k (Multiplicative.ofAdd (-frameExp j)) * z)
  have hej : vecToFrac k (Multiplicative.ofAdd (frameExp j)) *
      vecToFrac k (Multiplicative.ofAdd (-frameExp j)) = 1 := by
    rw [← vecToFrac_mul, ← ofAdd_add, add_neg_cancel, ofAdd_zero, vecToFrac_one]
  have hrh_deg : (r : SRing k) ^ m * mkS k h₀ h₁ h₂ d h1 h2 ∈ 𝒜 k d := by
    have hr0 : (r : SRing k) ^ m ∈ 𝒜 k 0 := by simpa using SetLike.pow_mem_graded m r.2
    simpa using SetLike.mul_mem_graded hr0 (mkS_mem_𝒜 k h₀ h₁ h₂ d h1 h2)
  constructor
  · rintro ⟨s, rfl⟩
    obtain ⟨N, q, hq, hzq⟩ := hrng.mp ⟨chartToAway _ hrh_deg hd hW
      ((gluedTrivSec (UChart k) (gij k) (gij_diag k) (gij_cocycle k) j W hWU).symm s), by
      have hej' : vecToFrac k (Multiplicative.ofAdd (-frameExp j)) *
          vecToFrac k (Multiplicative.ofAdd (frameExp j)) = 1 := by rw [mul_comm]; exact hej
      dsimp only [secToFrac, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [← mul_assoc, hej', one_mul]⟩
    refine ⟨N, laurShift (frameExp j) q, fun v hv =>
      (hP v.toAdd).mp (hq _ (support_laurShift (frameExp j) q hv)), ?_⟩
    have hej' : vecToFrac k (Multiplicative.ofAdd (-frameExp j)) *
        vecToFrac k (Multiplicative.ofAdd (frameExp j)) = 1 := by rw [mul_comm]; exact hej
    rw [laurentToFrac_shift, ← hzq]; dsimp only [secToFrac, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    have hrh0 : (r : SRing k) ^ m * mkS k h₀ h₁ h₂ d h1 h2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero m fun h0 => hr (Subtype.ext h0)) (mkS_ne_zero k _ _ _ _ h1 h2)
    set u0 : Frac4 k := awayToFrac hrh0 (chartToAway _ hrh_deg hd hW
      ((gluedTrivSec (UChart k) (gij k) (gij_diag k) (gij_cocycle k) j W hWU).symm s))
    set vj := vecToFrac k (Multiplicative.ofAdd (frameExp j))
    set vjn := vecToFrac k (Multiplicative.ofAdd (-frameExp j))
    symm
    calc p4ToFrac k (r.1.1 ^ N) * (vjn * (vj * u0)) * vj
        = (vjn * vj) * (p4ToFrac k (r.1.1 ^ N) * (vj * u0)) := by ring
      _ = p4ToFrac k (r.1.1 ^ N) * (vj * u0) := by rw [hej', one_mul]
  · rintro ⟨N, q, hq, hzq⟩
    obtain ⟨u, hu⟩ := hrng.mpr ⟨N, laurShift (-frameExp j) q, fun v hv => by
      have hm' := support_laurShift (-frameExp j) q hv
      rw [sub_neg_eq_add] at hm'
      simpa using (hP (v.toAdd + frameExp j)).mpr (hq _ hm'),
      by rw [laurentToFrac_shift, ← hzq]; ring⟩
    refine ⟨gluedTrivSec (UChart k) (gij k) (gij_diag k) (gij_cocycle k) j W hWU
      ((chartToAway _ hrh_deg hd hW).symm u), ?_⟩
    change vecToFrac k _ * awayToFrac _ (chartToAway _ hrh_deg hd hW
      ((gluedTrivSec _ _ _ _ j W hWU).symm (gluedTrivSec _ _ _ _ j W hWU _))) = z
    rw [AddEquiv.symm_apply_apply, RingEquiv.apply_symm_apply, hu, ← mul_assoc, hej, one_mul]

lemma secToFrac_res {k : Type u} [Field k] {r : 𝒜 k 0} (hr : r ≠ 0)
    {m₁ h₀ h₁ h₂ d₁ m₂ k₀ k₁ k₂ d₂ d' : ℕ}
    (a1 : h₂ ≤ 2 * d₁) (a2 : d₁ ≤ h₀ + h₁ + h₂) (hd₁ : 0 < d₁)
    (b1 : k₂ ≤ 2 * d₂) (b2 : d₂ ≤ k₀ + k₁ + k₂) (hd₂ : 0 < d₂)
    {g : SRing k} (hg : g ∈ 𝒜 k d')
    (hfg : (r : SRing k) ^ m₁ * mkS k h₀ h₁ h₂ d₁ a1 a2 =
      ((r : SRing k) ^ m₂ * mkS k k₀ k₁ k₂ d₂ b1 b2) * g)
    (j₁ j₂ : Fin 4) {W₁ W₂ : (XSch k).Opens}
    (hW₁ : W₁ = Proj.basicOpen (𝒜 k) ((r : SRing k) ^ m₁ * mkS k h₀ h₁ h₂ d₁ a1 a2))
    (hW₂ : W₂ = Proj.basicOpen (𝒜 k) ((r : SRing k) ^ m₂ * mkS k k₀ k₁ k₂ d₂ b1 b2))
    (hWU₁ : W₁ ≤ UChart k j₁) (hWU₂ : W₂ ≤ UChart k j₂) (hle : W₁ ≤ W₂)
    (s : Γ(LBun k, W₂)) :
    secToFrac hr a1 a2 hd₁ j₁ hW₁ hWU₁ ((LBun k).presheaf.map (homOfLE hle).op s) =
      secToFrac hr b1 b2 hd₂ j₂ hW₂ hWU₂ s := by
  have hrh_deg : (r : SRing k) ^ m₁ * mkS k h₀ h₁ h₂ d₁ a1 a2 ∈ 𝒜 k d₁ := by
    have hr0 : (r : SRing k) ^ m₁ ∈ 𝒜 k 0 := by simpa using SetLike.pow_mem_graded m₁ r.2
    simpa using SetLike.mul_mem_graded hr0 (mkS_mem_𝒜 k h₀ h₁ h₂ d₁ a1 a2)
  have hsame : secToFrac hr a1 a2 hd₁ j₂ hW₁ (hle.trans hWU₂)
      ((LBun k).presheaf.map (homOfLE hle).op s) = secToFrac hr b1 b2 hd₂ j₂ hW₂ hWU₂ s := by
    dsimp [secToFrac]; congr 1
    have htr : (gluedTrivSec (UChart k) (gij k) (gij_diag k) (gij_cocycle k)
          j₂ W₁ (hle.trans hWU₂)).symm ((LBun k).presheaf.map (homOfLE hle).op s) =
        (XSch k).presheaf.map (homOfLE hle).op
          ((gluedTrivSec (UChart k) (gij k) (gij_diag k) (gij_cocycle k) j₂ W₂ hWU₂).symm s) := by
      apply (gluedTrivSec (UChart k) (gij k) (gij_diag k) (gij_cocycle k)
        j₂ W₁ (hle.trans hWU₂)).injective
      rw [AddEquiv.apply_symm_apply,
        ← gluedTrivSec_nat (UChart k) (gij k) (gij_diag k) (gij_cocycle k) j₂ hle hWU₂,
        AddEquiv.apply_symm_apply]
    rw [htr]
    exact awayToFrac_chartToAway_res _ _ hrh_deg hd₁ _ hd₂ hg hfg hW₁ hW₂ hle _
  rw [← hsame]
  set t := (LBun k).presheaf.map (homOfLE hle).op s
  have hcomp := gluedTrivSec_change (UChart k) (gij k) (gij_diag k) (gij_cocycle k)
    j₁ j₂ hWU₁ (hle.trans hWU₂) t
  dsimp only [secToFrac, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [hcomp, map_mul, map_mul, ← mul_assoc]; congr 1
  let rh := (r : SRing k) ^ m₁ * mkS k h₀ h₁ h₂ d₁ a1 a2
  let rh3 := rh * (sGen k j₁ * sGen k j₂)
  have hrh30 : rh3 ≠ 0 := mul_ne_zero
    (mul_ne_zero (pow_ne_zero m₁ fun h0 => hr (Subtype.ext h0)) (mkS_ne_zero k _ _ _ _ a1 a2))
    (mul_ne_zero (sGen_ne_zero k j₁) (sGen_ne_zero k j₂))
  have hrh3_deg : rh3 ∈ 𝒜 k (d₁ + 2) := SetLike.mul_mem_graded hrh_deg
    (SetLike.mul_mem_graded (sGen_mem_𝒜 k j₁) (sGen_mem_𝒜 k j₂))
  have hW13 : W₁ = Proj.basicOpen (𝒜 k) rh3 := by
    dsimp only [rh3]; rw [Proj.basicOpen_mul, ← hW₁, Proj.basicOpen_mul]
    exact (inf_eq_left.mpr (le_inf hWU₁ (hle.trans hWU₂))).symm
  have hrh0 : rh ≠ 0 :=
    mul_ne_zero (pow_ne_zero m₁ fun h0 => hr (Subtype.ext h0)) (mkS_ne_zero k _ _ _ _ a1 a2)
  have hL := awayToFrac_chartToAway_res hrh30 hrh0 hrh3_deg (by omega) hrh_deg hd₁
    (SetLike.mul_mem_graded (sGen_mem_𝒜 k j₁) (sGen_mem_𝒜 k j₂)) rfl hW13 hW₁ le_rfl
    ((XSch k).presheaf.map (homOfLE (le_inf hWU₁ (hle.trans hWU₂))).op (gij k j₁ j₂).val)
  have hR := awayToFrac_chartToAway_res hrh30
    (mul_ne_zero (sGen_ne_zero k j₁) (sGen_ne_zero k j₂)) hrh3_deg (by omega)
    (SetLike.mul_mem_graded (sGen_mem_𝒜 k j₁) (sGen_mem_𝒜 k j₂)) (by omega)
    hrh_deg (mul_comm _ _) hW13 (Proj.basicOpen_mul _ _ _).symm
    (le_inf hWU₁ (hle.trans hWU₂)) (gij k j₁ j₂).val
  rw [rmap_comp] at hL
  rw [hL.symm.trans (hR.trans (awayToFrac_gij k j₁ j₂)), ← vecToFrac_mul, ← ofAdd_add,
    add_sub_cancel]

lemma affine_vanish_LBun {k : Type u} [Field k] {d : ℕ} (f : SRing k) (hf : f ∈ 𝒜 k d)
    (hd : 0 < d) {W : (XSch k).Opens} (hW : W = Proj.basicOpen (𝒜 k) f)
    (j : Fin 4) (hWU : W ≤ UChart k j) (n : ℕ) :
    IsZero (openH (toAbSheaf (LBun k)) W (n + 1)) :=
  isZero_openH_of_isAffineOpen_trivial
    (hW ▸ Proj.isAffineOpen_basicOpen (𝒜 k) f hf hd)
    (fun O hO => (gluedTrivSec (UChart k) (gij k) (gij_diag k) (gij_cocycle k) j O
      (hO.trans hWU)))
    (fun h₁₂ h₂ a => gluedTrivSec_nat (UChart k) (gij k) (gij_diag k) (gij_cocycle k) j
      h₁₂ (h₂.trans hWU) a) n

lemma higherDirectImage_W0_hi (k : Type u) [Field k] (r : 𝒜 k 0) (hr : r ≠ 0) :
    let Wr : (XSch k).Opens := fMor k ⁻¹ᵁ PrimeSpectrum.basicOpen r
    let V : Fin 4 → (XSch k).Opens := fun j => Wr ⊓ UChart k j
    ∀ n : ℕ, IsZero (openH (toAbSheaf (LBun k)) (V 0 ⊔ V 1 ⊔ V 2) (n + 1)) := by
  classical
· let Wr : (XSch k).Opens := (fMor k) ⁻¹ᵁ PrimeSpectrum.basicOpen r
  let V : Fin 4 → (XSch k).Opens := fun j => Wr ⊓ UChart k j
  have hrc01 : rClosed MP01 := fun h w0 w1 w2 => by dsimp [MP01, Pi.add_apply] at h ⊢; omega
  have hrc02 : rClosed MP02 := fun h w0 w1 w2 => by dsimp [MP02, Pi.add_apply] at h ⊢; omega
  have hrc12 : rClosed MP12 := fun h w0 w1 w2 => by dsimp [MP12, Pi.add_apply] at h ⊢; omega
  have hrdeg : ∀ m : ℕ, (r : SRing k) ^ m ∈ 𝒜 k 0 :=
    fun m => by simpa using SetLike.pow_mem_graded m r.2
  have hmk_deg : ∀ (m a b c d : ℕ) (h1 : c ≤ 2 * d) (h2 : d ≤ a + b + c),
      (r : SRing k) ^ m * mkS k a b c d h1 h2 ∈ 𝒜 k d := fun m a b c d h1 h2 => by
    simpa using SetLike.mul_mem_graded (hrdeg m) (mkS_mem_𝒜 k a b c d h1 h2)
  have hV0 : V 0 = Proj.basicOpen (𝒜 k)
      ((r : SRing k) ^ 1 * mkS k 1 0 0 1 (by omega) (by omega)) := by
    simpa [V, sGen] using fMor_preimage_basicOpen k r 0
  have hV1 : V 1 = Proj.basicOpen (𝒜 k)
      ((r : SRing k) ^ 1 * mkS k 0 1 0 1 (by omega) (by omega)) := by
    simpa [V, sGen] using fMor_preimage_basicOpen k r 1
  have hV2 : V 2 = Proj.basicOpen (𝒜 k)
      ((r : SRing k) ^ 1 * mkS k 0 0 1 1 (by omega) (by omega)) := by
    simpa [V, sGen] using fMor_preimage_basicOpen k r 2
  have hV3 : V 3 = Proj.basicOpen (𝒜 k)
      ((r : SRing k) ^ 1 * mkS k 0 0 2 1 (by omega) (by omega)) := by
    simpa [V, sGen] using fMor_preimage_basicOpen k r 3
  have hbo_mul : ∀ {m₁ a₁ b₁ c₁ d₁ m₂ a₂ b₂ c₂ d₂ m₃ a₃ b₃ c₃ d₃ : ℕ}
      {f1 : c₁ ≤ 2 * d₁} {f2 : d₁ ≤ a₁ + b₁ + c₁}
      {g1 : c₂ ≤ 2 * d₂} {g2 : d₂ ≤ a₂ + b₂ + c₂}
      {k1 : c₃ ≤ 2 * d₃} {k2 : d₃ ≤ a₃ + b₃ + c₃} {A B : (XSch k).Opens},
      A = Proj.basicOpen (𝒜 k) ((r : SRing k) ^ m₁ * mkS k a₁ b₁ c₁ d₁ f1 f2) →
      B = Proj.basicOpen (𝒜 k) ((r : SRing k) ^ m₂ * mkS k a₂ b₂ c₂ d₂ g1 g2) →
      m₁ + m₂ = m₃ → a₁ + a₂ = a₃ → b₁ + b₂ = b₃ → c₁ + c₂ = c₃ → d₁ + d₂ = d₃ →
      A ⊓ B = Proj.basicOpen (𝒜 k) ((r : SRing k) ^ m₃ * mkS k a₃ b₃ c₃ d₃ k1 k2) := by
    rintro m₁ a₁ b₁ c₁ d₁ m₂ a₂ b₂ c₂ d₂ _ _ _ _ _ f1 f2 g1 g2 k1 k2 A B
      hA hB rfl rfl rfl rfl rfl
    have hmul : ((r : SRing k) ^ m₁ * mkS k a₁ b₁ c₁ d₁ f1 f2) *
        ((r : SRing k) ^ m₂ * mkS k a₂ b₂ c₂ d₂ g1 g2) =
        (r : SRing k) ^ (m₁ + m₂) *
          mkS k (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) (d₁ + d₂) k1 k2 := by
      rw [pow_add, ← mkS_mul k a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ f1 f2 g1 g2]; ring
    rw [hA, hB, ← Proj.basicOpen_mul, hmul]
  have hV01 : V 0 ⊓ V 1 = Proj.basicOpen (𝒜 k)
      ((r : SRing k) ^ 2 * mkS k 1 1 0 2 (by omega) (by omega)) :=
    hbo_mul hV0 hV1 rfl rfl rfl rfl rfl
  have hV02 : V 0 ⊓ V 2 = Proj.basicOpen (𝒜 k)
      ((r : SRing k) ^ 2 * mkS k 1 0 1 2 (by omega) (by omega)) :=
    hbo_mul hV0 hV2 rfl rfl rfl rfl rfl
  have hV12 : V 1 ⊓ V 2 = Proj.basicOpen (𝒜 k)
      ((r : SRing k) ^ 2 * mkS k 0 1 1 2 (by omega) (by omega)) :=
    hbo_mul hV1 hV2 rfl rfl rfl rfl rfl
  have hV012 : V 0 ⊓ V 2 ⊓ (V 1 ⊓ V 2) = Proj.basicOpen (𝒜 k)
      ((r : SRing k) ^ 4 * mkS k 1 1 2 4 (by omega) (by omega)) :=
    hbo_mul hV02 hV12 rfl rfl rfl rfl rfl
  let φ01 := secToFrac hr (by omega) (by omega) (by omega) 0 hV01 (inf_le_left.trans inf_le_right)
  let φ02 := secToFrac hr (by omega) (by omega) (by omega) 0 hV02 (inf_le_left.trans inf_le_right)
  let φ12 := secToFrac hr (by omega) (by omega) (by omega) 1 hV12 (inf_le_left.trans inf_le_right)
  let φ012 := secToFrac hr (by omega) (by omega) (by omega) 0 hV012
    (inf_le_left.trans (inf_le_left.trans inf_le_right))
  have hmul_id : ∀ (m a b c d m₁ a₁ b₁ c₁ d₁ m₂ a₂ b₂ c₂ d₂ : ℕ)
      (k1 : c ≤ 2 * d) (k2 : d ≤ a + b + c)
      (f1 : c₁ ≤ 2 * d₁) (f2 : d₁ ≤ a₁ + b₁ + c₁)
      (g1 : c₂ ≤ 2 * d₂) (g2 : d₂ ≤ a₂ + b₂ + c₂),
      m = m₁ + m₂ → a = a₁ + a₂ → b = b₁ + b₂ → c = c₁ + c₂ → d = d₁ + d₂ →
      (r : SRing k) ^ m * mkS k a b c d k1 k2 =
      ((r : SRing k) ^ m₁ * mkS k a₁ b₁ c₁ d₁ f1 f2) *
        ((r : SRing k) ^ m₂ * mkS k a₂ b₂ c₂ d₂ g1 g2) := by
    rintro _ _ _ _ _ m₁ a₁ b₁ c₁ d₁ m₂ a₂ b₂ c₂ d₂ k1 k2 f1 f2 g1 g2 rfl rfl rfl rfl rfl
    rw [pow_add, ← mkS_mul (k := k) (h1 := f1) (h2 := f2) (g1 := g1) (g2 := g2)]; ring
  have hrpN : ∀ N : ℕ, p4ToFrac k (r.1.1 ^ N) ≠ 0 := fun N =>
    map_pow (p4ToFrac k) r.1.1 N ▸
      pow_ne_zero N (p4ToFrac_ne_zero fun h0 => hr (Subtype.ext (Subtype.ext h0)))
  let lfilt : ∀ (P : Multiplicative (Fin 3 → ℤ) → Prop) [DecidablePred P],
      Laur3 k → Laur3 k := fun P _ q => MonoidAlgebra.ofCoeff (Finsupp.filter P q.coeff)
  have lfilt_add : ∀ (P : Multiplicative (Fin 3 → ℤ) → Prop) [DecidablePred P] (q : Laur3 k),
      lfilt P q + lfilt (fun v => ¬ P v) q = q := fun P _ q => by
    change MonoidAlgebra.ofCoeff (Finsupp.filter P q.coeff +
      Finsupp.filter (fun v => ¬ P v) q.coeff) = q
    rw [Finsupp.filter_add_filter_not]
  have hci_W0 : ∀ w : (toAbSheaf (LBun k)).obj.obj (op (V 0 ⊓ V 1)),
      (∃ (a : (toAbSheaf (LBun k)).obj.obj (op (V 0 ⊓ V 2)))
         (b : (toAbSheaf (LBun k)).obj.obj (op (V 1 ⊓ V 2))),
        (toAbSheaf (LBun k)).obj.map (homOfLE (le_inf (inf_le_left.trans inf_le_left)
          (inf_le_right.trans inf_le_left))).op w =
        (toAbSheaf (LBun k)).obj.map (homOfLE inf_le_left).op a -
          (toAbSheaf (LBun k)).obj.map (homOfLE inf_le_right).op b) →
      ∃ (u : (toAbSheaf (LBun k)).obj.obj (op (V 0)))
        (v : (toAbSheaf (LBun k)).obj.obj (op (V 1))),
        w = (toAbSheaf (LBun k)).obj.map (homOfLE inf_le_left).op u -
          (toAbSheaf (LBun k)).obj.map (homOfLE inf_le_right).op v := by
        intro w ⟨a, b, hwab⟩
        have hz_eq : φ01 w = φ02 a - φ12 b := by
          have hle01 : V 0 ⊓ V 2 ⊓ (V 1 ⊓ V 2) ≤ V 0 ⊓ V 1 :=
            le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left)
          have hW : φ012 ((LBun k).presheaf.map (homOfLE hle01).op w) = φ01 w :=
            secToFrac_res hr _ _ (by omega) _ _ (by omega) (hmk_deg 2 0 0 2 2 (by omega) (by omega))
              (hmul_id _ _ _ _ _ 2 1 1 0 2 2 0 0 2 2 _ _ _ _ _ _ rfl rfl rfl rfl rfl)
              0 0 hV012 hV01 (inf_le_left.trans (inf_le_left.trans inf_le_right)) (inf_le_left.trans inf_le_right) hle01 w
          have hA : φ012 ((LBun k).presheaf.map (homOfLE inf_le_left).op a) = φ02 a :=
            secToFrac_res hr _ _ (by omega) _ _ (by omega) (hmk_deg 2 0 1 1 2 (by omega) (by omega))
              (hmul_id _ _ _ _ _ 2 1 0 1 2 2 0 1 1 2 _ _ _ _ _ _ rfl rfl rfl rfl rfl)
              0 0 hV012 hV02 (inf_le_left.trans (inf_le_left.trans inf_le_right)) (inf_le_left.trans inf_le_right) inf_le_left a
          have hB : φ012 ((LBun k).presheaf.map (homOfLE inf_le_right).op b) = φ12 b :=
            secToFrac_res hr _ _ (by omega) _ _ (by omega) (hmk_deg 2 1 0 1 2 (by omega) (by omega))
              (hmul_id _ _ _ _ _ 2 0 1 1 2 2 1 0 1 2 _ _ _ _ _ _ rfl rfl rfl rfl rfl)
              0 1 hV012 hV12 (inf_le_left.trans (inf_le_left.trans inf_le_right)) (inf_le_left.trans inf_le_right) inf_le_right b
          exact hW.symm.trans ((congr_arg φ012 hwab).trans
            ((map_sub φ012 _ _).trans (congr_arg₂ (· - ·) hA hB)))
        obtain ⟨Nw, qw, hqw, hzw⟩ := (secToFrac_range hr (by omega) _ _ (by omega) 0 hV01 (inf_le_left.trans inf_le_right)
          (fun v => (cone_shifts v).2.2.2.2.1) (φ01 w)).mp ⟨w, rfl⟩
        obtain ⟨Na, qa, hqa, hza⟩ := (secToFrac_range hr (by omega) _ _ (by omega) 0 hV02 (inf_le_left.trans inf_le_right)
          (fun v => (cone_shifts v).2.2.2.2.2.1) (φ02 a)).mp ⟨a, rfl⟩
        obtain ⟨Nb, qb, hqb, hzb⟩ := (secToFrac_range hr (by omega) _ _ (by omega) 1 hV12 (inf_le_left.trans inf_le_right)
          (fun v => (cone_shifts v).2.2.2.2.2.2.1) (φ12 b)).mp ⟨b, rfl⟩
        let N := max (max Nw Na) Nb
        obtain ⟨qw', hqw', hzw'⟩ :=
          bump_locMod r hrc01 ((le_max_left _ _).trans (le_max_left _ _)) hqw hzw
        obtain ⟨qa', hqa', hza'⟩ :=
          bump_locMod r hrc02 ((le_max_right _ _).trans (le_max_left _ _)) hqa hza
        obtain ⟨qb', hqb', hzb'⟩ := bump_locMod r hrc12 (le_max_right _ _) hqb hzb
        have hq_eq : qw' = qa' - qb' := laurentToFrac_injective k
          (by rw [map_sub, ← hzw', ← hza', ← hzb', hz_eq, mul_sub])
        let qu : Laur3 k := lfilt (fun v => 0 ≤ v.toAdd 1) qw'
        let qv : Laur3 k := -(lfilt (fun v => ¬ 0 ≤ v.toAdd 1) qw')
        have hqu : ∀ v ∈ qu.coeff.support, MP0 v.toAdd := fun v hv => by
          rw [Finsupp.support_filter, Finset.mem_filter] at hv; obtain ⟨hm, h1⟩ := hv
          exact ⟨h1, (hqw' v hm).1, (hqw' v hm).2⟩
        have hqv : ∀ v ∈ qv.coeff.support, MP1 v.toAdd := fun v hv => by
          change v ∈ (-(Finsupp.filter (fun v => ¬ 0 ≤ v.toAdd 1) qw'.coeff)).support at hv
          rw [Finsupp.support_neg] at hv
          rw [Finsupp.support_filter, Finset.mem_filter] at hv; obtain ⟨hm, hn1⟩ := hv
          have hne : (qa' - qb').coeff v ≠ 0 := Finsupp.mem_support_iff.mp (hq_eq ▸ hm)
          change (qa'.coeff - qb'.coeff) v ≠ 0 at hne
          rw [Finsupp.sub_apply,
            Finsupp.notMem_support_iff.mp (fun ha => hn1 (hqa' v ha).1),
            zero_sub, neg_ne_zero] at hne
          exact ⟨(hqb' v (Finsupp.mem_support_iff.mpr hne)).1, (hqw' v hm).1, (hqw' v hm).2⟩
        have hsplit : qu - qv = qw' := by
          dsimp [qu, qv]; rw [sub_neg_eq_add]; exact lfilt_add _ _
        obtain ⟨u, hu⟩ := (secToFrac_range hr (by omega) _ _ zero_lt_one 0 hV0 inf_le_right
          (fun v => (cone_shifts v).1) ((p4ToFrac k (r.1.1 ^ N))⁻¹ * laurentToFrac k qu)).mpr
          ⟨N, qu, hqu, mul_inv_cancel_left₀ (hrpN N) _⟩
        obtain ⟨v, hv⟩ := (secToFrac_range hr (by omega) _ _ zero_lt_one 1 hV1 inf_le_right
          (fun v => (cone_shifts v).2.1) ((p4ToFrac k (r.1.1 ^ N))⁻¹ * laurentToFrac k qv)).mpr
          ⟨N, qv, hqv, mul_inv_cancel_left₀ (hrpN N) _⟩
        refine ⟨u, v, (secToFrac_injective hr _ _ (by omega) 0 hV01
          (inf_le_left.trans inf_le_right)
          (?_ : φ01 ((LBun k).presheaf.map (homOfLE inf_le_left).op u -
            (LBun k).presheaf.map (homOfLE inf_le_right).op v) = φ01 w)).symm⟩
        rw [map_sub,
          secToFrac_res hr _ _ (by omega) _ _ (by omega) (hmk_deg 1 0 1 0 1 (by omega) (by omega))
            (hmul_id _ _ _ _ _ 1 1 0 0 1 1 0 1 0 1 _ _ _ _ _ _ rfl rfl rfl rfl rfl)
            0 0 hV01 hV0 (inf_le_left.trans inf_le_right) inf_le_right inf_le_left u,
          secToFrac_res hr _ _ (by omega) _ _ (by omega) (hmk_deg 1 1 0 0 1 (by omega) (by omega))
            (hmul_id _ _ _ _ _ 1 0 1 0 1 1 1 0 0 1 _ _ _ _ _ _ rfl rfl rfl rfl rfl)
            0 1 hV01 hV1 (inf_le_left.trans inf_le_right) inf_le_right inf_le_right v, hu, hv]
        apply mul_left_cancel₀ (hrpN N)
        rw [hzw', mul_sub, mul_inv_cancel_left₀ (hrpN N), mul_inv_cancel_left₀ (hrpN N),
          ← map_sub, hsplit]
  have hcs_W0 : ∀ w' : (toAbSheaf (LBun k)).obj.obj (op (V 0 ⊓ V 2 ⊓ (V 1 ⊓ V 2))),
      ∃ (w : (toAbSheaf (LBun k)).obj.obj (op (V 0 ⊓ V 1)))
        (a : (toAbSheaf (LBun k)).obj.obj (op (V 0 ⊓ V 2)))
        (b : (toAbSheaf (LBun k)).obj.obj (op (V 1 ⊓ V 2))),
        w' = (toAbSheaf (LBun k)).obj.map (homOfLE (le_inf (inf_le_left.trans inf_le_left)
              (inf_le_right.trans inf_le_left))).op w +
            (toAbSheaf (LBun k)).obj.map (homOfLE inf_le_left).op a -
            (toAbSheaf (LBun k)).obj.map (homOfLE inf_le_right).op b := fun w' => by
        obtain ⟨N, q, hq, hz⟩ := (secToFrac_range hr (by omega) _ _ (by omega) 0 hV012 (inf_le_left.trans (inf_le_left.trans inf_le_right))
          (fun v => (cone_shifts v).2.2.2.2.2.2.2.1) (φ012 w')).mp ⟨w', rfl⟩
        let qa : Laur3 k := lfilt (fun v => 0 ≤ v.toAdd 1) q
        let qrem : Laur3 k := lfilt (fun v => ¬ 0 ≤ v.toAdd 1) q
        let qb : Laur3 k := -(lfilt (fun v => 0 ≤ v.toAdd 0) qrem)
        let qw : Laur3 k := lfilt (fun v => ¬ 0 ≤ v.toAdd 0) qrem
        have hqa : ∀ v ∈ qa.coeff.support, MP02 v.toAdd := fun v hv => by
          rw [Finsupp.support_filter, Finset.mem_filter] at hv; exact ⟨hv.2, hq v hv.1⟩
        have hqb : ∀ v ∈ qb.coeff.support, MP12 v.toAdd := fun v hv => by
          change v ∈ (-(Finsupp.filter (fun v => 0 ≤ v.toAdd 0) qrem.coeff)).support at hv
          rw [Finsupp.support_neg, Finsupp.support_filter, Finset.mem_filter] at hv
          have hm' := hv.1; rw [Finsupp.support_filter, Finset.mem_filter] at hm'
          exact ⟨hv.2, hq v hm'.1⟩
        have hqw : ∀ v ∈ qw.coeff.support, MP01 v.toAdd := fun v hv => by
          rw [Finsupp.support_filter, Finset.mem_filter] at hv
          have hm' := hv.1; rw [Finsupp.support_filter, Finset.mem_filter] at hm'
          obtain ⟨hm, hn1⟩ := hm'; have hn0 := hv.2
          have hge := hq v hm; dsimp [MP012] at hge; exact ⟨by omega, hge⟩
        have hsplit : qw + qa - qb = q := by
          dsimp [qw, qb, qa, qrem]; rw [sub_neg_eq_add]
          calc _ = qa + (lfilt (fun v => 0 ≤ v.toAdd 0) qrem +
                    lfilt (fun v => ¬ 0 ≤ v.toAdd 0) qrem) := by abel
            _ = qa + qrem := by rw [lfilt_add]
            _ = q := lfilt_add _ _
        obtain ⟨w, hw⟩ := (secToFrac_range hr (by omega) _ _ (by omega) 0 hV01 (inf_le_left.trans inf_le_right)
          (fun v => (cone_shifts v).2.2.2.2.1)
          ((p4ToFrac k (r.1.1 ^ N))⁻¹ * laurentToFrac k qw)).mpr
          ⟨N, qw, hqw, mul_inv_cancel_left₀ (hrpN N) _⟩
        obtain ⟨a, ha⟩ := (secToFrac_range hr (by omega) _ _ (by omega) 0 hV02 (inf_le_left.trans inf_le_right)
          (fun v => (cone_shifts v).2.2.2.2.2.1)
          ((p4ToFrac k (r.1.1 ^ N))⁻¹ * laurentToFrac k qa)).mpr
          ⟨N, qa, hqa, mul_inv_cancel_left₀ (hrpN N) _⟩
        obtain ⟨b, hb⟩ := (secToFrac_range hr (by omega) _ _ (by omega) 1 hV12 (inf_le_left.trans inf_le_right)
          (fun v => (cone_shifts v).2.2.2.2.2.2.1)
          ((p4ToFrac k (r.1.1 ^ N))⁻¹ * laurentToFrac k qb)).mpr
          ⟨N, qb, hqb, mul_inv_cancel_left₀ (hrpN N) _⟩
        refine ⟨w, a, b, (secToFrac_injective hr _ _ (by omega) 0 hV012
          (inf_le_left.trans (inf_le_left.trans inf_le_right))
          (?_ : φ012 ((LBun k).presheaf.map (homOfLE (le_inf (inf_le_left.trans inf_le_left)
              (inf_le_right.trans inf_le_left))).op w +
            (LBun k).presheaf.map (homOfLE inf_le_left).op a -
            (LBun k).presheaf.map (homOfLE inf_le_right).op b) = φ012 w')).symm⟩
        rw [map_sub, map_add,
          secToFrac_res hr _ _ (by omega) _ _ (by omega) (hmk_deg 2 0 0 2 2 (by omega) (by omega))
            (hmul_id _ _ _ _ _ 2 1 1 0 2 2 0 0 2 2 _ _ _ _ _ _ rfl rfl rfl rfl rfl)
            0 0 hV012 hV01 (inf_le_left.trans (inf_le_left.trans inf_le_right))
              (inf_le_left.trans inf_le_right)
              (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left)) w,
          secToFrac_res hr _ _ (by omega) _ _ (by omega) (hmk_deg 2 0 1 1 2 (by omega) (by omega))
            (hmul_id _ _ _ _ _ 2 1 0 1 2 2 0 1 1 2 _ _ _ _ _ _ rfl rfl rfl rfl rfl)
            0 0 hV012 hV02 (inf_le_left.trans (inf_le_left.trans inf_le_right))
              (inf_le_left.trans inf_le_right) inf_le_left a,
          secToFrac_res hr _ _ (by omega) _ _ (by omega) (hmk_deg 2 1 0 1 2 (by omega) (by omega))
            (hmul_id _ _ _ _ _ 2 0 1 1 2 2 1 0 1 2 _ _ _ _ _ _ rfl rfl rfl rfl rfl)
            0 1 hV012 hV12 (inf_le_left.trans (inf_le_left.trans inf_le_right))
              (inf_le_left.trans inf_le_right) inf_le_right b, hw, ha, hb]
        apply mul_left_cancel₀ (hrpN N)
        rw [hz, mul_sub, mul_add, mul_inv_cancel_left₀ (hrpN N), mul_inv_cancel_left₀ (hrpN N),
          mul_inv_cancel_left₀ (hrpN N), ← map_add, ← map_sub, hsplit]
  let W0 : (XSch k).Opens := V 0 ⊔ V 1 ⊔ V 2
  have hW0_hi : ∀ n : ℕ, IsZero (openH (toAbSheaf (LBun k)) W0 (n + 1)) :=
    mv_three_open_isZero_succ (toAbSheaf (LBun k)) (V 0) (V 1) (V 2)
      (affine_vanish_LBun _ (hmk_deg 1 1 0 0 1 (by omega) (by omega)) zero_lt_one hV0 0 inf_le_right)
      (affine_vanish_LBun _ (hmk_deg 1 0 1 0 1 (by omega) (by omega)) zero_lt_one hV1 1 inf_le_right)
      (affine_vanish_LBun _ (hmk_deg 1 0 0 1 1 (by omega) (by omega)) zero_lt_one hV2 2 inf_le_right)
      (affine_vanish_LBun _ (hmk_deg 2 1 1 0 2 (by omega) (by omega)) (by omega) hV01 0 (inf_le_left.trans inf_le_right))
      (affine_vanish_LBun _ (hmk_deg 2 1 0 1 2 (by omega) (by omega)) (by omega) hV02 0 (inf_le_left.trans inf_le_right))
      (affine_vanish_LBun _ (hmk_deg 2 0 1 1 2 (by omega) (by omega)) (by omega) hV12 1 (inf_le_left.trans inf_le_right))
      (affine_vanish_LBun _ (hmk_deg 4 1 1 2 4 (by omega) (by omega)) (by omega) hV012 0
        (inf_le_left.trans (inf_le_left.trans inf_le_right)))
      (fun s02 s12 heq => by
        have hz_eq : φ02 s02 = φ12 s12 := by
          have hL : φ012 ((LBun k).presheaf.map (homOfLE inf_le_left).op s02) = φ02 s02 :=
            secToFrac_res hr _ _ (by omega) _ _ (by omega) (hmk_deg 2 0 1 1 2 (by omega) (by omega))
              (hmul_id _ _ _ _ _ 2 1 0 1 2 2 0 1 1 2 _ _ _ _ _ _ rfl rfl rfl rfl rfl)
              0 0 hV012 hV02 (inf_le_left.trans (inf_le_left.trans inf_le_right)) (inf_le_left.trans inf_le_right) inf_le_left s02
          have hR : φ012 ((LBun k).presheaf.map (homOfLE inf_le_right).op s12) = φ12 s12 :=
            secToFrac_res hr _ _ (by omega) _ _ (by omega) (hmk_deg 2 1 0 1 2 (by omega) (by omega))
              (hmul_id _ _ _ _ _ 2 0 1 1 2 2 1 0 1 2 _ _ _ _ _ _ rfl rfl rfl rfl rfl)
              0 1 hV012 hV12 (inf_le_left.trans (inf_le_left.trans inf_le_right)) (inf_le_left.trans inf_le_right) inf_le_right s12
          exact hL.symm.trans ((congr_arg φ012 heq).trans hR)
        obtain ⟨N₁, q₁, hq₁, hz₁⟩ := (secToFrac_range hr (by omega) _ _ (by omega) 0 hV02 (inf_le_left.trans inf_le_right)
          (fun v => (cone_shifts v).2.2.2.2.2.1) (φ02 s02)).mp ⟨s02, rfl⟩
        obtain ⟨N₂, q₂, hq₂, hz₂⟩ := (secToFrac_range hr (by omega) _ _ (by omega) 1 hV12 (inf_le_left.trans inf_le_right)
          (fun v => (cone_shifts v).2.2.2.2.2.2.1) (φ12 s12)).mp ⟨s12, rfl⟩
        obtain ⟨q₁', hq₁', hz₁'⟩ := bump_locMod r hrc02 (le_max_left N₁ N₂) hq₁ hz₁
        obtain ⟨q₂', hq₂', hz₂'⟩ := bump_locMod r hrc12 (le_max_right N₁ N₂) hq₂ (hz_eq ▸ hz₂)
        have hqeq : q₁' = q₂' := laurentToFrac_injective k (hz₁'.symm.trans hz₂')
        obtain ⟨s2, hs2⟩ := (secToFrac_range hr (by omega) _ _ zero_lt_one 2 hV2 inf_le_right
          (fun v => (cone_shifts v).2.2.1) (φ02 s02)).mpr
          ⟨max N₁ N₂, q₁', fun v hv => ⟨(hq₂' v (hqeq ▸ hv)).1, (hq₁' v hv).1, (hq₁' v hv).2⟩, hz₁'⟩
        exact ⟨s2,
          secToFrac_injective hr _ _ (by omega) 0 hV02 (inf_le_left.trans inf_le_right)
            ((secToFrac_res hr _ _ (by omega) _ _ (by omega) (hmk_deg 1 1 0 0 1 (by omega) (by omega))
              (hmul_id _ _ _ _ _ 1 0 0 1 1 1 1 0 0 1 _ _ _ _ _ _ rfl rfl rfl rfl rfl)
              0 2 hV02 hV2 (inf_le_left.trans inf_le_right) inf_le_right inf_le_right s2).trans hs2),
          secToFrac_injective hr _ _ (by omega) 1 hV12 (inf_le_left.trans inf_le_right)
            ((secToFrac_res hr _ _ (by omega) _ _ (by omega) (hmk_deg 1 0 1 0 1 (by omega) (by omega))
              (hmul_id _ _ _ _ _ 1 0 0 1 1 1 0 1 0 1 _ _ _ _ _ _ rfl rfl rfl rfl rfl)
              1 2 hV12 hV2 (inf_le_left.trans inf_le_right) inf_le_right inf_le_right s2).trans (hs2.trans hz_eq))⟩)
      hci_W0
      hcs_W0
  exact hW0_hi

lemma sheaf_glue_three {T : Type u} [TopologicalSpace T] (F : AbSh T)
    (A₀ A₁ A₂ : Opens T)
    (u₀ : F.obj.obj (op A₀)) (u₁ : F.obj.obj (op A₁)) (u₂ : F.obj.obj (op A₂))
    (h01 : F.obj.map (homOfLE inf_le_left).op u₀ = F.obj.map (homOfLE inf_le_right).op u₁)
    (h02 : F.obj.map (homOfLE inf_le_left).op u₀ = F.obj.map (homOfLE inf_le_right).op u₂)
    (h12 : F.obj.map (homOfLE inf_le_left).op u₁ = F.obj.map (homOfLE inf_le_right).op u₂) :
    ∃ su : F.obj.obj (op (A₀ ⊔ A₁ ⊔ A₂)),
      F.obj.map (homOfLE le_sup_right).op su = u₂ := by
  have rc : ∀ {P Q R : Opens T} (h₁ : P ≤ Q) (h₂ : Q ≤ R) (z : F.obj.obj (op R)),
      F.obj.map (homOfLE h₁).op (F.obj.map (homOfLE h₂).op z) =
        F.obj.map (homOfLE (h₁.trans h₂)).op z := fun h₁ h₂ z => by
    rw [← AddCommGrpCat.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]
  obtain ⟨u01, hL, hR⟩ := (sheaf_binary_exact F A₀ A₁).2 u₀ u₁ h01
  have h012 : F.obj.map (homOfLE (inf_le_left : (A₀ ⊔ A₁) ⊓ A₂ ≤ A₀ ⊔ A₁)).op u01 =
      F.obj.map (homOfLE (inf_le_right : (A₀ ⊔ A₁) ⊓ A₂ ≤ A₂)).op u₂ := by
    have heq : (A₀ ⊔ A₁) ⊓ A₂ = A₀ ⊓ A₂ ⊔ A₁ ⊓ A₂ := inf_sup_right A₀ A₁ A₂
    let d := F.obj.map (homOfLE (inf_le_left : (A₀ ⊔ A₁) ⊓ A₂ ≤ A₀ ⊔ A₁)).op u01 -
      F.obj.map (homOfLE (inf_le_right : (A₀ ⊔ A₁) ⊓ A₂ ≤ A₂)).op u₂
    have hre : ∀ {P Q R : Opens T} (h₁ : P ≤ Q) (h₂ : R = Q) (z : F.obj.obj (op R)),
        F.obj.map (homOfLE h₁).op (F.obj.map (eqToHom h₂.symm).op z) =
          F.obj.map (homOfLE (by cases h₂; exact h₁)).op z := fun h₁ h₂ z => by
      cases h₂; rw [eqToHom_refl, op_id, F.obj.map_id]; rfl
    have hd0 : F.obj.map (eqToHom heq.symm).op d = 0 :=
      (sheaf_binary_exact F (A₀ ⊓ A₂) (A₁ ⊓ A₂)).1 _
        (by rw [hre _ heq]; dsimp only [d]; rw [map_sub, rc, rc, ← h02, ← hL, rc, sub_self])
        (by rw [hre _ heq]; dsimp only [d]; rw [map_sub, rc, rc, ← h12, ← hR, rc, sub_self])
    have hd1 := congr_arg (F.obj.map (eqToHom heq).op) hd0
    rw [map_zero, ← AddCommGrpCat.comp_apply, ← Functor.map_comp, ← op_comp,
      eqToHom_trans, eqToHom_refl, op_id, F.obj.map_id, AddCommGrpCat.id_apply] at hd1
    exact eq_of_sub_eq_zero hd1
  obtain ⟨su, _, hsu2⟩ := (sheaf_binary_exact F (A₀ ⊔ A₁) A₂).2 u01 u₂ h012
  exact ⟨su, hsu2⟩

lemma higherDirectImage_W0_sec (k : Type u) [Field k] (r : 𝒜 k 0) (hr : r ≠ 0)
    (N : ℕ) (qu : Laur3 k) (hqu : ∀ v ∈ qu.coeff.support, MPW0 v.toAdd) :
    let Wr : (XSch k).Opens := fMor k ⁻¹ᵁ PrimeSpectrum.basicOpen r
    let V : Fin 4 → (XSch k).Opens := fun j => Wr ⊓ UChart k j
    ∀ (hV2 : V 2 = Proj.basicOpen (𝒜 k) ((r : SRing k) ^ 1 * mkS k 0 0 1 1 (by omega) (by omega))),
    ∃ (u2 : Γ(LBun k, V 2)) (su : (toAbSheaf (LBun k)).obj.obj (op (V 0 ⊔ V 1 ⊔ V 2))),
      secToFrac hr (show 1 ≤ 2 * 1 by omega) (show 1 ≤ 0 + 0 + 1 by omega) zero_lt_one 2
        hV2 inf_le_right u2 =
        (p4ToFrac k (r.1.1 ^ N))⁻¹ * laurentToFrac k qu ∧
      (toAbSheaf (LBun k)).obj.map (homOfLE le_sup_right).op su = u2 := by
  classical
  intro Wr V hV2_in
  have hmk_deg : ∀ (m a b c d : ℕ) (h1 : c ≤ 2 * d) (h2 : d ≤ a + b + c),
      (r : SRing k) ^ m * mkS k a b c d h1 h2 ∈ 𝒜 k d := fun m a b c d h1 h2 => by
    have hr0 : (r : SRing k) ^ m ∈ 𝒜 k 0 := by simpa using SetLike.pow_mem_graded m r.2
    simpa using SetLike.mul_mem_graded hr0 (mkS_mem_𝒜 k a b c d h1 h2)
  have hmul_id : ∀ (m a b c d m₁ a₁ b₁ c₁ d₁ m₂ a₂ b₂ c₂ d₂ : ℕ)
      (k1 : c ≤ 2 * d) (k2 : d ≤ a + b + c)
      (f1 : c₁ ≤ 2 * d₁) (f2 : d₁ ≤ a₁ + b₁ + c₁)
      (g1 : c₂ ≤ 2 * d₂) (g2 : d₂ ≤ a₂ + b₂ + c₂),
      m = m₁ + m₂ → a = a₁ + a₂ → b = b₁ + b₂ → c = c₁ + c₂ → d = d₁ + d₂ →
      (r : SRing k) ^ m * mkS k a b c d k1 k2 =
        ((r : SRing k) ^ m₁ * mkS k a₁ b₁ c₁ d₁ f1 f2) *
          ((r : SRing k) ^ m₂ * mkS k a₂ b₂ c₂ d₂ g1 g2) := by
    rintro _ _ _ _ _ m₁ a₁ b₁ c₁ d₁ m₂ a₂ b₂ c₂ d₂ k1 k2 f1 f2 g1 g2 rfl rfl rfl rfl rfl
    rw [mul_mul_mul_comm, ← pow_add, mkS_mul]
  have hV0 : V 0 = Proj.basicOpen (𝒜 k) ((r : SRing k) ^ 1 * mkS k 1 0 0 1 (by omega) (by omega)) :=
    by
    simpa [V, sGen] using fMor_preimage_basicOpen k r 0
  have hV1 : V 1 = Proj.basicOpen (𝒜 k) ((r : SRing k) ^ 1 * mkS k 0 1 0 1 (by omega) (by omega)) :=
    by
    simpa [V, sGen] using fMor_preimage_basicOpen k r 1
  have hV2 : V 2 = Proj.basicOpen (𝒜 k) ((r : SRing k) ^ 1 * mkS k 0 0 1 1 (by omega) (by omega)) := hV2_in
  have hV01 : V 0 ⊓ V 1 = Proj.basicOpen (𝒜 k)
      ((r : SRing k) ^ 2 * mkS k 1 1 0 2 (by omega) (by omega)) := by
    rw [hV0, hV1, ← Proj.basicOpen_mul,
      ← hmul_id 2 1 1 0 2 1 1 0 0 1 1 0 1 0 1 _ _ _ _ _ _ rfl rfl rfl rfl rfl]
  have hV02 : V 0 ⊓ V 2 = Proj.basicOpen (𝒜 k)
      ((r : SRing k) ^ 2 * mkS k 1 0 1 2 (by omega) (by omega)) := by
    rw [hV0, hV2, ← Proj.basicOpen_mul,
      ← hmul_id 2 1 0 1 2 1 1 0 0 1 1 0 0 1 1 _ _ _ _ _ _ rfl rfl rfl rfl rfl]
  have hV12 : V 1 ⊓ V 2 = Proj.basicOpen (𝒜 k)
      ((r : SRing k) ^ 2 * mkS k 0 1 1 2 (by omega) (by omega)) := by
    rw [hV1, hV2, ← Proj.basicOpen_mul,
      ← hmul_id 2 0 1 1 2 1 0 1 0 1 1 0 0 1 1 _ _ _ _ _ _ rfl rfl rfl rfl rfl]
  let zu : Frac4 k := (p4ToFrac k (r.1.1 ^ N))⁻¹ * laurentToFrac k qu
  have hrpN : p4ToFrac k (r.1.1 ^ N) ≠ 0 :=
    p4ToFrac_ne_zero (pow_ne_zero N fun h0 => hr (Subtype.ext (Subtype.ext h0)))
  have hzu : p4ToFrac k (r.1.1 ^ N) * zu = laurentToFrac k qu :=
    mul_inv_cancel_left₀ hrpN _
  obtain ⟨u0, hu0⟩ := (secToFrac_range hr (by omega) _ _ zero_lt_one 0 hV0 inf_le_right
    (fun v => (cone_shifts v).1) zu).mpr
    ⟨N, qu, fun v hv => ⟨(hqu v hv).2.1, (hqu v hv).2.2, by obtain ⟨_, _, _⟩ := hqu v hv; omega⟩, hzu⟩
  obtain ⟨u1, hu1⟩ := (secToFrac_range hr (by omega) _ _ zero_lt_one 1 hV1 inf_le_right
    (fun v => (cone_shifts v).2.1) zu).mpr
    ⟨N, qu, fun v hv => ⟨(hqu v hv).1, (hqu v hv).2.2, by obtain ⟨_, _, _⟩ := hqu v hv; omega⟩, hzu⟩
  obtain ⟨u2, hu2⟩ := (secToFrac_range hr (by omega) _ _ zero_lt_one 2 hV2 inf_le_right
    (fun v => (cone_shifts v).2.2.1) zu).mpr
    ⟨N, qu, fun v hv => ⟨(hqu v hv).1, (hqu v hv).2.1, by obtain ⟨_, _, _⟩ := hqu v hv; omega⟩, hzu⟩
  have h01 : (toAbSheaf (LBun k)).obj.map (homOfLE inf_le_left).op u0 =
      (toAbSheaf (LBun k)).obj.map (homOfLE inf_le_right).op u1 :=
    secToFrac_injective hr _ _ (by omega) 0 hV01 (inf_le_left.trans inf_le_right)
      ((secToFrac_res hr _ _ (by omega) _ _ (by omega) (hmk_deg 1 0 1 0 1 (by omega) (by omega))
        (hmul_id _ _ _ _ _ 1 1 0 0 1 1 0 1 0 1 _ _ _ _ _ _ rfl rfl rfl rfl rfl)
        0 0 hV01 hV0 (inf_le_left.trans inf_le_right) inf_le_right inf_le_left u0).trans
        (hu0.trans (hu1.symm.trans
          (secToFrac_res hr _ _ (by omega) _ _ (by omega) (hmk_deg 1 1 0 0 1 (by omega) (by omega))
            (hmul_id _ _ _ _ _ 1 0 1 0 1 1 1 0 0 1 _ _ _ _ _ _ rfl rfl rfl rfl rfl)
            0 1 hV01 hV1 (inf_le_left.trans inf_le_right) inf_le_right inf_le_right u1).symm)))
  have h02 : (toAbSheaf (LBun k)).obj.map (homOfLE inf_le_left).op u0 =
      (toAbSheaf (LBun k)).obj.map (homOfLE inf_le_right).op u2 :=
    secToFrac_injective hr _ _ (by omega) 0 hV02 (inf_le_left.trans inf_le_right)
      ((secToFrac_res hr _ _ (by omega) _ _ (by omega) (hmk_deg 1 0 0 1 1 (by omega) (by omega))
        (hmul_id _ _ _ _ _ 1 1 0 0 1 1 0 0 1 1 _ _ _ _ _ _ rfl rfl rfl rfl rfl)
        0 0 hV02 hV0 (inf_le_left.trans inf_le_right) inf_le_right inf_le_left u0).trans
        (hu0.trans (hu2.symm.trans
          (secToFrac_res hr _ _ (by omega) _ _ (by omega) (hmk_deg 1 1 0 0 1 (by omega) (by omega))
            (hmul_id _ _ _ _ _ 1 0 0 1 1 1 1 0 0 1 _ _ _ _ _ _ rfl rfl rfl rfl rfl)
            0 2 hV02 hV2 (inf_le_left.trans inf_le_right) inf_le_right inf_le_right u2).symm)))
  have h12 : (toAbSheaf (LBun k)).obj.map (homOfLE inf_le_left).op u1 =
      (toAbSheaf (LBun k)).obj.map (homOfLE inf_le_right).op u2 :=
    secToFrac_injective hr _ _ (by omega) 1 hV12 (inf_le_left.trans inf_le_right)
      ((secToFrac_res hr _ _ (by omega) _ _ (by omega) (hmk_deg 1 0 0 1 1 (by omega) (by omega))
        (hmul_id _ _ _ _ _ 1 0 1 0 1 1 0 0 1 1 _ _ _ _ _ _ rfl rfl rfl rfl rfl)
        1 1 hV12 hV1 (inf_le_left.trans inf_le_right) inf_le_right inf_le_left u1).trans
        (hu1.trans (hu2.symm.trans
          (secToFrac_res hr _ _ (by omega) _ _ (by omega) (hmk_deg 1 0 1 0 1 (by omega) (by omega))
            (hmul_id _ _ _ _ _ 1 0 0 1 1 1 0 1 0 1 _ _ _ _ _ _ rfl rfl rfl rfl rfl)
            1 2 hV12 hV2 (inf_le_left.trans inf_le_right) inf_le_right inf_le_right u2).symm)))
  obtain ⟨su, hsu2⟩ := sheaf_glue_three (toAbSheaf (LBun k)) (V 0) (V 1) (V 2) u0 u1 u2 h01 h02 h12
  exact ⟨u2, su, hu2, hsu2⟩

lemma higherDirectImage_Wr_surj (k : Type u) [Field k] (r : 𝒜 k 0) (hr : r ≠ 0)
    (w : (toAbSheaf (LBun k)).obj.obj
      (op (((fMor k ⁻¹ᵁ PrimeSpectrum.basicOpen r ⊓ UChart k 0) ⊔
            (fMor k ⁻¹ᵁ PrimeSpectrum.basicOpen r ⊓ UChart k 1) ⊔
            (fMor k ⁻¹ᵁ PrimeSpectrum.basicOpen r ⊓ UChart k 2)) ⊓
           (fMor k ⁻¹ᵁ PrimeSpectrum.basicOpen r ⊓ UChart k 3)))) :
    ∃ (su : (toAbSheaf (LBun k)).obj.obj
        (op ((fMor k ⁻¹ᵁ PrimeSpectrum.basicOpen r ⊓ UChart k 0) ⊔
             (fMor k ⁻¹ᵁ PrimeSpectrum.basicOpen r ⊓ UChart k 1) ⊔
             (fMor k ⁻¹ᵁ PrimeSpectrum.basicOpen r ⊓ UChart k 2))))
      (sv : (toAbSheaf (LBun k)).obj.obj
        (op (fMor k ⁻¹ᵁ PrimeSpectrum.basicOpen r ⊓ UChart k 3))),
        (toAbSheaf (LBun k)).obj.map (homOfLE inf_le_left).op su -
          (toAbSheaf (LBun k)).obj.map (homOfLE inf_le_right).op sv = w := by
  classical
  let Wr : (XSch k).Opens := fMor k ⁻¹ᵁ PrimeSpectrum.basicOpen r
  let V : Fin 4 → (XSch k).Opens := fun j => Wr ⊓ UChart k j
  have hrdeg : ∀ m : ℕ, (r : SRing k) ^ m ∈ 𝒜 k 0 :=
    fun m => by simpa using SetLike.pow_mem_graded m r.2
  have hmk_deg : ∀ (m a b c d : ℕ) (h1 : c ≤ 2 * d) (h2 : d ≤ a + b + c),
      (r : SRing k) ^ m * mkS k a b c d h1 h2 ∈ 𝒜 k d := fun m a b c d h1 h2 => by
    simpa using SetLike.mul_mem_graded (hrdeg m) (mkS_mem_𝒜 k a b c d h1 h2)
  have hV2 : V 2 = Proj.basicOpen (𝒜 k)
      ((r : SRing k) ^ 1 * mkS k 0 0 1 1 (by omega) (by omega)) := by
    simpa [V, sGen] using fMor_preimage_basicOpen k r 2
  have hV3 : V 3 = Proj.basicOpen (𝒜 k)
      ((r : SRing k) ^ 1 * mkS k 0 0 2 1 (by omega) (by omega)) := by
    simpa [V, sGen] using fMor_preimage_basicOpen k r 3
  have hbo_mul : ∀ {m₁ a₁ b₁ c₁ d₁ m₂ a₂ b₂ c₂ d₂ m₃ a₃ b₃ c₃ d₃ : ℕ}
      {f1 : c₁ ≤ 2 * d₁} {f2 : d₁ ≤ a₁ + b₁ + c₁}
      {g1 : c₂ ≤ 2 * d₂} {g2 : d₂ ≤ a₂ + b₂ + c₂}
      {k1 : c₃ ≤ 2 * d₃} {k2 : d₃ ≤ a₃ + b₃ + c₃} {A B : (XSch k).Opens},
      A = Proj.basicOpen (𝒜 k) ((r : SRing k) ^ m₁ * mkS k a₁ b₁ c₁ d₁ f1 f2) →
      B = Proj.basicOpen (𝒜 k) ((r : SRing k) ^ m₂ * mkS k a₂ b₂ c₂ d₂ g1 g2) →
      m₁ + m₂ = m₃ → a₁ + a₂ = a₃ → b₁ + b₂ = b₃ → c₁ + c₂ = c₃ → d₁ + d₂ = d₃ →
      A ⊓ B = Proj.basicOpen (𝒜 k) ((r : SRing k) ^ m₃ * mkS k a₃ b₃ c₃ d₃ k1 k2) := by
    rintro m₁ a₁ b₁ c₁ d₁ m₂ a₂ b₂ c₂ d₂ _ _ _ _ _ f1 f2 g1 g2 k1 k2 A B
      hA hB rfl rfl rfl rfl rfl
    have hmul : ((r : SRing k) ^ m₁ * mkS k a₁ b₁ c₁ d₁ f1 f2) *
        ((r : SRing k) ^ m₂ * mkS k a₂ b₂ c₂ d₂ g1 g2) =
        (r : SRing k) ^ (m₁ + m₂) *
          mkS k (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) (d₁ + d₂) k1 k2 := by
      rw [pow_add, ← mkS_mul k a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ f1 f2 g1 g2]; ring
    rw [hA, hB, ← Proj.basicOpen_mul, hmul]
  have hV23 : V 2 ⊓ V 3 = Proj.basicOpen (𝒜 k)
      ((r : SRing k) ^ 2 * mkS k 0 0 3 2 (by omega) (by omega)) :=
    hbo_mul hV2 hV3 rfl rfl rfl rfl rfl
  let φ23 := secToFrac hr (by omega) (by omega) (by omega) 2 hV23 (inf_le_left.trans inf_le_right)
  have hmul_id : ∀ (m a b c d m₁ a₁ b₁ c₁ d₁ m₂ a₂ b₂ c₂ d₂ : ℕ)
      (k1 : c ≤ 2 * d) (k2 : d ≤ a + b + c)
      (f1 : c₁ ≤ 2 * d₁) (f2 : d₁ ≤ a₁ + b₁ + c₁)
      (g1 : c₂ ≤ 2 * d₂) (g2 : d₂ ≤ a₂ + b₂ + c₂),
      m = m₁ + m₂ → a = a₁ + a₂ → b = b₁ + b₂ → c = c₁ + c₂ → d = d₁ + d₂ →
      (r : SRing k) ^ m * mkS k a b c d k1 k2 =
      ((r : SRing k) ^ m₁ * mkS k a₁ b₁ c₁ d₁ f1 f2) *
        ((r : SRing k) ^ m₂ * mkS k a₂ b₂ c₂ d₂ g1 g2) := by
    rintro _ _ _ _ _ m₁ a₁ b₁ c₁ d₁ m₂ a₂ b₂ c₂ d₂ k1 k2 f1 f2 g1 g2 rfl rfl rfl rfl rfl
    rw [pow_add, ← mkS_mul (k := k) (h1 := f1) (h2 := f2) (g1 := g1) (g2 := g2)]; ring
  have hrpN : ∀ N : ℕ, p4ToFrac k (r.1.1 ^ N) ≠ 0 := fun N =>
    map_pow (p4ToFrac k) r.1.1 N ▸
      pow_ne_zero N (p4ToFrac_ne_zero fun h0 => hr (Subtype.ext (Subtype.ext h0)))
  let lfilt : ∀ (P : Multiplicative (Fin 3 → ℤ) → Prop) [DecidablePred P],
      Laur3 k → Laur3 k := fun P _ q => MonoidAlgebra.ofCoeff (Finsupp.filter P q.coeff)
  have lfilt_add : ∀ (P : Multiplicative (Fin 3 → ℤ) → Prop) [DecidablePred P] (q : Laur3 k),
      lfilt P q + lfilt (fun v => ¬ P v) q = q := fun P _ q => by
    change MonoidAlgebra.ofCoeff (Finsupp.filter P q.coeff +
      Finsupp.filter (fun v => ¬ P v) q.coeff) = q
    rw [Finsupp.filter_add_filter_not]
  let W0 : (XSch k).Opens := V 0 ⊔ V 1 ⊔ V 2
  have hW0_inter : W0 ⊓ V 3 = V 2 ⊓ V 3 := inter_UChart_three k Wr
  have hV23_le : V 2 ⊓ V 3 ≤ W0 ⊓ V 3 := hW0_inter.ge
  have hW03_le : W0 ⊓ V 3 ≤ V 2 ⊓ V 3 := hW0_inter.le
  let w23 : Γ(LBun k, V 2 ⊓ V 3) := (LBun k).presheaf.map (homOfLE hV23_le).op w
  obtain ⟨N, q, hq, hz⟩ := (secToFrac_range hr (by omega) _ _ (by omega) 2 hV23 (inf_le_left.trans inf_le_right)
    (fun v => (cone_shifts v).2.2.2.2.2.2.2.2) (φ23 w23)).mp ⟨w23, rfl⟩
  let qu : Laur3 k := lfilt (fun v => 0 ≤ v.toAdd 2) q
  let qv : Laur3 k := -(lfilt (fun v => ¬ 0 ≤ v.toAdd 2) q)
  have hqu : ∀ v ∈ qu.coeff.support, MPW0 v.toAdd := fun v hv => by
    rw [Finsupp.support_filter, Finset.mem_filter] at hv
    exact ⟨(hq v hv.1).1, (hq v hv.1).2, hv.2⟩
  have hqv : ∀ v ∈ qv.coeff.support, MP3 v.toAdd := fun v hv => by
    change v ∈ (-(Finsupp.filter (fun v => ¬ 0 ≤ v.toAdd 2) q.coeff)).support at hv
    rw [Finsupp.support_neg, Finsupp.support_filter, Finset.mem_filter] at hv
    have h2 := hv.2; exact ⟨(hq v hv.1).1, (hq v hv.1).2, by omega⟩
  have hsplit : qu - qv = q := by
    dsimp [qu, qv]; rw [sub_neg_eq_add]; exact lfilt_add _ _
  let zu : Frac4 k := (p4ToFrac k (r.1.1 ^ N))⁻¹ * laurentToFrac k qu
  let zv : Frac4 k := (p4ToFrac k (r.1.1 ^ N))⁻¹ * laurentToFrac k qv
  obtain ⟨u2, su, hu2, hsu2⟩ := higherDirectImage_W0_sec k r hr N qu hqu hV2
  obtain ⟨sv, hsv⟩ := (secToFrac_range hr (by omega) _ _ zero_lt_one 3 hV3 inf_le_right
    (fun v => (cone_shifts v).2.2.2.1) zv).mpr
      ⟨N, qv, hqv, mul_inv_cancel_left₀ (hrpN N) _⟩
  refine ⟨su, sv, ?_⟩
  have h23_diff : (LBun k).presheaf.map (homOfLE hV23_le).op
      ((LBun k).presheaf.map (homOfLE inf_le_left).op su -
       (LBun k).presheaf.map (homOfLE inf_le_right).op sv) = w23 := by
    have hL : (LBun k).presheaf.map (homOfLE hV23_le).op
        ((LBun k).presheaf.map (homOfLE inf_le_left).op su) =
        (LBun k).presheaf.map (homOfLE inf_le_left).op u2 := by
      have hcompL : ∀ {A B C : (XSch k).Opens} (h₁ : A ≤ B) (h₂ : B ≤ C)
          (z : Γ(LBun k, C)),
          (LBun k).presheaf.map (homOfLE h₁).op ((LBun k).presheaf.map (homOfLE h₂).op z) =
            (LBun k).presheaf.map (homOfLE (h₁.trans h₂)).op z := fun h₁ h₂ z => by
        rw [← AddCommGrpCat.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]
      rw [← hsu2]
      exact (hcompL hV23_le (inf_le_left : W0 ⊓ V 3 ≤ W0) su).trans
        (hcompL (inf_le_left : V 2 ⊓ V 3 ≤ V 2) (le_sup_right : V 2 ≤ W0) su).symm
    have hR : (LBun k).presheaf.map (homOfLE hV23_le).op
        ((LBun k).presheaf.map (homOfLE inf_le_right).op sv) =
        (LBun k).presheaf.map (homOfLE inf_le_right).op sv := by
      rw [← AddCommGrpCat.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]
    rw [map_sub, hL, hR]
    refine secToFrac_injective hr _ _ (by omega) 2 hV23 (inf_le_left.trans inf_le_right) ?_
    rw [map_sub,
      secToFrac_res hr _ _ (by omega) _ _ (by omega) (hmk_deg 1 0 0 2 1 (by omega) (by omega))
        (hmul_id _ _ _ _ _ 1 0 0 1 1 1 0 0 2 1 _ _ _ _ _ _ rfl rfl rfl rfl rfl)
        2 2 hV23 hV2 (inf_le_left.trans inf_le_right) inf_le_right inf_le_left u2,
      secToFrac_res hr _ _ (by omega) _ _ (by omega) (hmk_deg 1 0 0 1 1 (by omega) (by omega))
        (hmul_id _ _ _ _ _ 1 0 0 2 1 1 0 0 1 1 _ _ _ _ _ _ rfl rfl rfl rfl rfl)
        2 3 hV23 hV3 (inf_le_left.trans inf_le_right) inf_le_right inf_le_right sv, hu2, hsv]
    apply mul_left_cancel₀ (hrpN N)
    rw [hz, mul_sub, mul_inv_cancel_left₀ (hrpN N), mul_inv_cancel_left₀ (hrpN N),
      ← map_sub, hsplit]
  have hidL : ∀ (z : Γ(LBun k, W0 ⊓ V 3)),
      (LBun k).presheaf.map (homOfLE hW03_le).op
        ((LBun k).presheaf.map (homOfLE hV23_le).op z) = z := fun z => by
    rw [← AddCommGrpCat.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp,
      show (homOfLE (hW03_le.trans hV23_le) : W0 ⊓ V 3 ⟶ W0 ⊓ V 3) = 𝟙 (W0 ⊓ V 3) from rfl,
      op_id, (LBun k).presheaf.map_id, AddCommGrpCat.id_apply]
  have hback := congr_arg ((LBun k).presheaf.map (homOfLE hW03_le).op) h23_diff
  exact (hidL _).symm.trans (hback.trans (hidL w))

theorem higherDirectImage_isZero (k : Type u) [Field k] (i : ℕ) :
    IsZero (higherDirectImage (fMor k) (LBun k) i) := by
  classical
  refine isZero_higherDirectImage_of_basis (fMor k) (LBun k)
    (PrimeSpectrum.isBasis_basic_opens (R := 𝒜 k 0)) i ?_
  rintro _ ⟨r, rfl⟩
  by_cases hr : r = 0
  · subst hr
    have hbot : (Opens.map (fMor k).base).obj (PrimeSpectrum.basicOpen (0 : 𝒜 k 0)) = ⊥ := by
      rw [PrimeSpectrum.basicOpen_zero]; rfl
    rw [hbot]; exact isZero_openH_bot (toAbSheaf (LBun k)) i
  · let Wr : (XSch k).Opens := (fMor k) ⁻¹ᵁ PrimeSpectrum.basicOpen r
    let V : Fin 4 → (XSch k).Opens := fun j => Wr ⊓ UChart k j
    have hrc0 : rClosed MP0 := fun h w0 w1 w2 => by dsimp [MP0, Pi.add_apply] at h ⊢; omega
    have hrc3 : rClosed MP3 := fun h w0 w1 w2 => by dsimp [MP3, Pi.add_apply] at h ⊢; omega
    have hrdeg : ∀ m : ℕ, (r : SRing k) ^ m ∈ 𝒜 k 0 :=
      fun m => by simpa using SetLike.pow_mem_graded m r.2
    have hmk_deg : ∀ (m a b c d : ℕ) (h1 : c ≤ 2 * d) (h2 : d ≤ a + b + c),
        (r : SRing k) ^ m * mkS k a b c d h1 h2 ∈ 𝒜 k d := fun m a b c d h1 h2 => by
      simpa using SetLike.mul_mem_graded (hrdeg m) (mkS_mem_𝒜 k a b c d h1 h2)
    have hV0 : V 0 = Proj.basicOpen (𝒜 k)
        ((r : SRing k) ^ 1 * mkS k 1 0 0 1 (by omega) (by omega)) := by
      simpa [V, sGen] using fMor_preimage_basicOpen k r 0
    have hV1 : V 1 = Proj.basicOpen (𝒜 k)
        ((r : SRing k) ^ 1 * mkS k 0 1 0 1 (by omega) (by omega)) := by
      simpa [V, sGen] using fMor_preimage_basicOpen k r 1
    have hV2 : V 2 = Proj.basicOpen (𝒜 k)
        ((r : SRing k) ^ 1 * mkS k 0 0 1 1 (by omega) (by omega)) := by
      simpa [V, sGen] using fMor_preimage_basicOpen k r 2
    have hV3 : V 3 = Proj.basicOpen (𝒜 k)
        ((r : SRing k) ^ 1 * mkS k 0 0 2 1 (by omega) (by omega)) := by
      simpa [V, sGen] using fMor_preimage_basicOpen k r 3
    have hbo_mul : ∀ {m₁ a₁ b₁ c₁ d₁ m₂ a₂ b₂ c₂ d₂ m₃ a₃ b₃ c₃ d₃ : ℕ}
        {f1 : c₁ ≤ 2 * d₁} {f2 : d₁ ≤ a₁ + b₁ + c₁}
        {g1 : c₂ ≤ 2 * d₂} {g2 : d₂ ≤ a₂ + b₂ + c₂}
        {k1 : c₃ ≤ 2 * d₃} {k2 : d₃ ≤ a₃ + b₃ + c₃} {A B : (XSch k).Opens},
        A = Proj.basicOpen (𝒜 k) ((r : SRing k) ^ m₁ * mkS k a₁ b₁ c₁ d₁ f1 f2) →
        B = Proj.basicOpen (𝒜 k) ((r : SRing k) ^ m₂ * mkS k a₂ b₂ c₂ d₂ g1 g2) →
        m₁ + m₂ = m₃ → a₁ + a₂ = a₃ → b₁ + b₂ = b₃ → c₁ + c₂ = c₃ → d₁ + d₂ = d₃ →
        A ⊓ B = Proj.basicOpen (𝒜 k) ((r : SRing k) ^ m₃ * mkS k a₃ b₃ c₃ d₃ k1 k2) := by
      rintro m₁ a₁ b₁ c₁ d₁ m₂ a₂ b₂ c₂ d₂ _ _ _ _ _ f1 f2 g1 g2 k1 k2 A B
        hA hB rfl rfl rfl rfl rfl
      have hmul : ((r : SRing k) ^ m₁ * mkS k a₁ b₁ c₁ d₁ f1 f2) *
          ((r : SRing k) ^ m₂ * mkS k a₂ b₂ c₂ d₂ g1 g2) =
          (r : SRing k) ^ (m₁ + m₂) *
            mkS k (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) (d₁ + d₂) k1 k2 := by
        rw [pow_add, ← mkS_mul k a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ f1 f2 g1 g2]; ring
      rw [hA, hB, ← Proj.basicOpen_mul, hmul]
    have hV02 : V 0 ⊓ V 2 = Proj.basicOpen (𝒜 k)
        ((r : SRing k) ^ 2 * mkS k 1 0 1 2 (by omega) (by omega)) :=
      hbo_mul hV0 hV2 rfl rfl rfl rfl rfl
    have hV12 : V 1 ⊓ V 2 = Proj.basicOpen (𝒜 k)
        ((r : SRing k) ^ 2 * mkS k 0 1 1 2 (by omega) (by omega)) :=
      hbo_mul hV1 hV2 rfl rfl rfl rfl rfl
    have hV23 : V 2 ⊓ V 3 = Proj.basicOpen (𝒜 k)
        ((r : SRing k) ^ 2 * mkS k 0 0 3 2 (by omega) (by omega)) :=
      hbo_mul hV2 hV3 rfl rfl rfl rfl rfl
    let φ0 := secToFrac hr (by omega) (by omega) zero_lt_one 0 hV0 inf_le_right
    let φ1 := secToFrac hr (by omega) (by omega) zero_lt_one 1 hV1 inf_le_right
    let φ2 := secToFrac hr (by omega) (by omega) zero_lt_one 2 hV2 inf_le_right
    let φ3 := secToFrac hr (by omega) (by omega) zero_lt_one 3 hV3 inf_le_right
    let φ02 := secToFrac hr (by omega) (by omega) (by omega) 0 hV02 (inf_le_left.trans inf_le_right)
    let φ12 := secToFrac hr (by omega) (by omega) (by omega) 1 hV12 (inf_le_left.trans inf_le_right)
    let φ23 := secToFrac hr (by omega) (by omega) (by omega) 2 hV23 (inf_le_left.trans inf_le_right)
    have hmul_id : ∀ (m a b c d m₁ a₁ b₁ c₁ d₁ m₂ a₂ b₂ c₂ d₂ : ℕ)
        (k1 : c ≤ 2 * d) (k2 : d ≤ a + b + c)
        (f1 : c₁ ≤ 2 * d₁) (f2 : d₁ ≤ a₁ + b₁ + c₁)
        (g1 : c₂ ≤ 2 * d₂) (g2 : d₂ ≤ a₂ + b₂ + c₂),
        m = m₁ + m₂ → a = a₁ + a₂ → b = b₁ + b₂ → c = c₁ + c₂ → d = d₁ + d₂ →
        (r : SRing k) ^ m * mkS k a b c d k1 k2 =
        ((r : SRing k) ^ m₁ * mkS k a₁ b₁ c₁ d₁ f1 f2) *
          ((r : SRing k) ^ m₂ * mkS k a₂ b₂ c₂ d₂ g1 g2) := by
      rintro _ _ _ _ _ m₁ a₁ b₁ c₁ d₁ m₂ a₂ b₂ c₂ d₂ k1 k2 f1 f2 g1 g2 rfl rfl rfl rfl rfl
      rw [pow_add, ← mkS_mul (k := k) (h1 := f1) (h2 := f2) (g1 := g1) (g2 := g2)]; ring
    have hrpN : ∀ N : ℕ, p4ToFrac k (r.1.1 ^ N) ≠ 0 := fun N =>
      map_pow (p4ToFrac k) r.1.1 N ▸
        pow_ne_zero N (p4ToFrac_ne_zero fun h0 => hr (Subtype.ext (Subtype.ext h0)))
    let W0 : (XSch k).Opens := V 0 ⊔ V 1 ⊔ V 2
    have hW0_hi : ∀ n : ℕ, IsZero (openH (toAbSheaf (LBun k)) W0 (n + 1)) :=
      higherDirectImage_W0_hi k r hr
    have hWr_eq : W0 ⊔ V 3 = Wr := by
      apply le_antisymm
      · exact sup_le (sup_le (sup_le inf_le_left inf_le_left) inf_le_left) inf_le_left
      · intro x hx
        obtain ⟨j, hxj⟩ := Opens.mem_iSup.mp (show x ∈ ⨆ j, UChart k j by rw [iSup_UChart]; trivial)
        fin_cases j
        · exact Or.inl (Or.inl (Or.inl ⟨hx, hxj⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨hx, hxj⟩))
        · exact Or.inl (Or.inr ⟨hx, hxj⟩)
        · exact Or.inr ⟨hx, hxj⟩
    have hW0_inter : W0 ⊓ V 3 = V 2 ⊓ V 3 := inter_UChart_three k Wr
    have hV0W0 : V 0 ≤ W0 := le_sup_left.trans le_sup_left
    have hV1W0 : V 1 ≤ W0 := le_sup_right.trans le_sup_left
    have hV2W0 : V 2 ≤ W0 := le_sup_right
    have hV23_le : V 2 ⊓ V 3 ≤ W0 ⊓ V 3 := hW0_inter.ge
    change IsZero (openH (toAbSheaf (LBun k)) Wr i)
    rw [← hWr_eq]
    exact mv_isZero_all_of_bijective (toAbSheaf (LBun k)) W0 (V 3) hW0_hi
      (affine_vanish_LBun _ (hmk_deg 1 0 0 2 1 (by omega) (by omega)) zero_lt_one hV3 3 inf_le_right)
      (fun n => hW0_inter.symm ▸ affine_vanish_LBun _ (hmk_deg 2 0 0 3 2 (by omega) (by omega)) (by omega)
        hV23 2 (inf_le_left.trans inf_le_right) n)
      (fun su sv huv => by
        have hcompL : ∀ {A B C : (XSch k).Opens} (h₁ : A ≤ B) (h₂ : B ≤ C)
            (z : Γ(LBun k, C)),
            (LBun k).presheaf.map (homOfLE h₁).op ((LBun k).presheaf.map (homOfLE h₂).op z) =
              (LBun k).presheaf.map (homOfLE (h₁.trans h₂)).op z := fun h₁ h₂ z => by
          rw [← AddCommGrpCat.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]
        let s0 := (LBun k).presheaf.map (homOfLE hV0W0).op su
        let s1 := (LBun k).presheaf.map (homOfLE hV1W0).op su
        let s2 := (LBun k).presheaf.map (homOfLE hV2W0).op su
        have h02eq : φ0 s0 = φ2 s2 := by
          have hL := secToFrac_res hr _ _ (by omega) _ _ (by omega) (hmk_deg 1 0 0 1 1 (by omega) (by omega))
            (hmul_id _ _ _ _ _ 1 1 0 0 1 1 0 0 1 1 _ _ _ _ _ _ rfl rfl rfl rfl rfl)
            0 0 hV02 hV0 (inf_le_left.trans inf_le_right) inf_le_right inf_le_left s0
          have hR := secToFrac_res hr _ _ (by omega) _ _ (by omega) (hmk_deg 1 1 0 0 1 (by omega) (by omega))
            (hmul_id _ _ _ _ _ 1 0 0 1 1 1 1 0 0 1 _ _ _ _ _ _ rfl rfl rfl rfl rfl)
            0 2 hV02 hV2 (inf_le_left.trans inf_le_right) inf_le_right inf_le_right s2
          have hres : (LBun k).presheaf.map (homOfLE inf_le_left).op s0 =
              (LBun k).presheaf.map (homOfLE inf_le_right).op s2 :=
            (hcompL (inf_le_left : V 0 ⊓ V 2 ≤ V 0) hV0W0 su).trans
              (hcompL (inf_le_right : V 0 ⊓ V 2 ≤ V 2) hV2W0 su).symm
          exact hL.symm.trans ((congr_arg φ02 hres).trans hR)
        have h12eq : φ1 s1 = φ2 s2 := by
          have hL := secToFrac_res hr _ _ (by omega) _ _ (by omega) (hmk_deg 1 0 0 1 1 (by omega) (by omega))
            (hmul_id _ _ _ _ _ 1 0 1 0 1 1 0 0 1 1 _ _ _ _ _ _ rfl rfl rfl rfl rfl)
            1 1 hV12 hV1 (inf_le_left.trans inf_le_right) inf_le_right inf_le_left s1
          have hR := secToFrac_res hr _ _ (by omega) _ _ (by omega) (hmk_deg 1 0 1 0 1 (by omega) (by omega))
            (hmul_id _ _ _ _ _ 1 0 0 1 1 1 0 1 0 1 _ _ _ _ _ _ rfl rfl rfl rfl rfl)
            1 2 hV12 hV2 (inf_le_left.trans inf_le_right) inf_le_right inf_le_right s2
          have hres : (LBun k).presheaf.map (homOfLE inf_le_left).op s1 =
              (LBun k).presheaf.map (homOfLE inf_le_right).op s2 :=
            (hcompL (inf_le_left : V 1 ⊓ V 2 ≤ V 1) hV1W0 su).trans
              (hcompL (inf_le_right : V 1 ⊓ V 2 ≤ V 2) hV2W0 su).symm
          exact hL.symm.trans ((congr_arg φ12 hres).trans hR)
        have h23eq : φ2 s2 = φ3 sv := by
          have hres := congr_arg ((LBun k).presheaf.map (homOfLE hV23_le).op) huv

          have hL := secToFrac_res hr _ _ (by omega) _ _ (by omega) (hmk_deg 1 0 0 2 1 (by omega) (by omega))
            (hmul_id _ _ _ _ _ 1 0 0 1 1 1 0 0 2 1 _ _ _ _ _ _ rfl rfl rfl rfl rfl)
            2 2 hV23 hV2 (inf_le_left.trans inf_le_right) inf_le_right inf_le_left s2
          have hR := secToFrac_res hr _ _ (by omega) _ _ (by omega) (hmk_deg 1 0 0 1 1 (by omega) (by omega))
            (hmul_id _ _ _ _ _ 1 0 0 2 1 1 0 0 1 1 _ _ _ _ _ _ rfl rfl rfl rfl rfl)
            2 3 hV23 hV3 (inf_le_left.trans inf_le_right) inf_le_right inf_le_right sv
          have hL2 : (LBun k).presheaf.map (homOfLE inf_le_left).op s2 =
              (LBun k).presheaf.map (homOfLE (hV23_le.trans inf_le_left)).op su :=
            hcompL (inf_le_left : V 2 ⊓ V 3 ≤ V 2) hV2W0 su
          exact hL.symm.trans ((congr_arg φ23 (hL2.trans hres)).trans hR)
        obtain ⟨N₀, q₀, hq₀, hz₀⟩ := (secToFrac_range hr (by omega) _ _ zero_lt_one 0 hV0 inf_le_right
          (fun v => (cone_shifts v).1) (φ0 s0)).mp ⟨s0, rfl⟩
        obtain ⟨N₃, q₃, hq₃, hz₃⟩ := (secToFrac_range hr (by omega) _ _ zero_lt_one 3 hV3 inf_le_right
          (fun v => (cone_shifts v).2.2.2.1) (φ3 sv)).mp ⟨sv, rfl⟩
        let N := max N₀ N₃
        obtain ⟨q₀', hq₀', hz₀'⟩ := bump_locMod r hrc0 (le_max_left _ _) hq₀ (h02eq ▸ hz₀)
        obtain ⟨q₃', hq₃', hz₃'⟩ := bump_locMod r hrc3 (le_max_right _ _) hq₃ (h23eq ▸ hz₃)
        have hqeq : q₀' = q₃' := laurentToFrac_injective k (hz₀'.symm.trans hz₃')
        have hq30 : q₃' = 0 := by
          by_contra hne
          have hne_c : q₃'.coeff ≠ 0 := fun hc =>
            hne (by cases q₃'; exact congr_arg MonoidAlgebra.ofCoeff hc)
          obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hne_c
          have := (hq₀' v (hqeq.symm ▸ hv)).2.1; have := (hq₃' v hv).2.2; omega
        rw [hq30, map_zero] at hz₃'
        have hz20 : φ2 s2 = 0 := (mul_eq_zero.mp hz₃').resolve_left (hrpN N)
        have hs00 : s0 = 0 := secToFrac_injective hr _ _ zero_lt_one 0 hV0 inf_le_right
          ((h02eq.trans hz20).trans (map_zero _).symm)
        have hs10 : s1 = 0 := secToFrac_injective hr _ _ zero_lt_one 1 hV1 inf_le_right
          ((h12eq.trans hz20).trans (map_zero _).symm)
        have hs20 : s2 = 0 := secToFrac_injective hr _ _ zero_lt_one 2 hV2 inf_le_right
          (hz20.trans (map_zero _).symm)
        have hsv0 : sv = 0 := secToFrac_injective hr _ _ zero_lt_one 3 hV3 inf_le_right
          ((h23eq.symm.trans hz20).trans (map_zero _).symm)
        let su' : Γ(LBun k, W0) := su
        have hr0 : (LBun k).presheaf.map (homOfLE (le_sup_left : V 0 ≤ V 0 ⊔ V 1)).op
            ((LBun k).presheaf.map (homOfLE (le_sup_left : V 0 ⊔ V 1 ≤ W0)).op su') = 0 := by
          rw [← AddCommGrpCat.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]
          exact hs00
        have hr1 : (LBun k).presheaf.map (homOfLE (le_sup_right : V 1 ≤ V 0 ⊔ V 1)).op
            ((LBun k).presheaf.map (homOfLE (le_sup_left : V 0 ⊔ V 1 ≤ W0)).op su') = 0 := by
          rw [← AddCommGrpCat.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]
          exact hs10
        have hsu01 : (LBun k).presheaf.map (homOfLE (le_sup_left : V 0 ⊔ V 1 ≤ W0)).op su = 0 :=
          (sheaf_binary_exact (toAbSheaf (LBun k)) (V 0) (V 1)).1 _ hr0 hr1
        exact ⟨(sheaf_binary_exact (toAbSheaf (LBun k)) (V 0 ⊔ V 1) (V 2)).1 su hsu01 hs20, hsv0⟩)
      (higherDirectImage_Wr_surj k r hr) i

end Counterexample

end MO476982Proof

/-- Disproof of MathOverflow 476982: over any algebraically closed field `k` (instantiated with
`AlgebraicClosure (ULift.{u} ℚ)` in any universe `u`), the projective blow-up
`X = Proj k[x, y, xw, yw, tw, t²w]` of `𝔸²_k × ℙ¹_k` at `(0, 0, [0 : 1])` admits a proper
non-flat morphism `f : X ⟶ Y = 𝔸²_k` and a line bundle `L = π* 𝒪_{ℙ¹}(-1) ⊗ 𝒪_X(2 E)` whose
higher direct images `R^i f_* L` vanish for all `i ≥ 0`, while its scheme-theoretic fiber at the
origin `s₀ = (0, 0) ∈ Y` has nonvanishing `H^0(f⁻¹(s₀), L|_{f⁻¹(s₀)}) ≠ 0`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_476982.main) := by
  intro hmain
  let k := AlgebraicClosure (ULift ℚ)
  have hiff := hmain k (MO476982Proof.XSch k) (MO476982Proof.YSch k)
    (MO476982Proof.πX k) (MO476982Proof.πY k)
    (MO476982Proof.isVarietyOver_πX k) (MO476982Proof.isVarietyOver_πY k)
    (MO476982Proof.fMor k) rfl (MO476982Proof.isProper_fMor k) (MO476982Proof.not_flat_fMor k)
    (MO476982Proof.LBun k) (MO476982Proof.isLineBundle_LBun k)
  exact MO476982Proof.not_isZero_origin_fiber_H0 k
    ((hiff.mp (MO476982Proof.higherDirectImage_isZero k)) 0 (MO476982Proof.originPt k))
