import OMAStatements.S_mo_315699
import Mathlib.AlgebraicTopology.ModelCategory.Basic
import Mathlib.CategoryTheory.Limits.Opposites
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.SmallObject.Basic

noncomputable section

namespace MO315699

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra Opposite OMA.S_mo_315699

private abbrev OpSet : Type 1 := (Type 0)ᵒᵖ

private def genMap : (op PUnit : OpSet) ⟶ op Bool :=
  (TypeCat.ofHom (fun _ : Bool => PUnit.unit)).op

private abbrev genI : MorphismProperty OpSet :=
  MorphismProperty.ofHoms (fun _ : Unit => genMap)

private def opFib : MorphismProperty OpSet :=
  fun _ _ p => Function.Injective p.unop

private def opCof : MorphismProperty OpSet :=
  fun _ _ i => Function.Surjective i.unop

private lemma genI_rlp_eq : genI.rlp = opFib := by
  ext X Y p
  constructor
  · intro hp y₁ y₂ heq
    by_contra hne
    classical
    let b : Y.unop ⟶ Bool := TypeCat.ofHom (fun y => if y = y₁ then true else false)
    let a : X.unop ⟶ PUnit := TypeCat.ofHom (fun _ => PUnit.unit)
    have hsq : CommSq a.op genMap p b.op := ⟨Quiver.Hom.unop_inj (by ext)⟩
    have : HasLiftingProperty genMap p := hp genMap ⟨()⟩
    let d : X.unop ⟶ Bool := hsq.lift.unop
    have hdp : p.unop ≫ d = b := congr_arg Quiver.Hom.unop hsq.fac_right
    have h1 : d (p.unop y₁) = true := by
      simpa [b] using ConcreteCategory.congr_hom hdp y₁
    have h2 : d (p.unop y₂) = false := by
      simpa [b, Ne.symm hne] using ConcreteCategory.congr_hom hdp y₂
    exact Bool.noConfusion (h1.symm.trans ((congr_arg d heq).trans h2))
  · intro hinj _ _ _ hi
    obtain ⟨⟨⟩⟩ := hi
    classical
    refine ⟨fun {a b} _ => ⟨⟨?_, Quiver.Hom.unop_inj (by ext), ?_⟩⟩⟩
    · exact (TypeCat.ofHom (fun x =>
        if h : ∃ y, p.unop y = x then b.unop (Classical.choose h) else false)).op
    · refine Quiver.Hom.unop_inj ?_
      ext y
      have hex : ∃ y', p.unop y' = p.unop y := ⟨y, rfl⟩
      change (if h : ∃ y', p.unop y' = p.unop y then b.unop (Classical.choose h)
        else false) = b.unop y
      rw [dif_pos hex, hinj (Classical.choose_spec hex)]

private lemma opFib_llp_eq : opFib.llp = opCof := by
  ext A B i
  constructor
  · intro hi a
    let u : PUnit ⟶ A.unop := TypeCat.ofHom (fun _ => a)
    let v : PEmpty ⟶ B.unop := TypeCat.ofHom PEmpty.elim
    let p : PEmpty ⟶ PUnit := TypeCat.ofHom PEmpty.elim
    have hp : opFib p.op := fun x => x.elim
    have hsq : CommSq u.op i p.op v.op := ⟨Quiver.Hom.unop_inj (by ext x; exact x.elim)⟩
    have : HasLiftingProperty i p.op := hi p.op hp
    exact ⟨hsq.lift.unop PUnit.unit,
      ConcreteCategory.congr_hom (congr_arg Quiver.Hom.unop hsq.fac_left) PUnit.unit⟩
  · intro hsurj _ _ p hp
    classical
    refine ⟨fun {u v} hsq => ⟨⟨?_, ?_, ?_⟩⟩⟩
    · exact (TypeCat.ofHom (fun x =>
        if h : ∃ y, p.unop y = x then v.unop (Classical.choose h)
        else Classical.choose (hsurj (u.unop x)))).op
    · refine Quiver.Hom.unop_inj ?_
      ext x
      change i.unop (if h : ∃ y, p.unop y = x then v.unop (Classical.choose h)
        else Classical.choose (hsurj (u.unop x))) = u.unop x
      by_cases h : ∃ y, p.unop y = x
      · rw [dif_pos h]
        have hcy := (ConcreteCategory.congr_hom (congr_arg Quiver.Hom.unop hsq.w)
          (Classical.choose h)).symm
        change i.unop (v.unop (Classical.choose h)) = u.unop (p.unop (Classical.choose h)) at hcy
        rwa [Classical.choose_spec h] at hcy
      · rw [dif_neg h]
        exact Classical.choose_spec (hsurj (u.unop x))
    · refine Quiver.Hom.unop_inj ?_
      ext y
      have hex : ∃ y', p.unop y' = p.unop y := ⟨y, rfl⟩
      change (if h : ∃ y', p.unop y' = p.unop y then v.unop (Classical.choose h)
        else Classical.choose (hsurj (u.unop (p.unop y)))) = v.unop y
      rw [dif_pos hex, hp (Classical.choose_spec hex)]

private def isInitial_opPUnit : IsInitial (op PUnit : OpSet) :=
  IsInitial.ofUniqueHom (fun X => (TypeCat.ofHom (fun _ : X.unop => PUnit.unit)).op)
    (fun _ _ => Quiver.Hom.unop_inj (by ext))

private lemma preservesColimit_coyoneda_bot {J : Type 0} [Preorder J] [OrderBot J]
    (K : J ⥤ OpSet) :
    PreservesColimit K (coyoneda.obj (op (op PUnit : OpSet))) :=
  ⟨fun {c} _ => ⟨
    { desc := fun s => TypeCat.ofHom (fun _ =>
        s.ι.app ⊥ (isInitial_opPUnit.to (K.obj ⊥)))
      fac := fun s j => by
        ext x
        have hnat := ConcreteCategory.congr_hom (s.ι.naturality (homOfLE (bot_le : ⊥ ≤ j)))
          (isInitial_opPUnit.to (K.obj ⊥))
        have hx : isInitial_opPUnit.to (K.obj ⊥) ≫ K.map (homOfLE bot_le) = x :=
          isInitial_opPUnit.hom_ext _ _
        simpa [hx] using hnat.symm
      uniq := fun s m hm => by
        ext x
        have h0 := ConcreteCategory.congr_hom (hm ⊥) (isInitial_opPUnit.to (K.obj ⊥))
        have hx : isInitial_opPUnit.to (K.obj ⊥) ≫ c.ι.app ⊥ = x :=
          isInitial_opPUnit.hom_ext _ _
        simpa [hx] using h0 }⟩⟩

private lemma genI_hasSmallObjectArgument : MorphismProperty.HasSmallObjectArgument.{0} genI := by
  have : Fact Cardinal.aleph0.{0}.IsRegular := Cardinal.fact_isRegular_aleph0
  let _ : OrderBot Cardinal.aleph0.{0}.ord.ToType := Cardinal.orderBotAleph0OrdToType
  have : MorphismProperty.IsSmall.{0} genI := inferInstance
  have hcard : MorphismProperty.IsCardinalForSmallObjectArgument genI Cardinal.aleph0.{0} :=
    { preservesColimit := fun _ hi _ hf => by
        obtain ⟨⟨⟩⟩ := hi
        exact preservesColimit_coyoneda_bot hf.F }
  exact ⟨⟨Cardinal.aleph0.{0}, inferInstance, inferInstance, hcard⟩⟩

private def opSetFuncFac : MorphismProperty.FunctorialFactorizationData opCof opFib where
  Z :=
    { obj := fun f => op (f.right.unop ⊕ f.left.unop)
      map := fun φ => (TypeCat.ofHom (Sum.map φ.right.unop φ.left.unop)).op
      map_id := fun _ => Quiver.Hom.unop_inj (by ext (x | x) <;> rfl)
      map_comp := fun _ _ => Quiver.Hom.unop_inj (by ext (x | x) <;> rfl) }
  i :=
    { app := fun f => (TypeCat.ofHom (Sum.elim f.hom.unop id)).op
      naturality := fun _ _ φ => Quiver.Hom.unop_inj (by
        ext (x | x)
        · exact ConcreteCategory.congr_hom (congr_arg Quiver.Hom.unop φ.w) x
        · rfl) }
  p :=
    { app := fun _ => (TypeCat.ofHom Sum.inl).op
      naturality := fun _ _ _ => Quiver.Hom.unop_inj (by ext x; rfl) }
  fac := by
    ext f
    exact Quiver.Hom.unop_inj (by ext x; rfl)
  hi := fun _ a => ⟨Sum.inr a, rfl⟩
  hp := fun _ _ _ h => Sum.inl.inj h

private local instance : MorphismProperty.HasFunctorialFactorization opCof opFib :=
  ⟨⟨opSetFuncFac⟩⟩

private local instance : CategoryWithCofibrations OpSet where
  cofibrations := opCof

private local instance : CategoryWithFibrations OpSet where
  fibrations := opFib

private local instance : CategoryWithWeakEquivalences OpSet where
  weakEquivalences := ⊤

private lemma trivFib_eq : trivialFibrations OpSet = opFib := by
  ext X Y f
  exact and_iff_left trivial

private lemma trivCof_eq : trivialCofibrations OpSet = opCof := by
  ext X Y f
  exact and_iff_left trivial

private lemma opSet_wfs : MorphismProperty.IsWeakFactorizationSystem opCof opFib := by
  have : MorphismProperty.HasFactorization opCof opFib := inferInstance
  refine
    { llp := opFib_llp_eq
      rlp := by
        ext X Y p
        constructor
        · intro hp
          rw [← genI_rlp_eq]
          intro _ _ _ hi
          obtain ⟨⟨⟩⟩ := hi
          exact hp genMap (fun u => by cases u; exact ⟨false, rfl⟩)
        · intro hp _ _ i hi
          rw [← opFib_llp_eq] at hi
          exact hi p hp }

private local instance opSetModelCategory : ModelCategory OpSet := by
  have : (weakEquivalences OpSet).HasTwoOutOfThreeProperty := by
    change (⊤ : MorphismProperty OpSet).HasTwoOutOfThreeProperty
    infer_instance
  have : MorphismProperty.IsWeakFactorizationSystem
      (cofibrations OpSet) (trivialFibrations OpSet) := by
    rw [trivFib_eq]; exact opSet_wfs
  have : MorphismProperty.IsWeakFactorizationSystem
      (trivialCofibrations OpSet) (fibrations OpSet) := by
    rw [trivCof_eq]; exact opSet_wfs
  exact ModelCategory.mk' OpSet

private lemma not_assertionA
    (F : MorphismProperty.FunctorialFactorizationData
      (cofibrations OpSet) (trivialFibrations OpSet)) :
    ¬ SatisfiesAssertionA F isInitial_opPUnit := by
  intro hA
  let aInit : Arrow OpSet := Arrow.mk (isInitial_opPUnit.to (op PUnit))
  let aEmpty : Arrow OpSet := Arrow.mk (isInitial_opPUnit.to (op PEmpty))
  let aBool : Arrow OpSet := Arrow.mk (isInitial_opPUnit.to (op Bool))
  obtain ⟨z, _⟩ := F.hi aEmpty PUnit.unit
  have hinjB : Function.Injective (F.p.app aBool).unop := (F.hp aBool).1
  let m0 : aInit ⟶ aEmpty :=
    Arrow.homMk (𝟙 (op PUnit)) (isInitial_opPUnit.to (op PEmpty)) (isInitial_opPUnit.hom_ext _ _)
  have hz_eq : (F.Z.map m0).unop z = (F.p.app aInit).unop PUnit.unit :=
    ConcreteCategory.congr_hom (congr_arg Quiver.Hom.unop (hA (op PEmpty))) z
  let mb (b : Bool) : aBool ⟶ aInit :=
    Arrow.homMk (𝟙 (op PUnit)) (TypeCat.ofHom (fun _ : PUnit => b)).op
      (isInitial_opPUnit.hom_ext _ _)
  let mEB : aBool ⟶ aEmpty :=
    Arrow.homMk (𝟙 (op PUnit)) (TypeCat.ofHom PEmpty.elim).op (isInitial_opPUnit.hom_ext _ _)
  have hcomp : ∀ b : Bool, mb b ≫ m0 = mEB := fun _ => by
    ext
    · exact isInitial_opPUnit.hom_ext _ _
    · exact Quiver.Hom.unop_inj (by ext x; exact x.elim)
  have hval : ∀ b : Bool, (F.Z.map mEB).unop z = (F.p.app aBool).unop b := fun b => by
    have h1 : (F.Z.map mEB).unop z = (F.Z.map (mb b)).unop ((F.Z.map m0).unop z) := by
      rw [← hcomp b, F.Z.map_comp, unop_comp]; rfl
    rw [h1, hz_eq]
    exact ConcreteCategory.congr_hom
      (congr_arg Quiver.Hom.unop (F.p.naturality (mb b))) PUnit.unit
  exact Bool.noConfusion (hinjB ((hval false).symm.trans (hval true)))

theorem main_disproof : ¬ (∀ (C : Type 1) [LargeCategory C] [ModelCategory C],
    IsCofibrantlyGenerated C →
    MorphismProperty.HasFunctorialFactorization (cofibrations C) (trivialFibrations C) →
    MorphismProperty.HasFunctorialFactorization (trivialCofibrations C) (fibrations C) →
    ∀ (init : C) (hinit : IsInitial init),
      ∃ F : MorphismProperty.FunctorialFactorizationData (cofibrations C) (trivialFibrations C),
        SatisfiesAssertionA F hinit) := by
  intro h
  have hcg : IsCofibrantlyGenerated OpSet :=
    ⟨inferInstance, inferInstance,
     ⟨genI, genI_hasSmallObjectArgument, by rw [genI_rlp_eq, trivFib_eq]⟩,
     ⟨genI, genI_hasSmallObjectArgument, genI_rlp_eq⟩⟩
  have hff1 : MorphismProperty.HasFunctorialFactorization
      (cofibrations OpSet) (trivialFibrations OpSet) := by
    rw [trivFib_eq]; exact ⟨⟨opSetFuncFac⟩⟩
  have hff2 : MorphismProperty.HasFunctorialFactorization
      (trivialCofibrations OpSet) (fibrations OpSet) := by
    rw [trivCof_eq]; exact ⟨⟨opSetFuncFac⟩⟩
  obtain ⟨F, hF⟩ := h OpSet hcg hff1 hff2 (op PUnit) isInitial_opPUnit
  exact not_assertionA F hF

end MO315699

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315699.main) :=
  MO315699.main_disproof
