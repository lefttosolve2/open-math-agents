import OMAStatements.S_mo_427512

open OMA.S_mo_427512
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open CategoryTheory.GradedObject

universe u

namespace OMA.P_mo_427512

variable {k G : Type u} [Field k] [Group G]

noncomputable local instance gradeDecEq : DecidableEq (Additive G) := Classical.decEq _

noncomputable def lineAt (i : Additive G) :
    line k i i ≅ 𝟙_ (ModuleCat.{u} k) :=
  singleObjApplyIso i _

noncomputable def lineInitial {i j : Additive G} (h : j ≠ i) :
    IsInitial (line k i j) :=
  isInitialSingleObjApply i _ j h

lemma lineZero {i j : Additive G} (h : j ≠ i) : IsZero (line k i j) :=
  (isZero_zero _).of_iso ((lineInitial h).uniqueUpToIso (isZero_zero _).isInitial)

lemma lineNonzero (i : Additive G) : ¬ IsZero (line k i i) := by
  intro h
  have hz := h.of_iso (lineAt i).symm
  exact (not_subsingleton_iff_nontrivial.mpr (inferInstance : Nontrivial k))
    (ModuleCat.isZero_iff_subsingleton.mp hz)

lemma componentMono {X Y : GrVec k G} (f : X ⟶ Y) [Mono f] (i : Additive G) :
    Mono (f i) := by
  let E := piEquivalenceFunctorDiscrete (Additive G) (ModuleCat.{u} k)
  have hf : Mono (E.functor.map f) := inferInstance
  exact (NatTrans.mono_iff_mono_app _).1 hf ⟨i⟩

lemma monoFromComponents {X Y : GrVec k G} (f : X ⟶ Y) (hf : ∀ i, Mono (f i)) :
    Mono f := by
  constructor
  intro Z a b hab
  apply GradedObject.hom_ext
  intro i
  exact (cancel_mono (f i)).1 (congrFun hab i)

lemma lineSimple (i : Additive G) : Simple (line k i) := by
  haveI : Simple (𝟙_ (ModuleCat.{u} k)) :=
    simple_iff_isSimpleModule.mpr (inferInstance : IsSimpleModule k k)
  haveI : Simple (line k i i) := Simple.of_iso (lineAt i)
  constructor
  intro X f hf
  constructor
  · intro hi h
    haveI : IsIso (f i) := isIso_apply_of_isIso f i
    exact (Simple.mono_isIso_iff_nonzero (f i)).mp inferInstance
      (congrFun h i)
  · intro hn
    haveI (j : Additive G) : IsIso (f j) := by
      haveI : Mono (f j) := componentMono f j
      by_cases h : j = i
      · subst j
        apply isIso_of_mono_of_nonzero
        intro hz
        apply hn
        apply GradedObject.hom_ext
        intro j
        by_cases hj : j = i
        · subst j
          exact hz
        · exact (lineZero hj).eq_of_tgt _ _
      · have hz : f j = 0 := (lineZero h).eq_of_tgt _ _
        haveI : Mono (0 : X j ⟶ line k i j) := hz ▸ inferInstanceAs (Mono (f j))
        let e := (IsZero.of_mono_zero (X := X j) (Y := line k i j)).iso (lineZero h)
        have he : f j = e.hom := (lineZero h).eq_of_tgt _ _
        rw [he]
        infer_instance
    exact isIso_of_isIso_apply f

lemma simpleLine (X : GrVec k G) [Simple X] : ∃ i, Nonempty (line k i ≅ X) := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, ¬ IsZero (X i) := by
    by_contra! h
    exact Simple.not_isZero X ((IsZero.iff_id_eq_zero X).2 (by
      apply GradedObject.hom_ext
      intro j
      exact (h j).eq_of_src _ _))
  haveI : Nontrivial (X i) :=
    not_subsingleton_iff_nontrivial.mp (hi ∘ ModuleCat.isZero_iff_subsingleton.mpr)
  obtain ⟨v, hv⟩ := exists_ne (0 : X i)
  let a : (𝟙_ (ModuleCat.{u} k)) ⟶ X i :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton k (X i) v)
  haveI : Mono a := (ModuleCat.mono_iff_injective a).2 (smul_left_injective k hv)
  let f : line k i ⟶ X := fun j =>
    if h : j = i then h.symm ▸ ((lineAt i).hom ≫ a) else 0
  have fi : f i = (lineAt i).hom ≫ a := by simp [f]
  haveI : Mono f := monoFromComponents f (fun j => by
    by_cases hj : j = i
    · subst j
      rw [fi]
      infer_instance
    · exact (lineZero hj).mono _)
  have hn : f ≠ 0 := by
    intro h
    have h' : (lineAt i).hom ≫ a = 0 := fi.symm.trans (congrFun h i)
    have ha : a = 0 := (cancel_epi (lineAt i).hom).1 (by simpa using h')
    apply hv
    have he := congrArg (fun b : (𝟙_ (ModuleCat.{u} k)) ⟶ X i => b (1 : k)) ha
    simpa [a, ModuleCat.ofHom_apply, LinearMap.toSpanSingleton] using he
  haveI : IsIso f := isIso_of_mono_of_nonzero hn
  exact ⟨i, ⟨asIso f⟩⟩

noncomputable def lineTensor (i j : Additive G) :
    line k i ⊗ line k j ≅ line k (i + j) := by
  let X : GrVec k G := line k i
  let Y : GrVec k G := line k j
  have initialOther (a b : Additive G) (h : a ≠ i ∨ b ≠ j) : IsInitial (X a ⊗ Y b) := by
    by_cases ha : a = i
    · exact (lineInitial (h.resolve_left (not_not_intro ha))).isInitialObj
        ((curriedTensor (ModuleCat.{u} k)).obj (X a))
    · exact (lineInitial ha).isInitialObj ((curriedTensor (ModuleCat.{u} k)).flip.obj (Y b))
  let e : X i ⊗ Y j ≅ line k (i + j) (i + j) :=
    (lineAt i ⊗ᵢ lineAt j) ≪≫ (λ_ (𝟙_ (ModuleCat.{u} k))) ≪≫ (lineAt (i+j)).symm
  apply GradedObject.isoMk
  intro n
  change GradedObject.Monoidal.tensorObj X Y n ≅ line k (i + j) n
  by_cases hn : n = i + j
  · subst n
    let ι := GradedObject.Monoidal.ιTensorObj X Y i j (i+j) rfl
    let d (a b : Additive G) (h : a+b = i+j) : X a ⊗ Y b ⟶ line k (i+j) (i+j) :=
      if ha : a = i then by
        subst a
        obtain rfl : b = j := add_left_cancel h
        exact e.hom
      else 0
    have hd (h : i + j = i + j) : d i j h = e.hom := by
      simp [d, e]
    refine ⟨GradedObject.Monoidal.tensorObjDesc d, e.inv ≫ ι, ?_, ?_⟩
    · apply GradedObject.Monoidal.tensorObj_ext
      intro a b hab
      by_cases ha : a = i
      · subst a
        obtain rfl : b = j := add_left_cancel hab
        rw [GradedObject.Monoidal.ι_tensorObjDesc_assoc, hd] <;> try rfl
        change e.hom ≫ e.inv ≫ ι = ι ≫ 𝟙 _
        simp
      · exact (initialOther a b (Or.inl ha)).hom_ext _ _
    · dsimp only [ι]
      rw [Category.assoc, GradedObject.Monoidal.ι_tensorObjDesc, hd] <;> try rfl
      change e.inv ≫ e.hom = 𝟙 _
      exact e.inv_hom_id
  · refine ⟨0, 0, ?_, (lineZero hn).eq_of_src _ _⟩
    apply GradedObject.Monoidal.tensorObj_ext
    intro a b hab
    apply (initialOther a b ?_).hom_ext
    by_cases ha : a = i
    · exact Or.inr (fun hb => hn (hab.symm.trans (congrArg₂ (· + ·) ha hb)))
    · exact Or.inl ha

end OMA.P_mo_427512

open OMA.P_mo_427512

theorem OMA.solution : type_of% @OMA.S_mo_427512.main := by
  intro k G _ _
  letI : DecidableEq (Additive G) := Classical.decEq _
  let E := piEquivalenceFunctorDiscrete (Additive G) (ModuleCat k)
  letI : Preadditive (GrVec k G) := Preadditive.ofFullyFaithful E.fullyFaithfulFunctor
  letI : HasFiniteProducts (GrVec k G) :=
    ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence E.functor⟩
  refine ⟨⟨abelianOfEquivalence E.functor⟩, ?_⟩
  let f : G →* Skeleton (GrVec k G) :=
    { toFun := fun g => toSkeleton (line k (Additive.ofMul g))
      map_one' := rfl
      map_mul' := fun g h => by
        rw [← Skeleton.toSkeleton_tensorObj]
        exact toSkeleton_eq_toSkeleton_iff.mpr ⟨(lineTensor (k := k) (G := G) (Additive.ofMul g) (Additive.ofMul h)).symm⟩ }
  refine ⟨f, ?_, fun _ => rfl, ?_⟩
  · intro g h he
    obtain ⟨e⟩ := toSkeleton_eq_toSkeleton_iff.mp he
    by_contra hne
    exact lineNonzero (Additive.ofMul g)
      ((lineZero (fun he => hne he)).of_iso ((GradedObject.eval (Additive.ofMul g)).mapIso e))
  · intro X
    constructor
    · rintro ⟨g, hg⟩
      obtain ⟨e⟩ := toSkeleton_eq_iff.mp hg
      exact (Simple.iff_of_iso e).mp (lineSimple (Additive.ofMul g))
    · intro h
      letI := h
      obtain ⟨i, ⟨e⟩⟩ := simpleLine ((fromSkeleton (GrVec k G)).obj X)
      exact ⟨Additive.toMul i, toSkeleton_eq_iff.mpr ⟨e⟩⟩
