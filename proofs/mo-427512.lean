import OMAStatements.S_mo_427512

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.GradedObject
open OMA.S_mo_427512

universe u

noncomputable section

variable {k G : Type u} [Field k] [Group G]

noncomputable local instance classicalEq (G : Type u) : DecidableEq (Additive G) :=
  Classical.decEq _

private theorem abelianGrVec : Nonempty (Abelian (GrVec k G)) := by
  let e : GrVec k G ≌ (Discrete (Additive G) ⥤ ModuleCat.{u} k) :=
    piEquivalenceFunctorDiscrete _ _
  letI := Preadditive.ofFullyFaithful e.fullyFaithfulFunctor
  letI : HasFiniteProducts (GrVec k G) := by
    exact ⟨fun _ => hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape e.functor⟩
  letI := e.fullyFaithfulFunctor.additive_ofFullyFaithful
  letI := e.additive_inverse_of_FullyFaithful
  exact ⟨abelianOfEquivalence e.functor⟩

private def singleInclusion {A : ModuleCat.{u} k} {X : GrVec k G} (i : Additive G)
    (f : A ⟶ X i) : (single i).obj A ⟶ X :=
  fun j => if h : j = i then
    (singleObjApplyIsoOfEq i A j h).hom ≫ f ≫ eqToHom (congrArg X h.symm)
  else 0

omit [Group G] in
private theorem singleInclusion_at {A : ModuleCat.{u} k} {X : GrVec k G} (i : Additive G)
    (f : A ⟶ X i) :
    singleInclusion i f i = (singleObjApplyIso i A).hom ≫ f := by
  simp [singleInclusion]

omit [Group G] in
private theorem monoAt {X Y : GrVec k G} (f : X ⟶ Y) [Mono f] (i : Additive G) :
    Mono (f i) := by
  constructor
  intro Z a b hab
  have hh : singleInclusion i a ≫ f = singleInclusion i b ≫ f := by
    apply GradedObject.hom_ext
    intro j
    change singleInclusion i a j ≫ f j = singleInclusion i b j ≫ f j
    by_cases hj : j = i
    · subst j
      simp [singleInclusion_at, Category.assoc, hab]
    · simp [singleInclusion, hj]
  have he := congrFun ((cancel_mono f).mp hh) i
  simp only [singleInclusion_at] at he
  exact (cancel_epi (singleObjApplyIso i Z).hom).mp he

omit [Group G] in
private theorem monoSingleInclusion {A : ModuleCat.{u} k} {X : GrVec k G} (i : Additive G)
    (f : A ⟶ X i) [Mono f] : Mono (singleInclusion i f) := by
  constructor
  intro Z a b hab
  apply GradedObject.hom_ext
  intro j
  have h := congrFun hab j
  change a j ≫ singleInclusion i f j = b j ≫ singleInclusion i f j at h
  by_cases hj : j = i
  · subst j
    rw [singleInclusion_at] at h
    exact (cancel_mono _).mp h
  · exact (isInitialSingleObjApply i A j hj).isZero.eq_of_tgt _ _

private theorem line_zero_at (i j : Additive G) (h : j ≠ i) :
    IsZero (line k i j) :=
  (isInitialSingleObjApply i (𝟙_ (ModuleCat.{u} k)) j h).isZero

private theorem line_nonzero_at (i : Additive G) : ¬ IsZero (line k i i) := by
  have h : ¬ IsZero (𝟙_ (ModuleCat.{u} k)) := by
    intro hz
    have hs := ModuleCat.isZero_iff_subsingleton.mp hz
    exact one_ne_zero (hs.elim (1 : k) 0)
  exact fun hz => h (hz.of_iso (singleObjApplyIso i (𝟙_ (ModuleCat.{u} k))).symm)

private theorem line_simple (i : Additive G) : Simple (line k i) := by
  let : Simple (𝟙_ (ModuleCat.{u} k)) :=
    simple_of_finrank_eq_one (k := k) (Module.finrank_self k)
  let : Simple (line k i i) := Simple.of_iso (singleObjApplyIso i (𝟙_ (ModuleCat.{u} k)))
  constructor
  intro Y f hf
  constructor
  · intro hIso hzero
    have hh : IsIso (f i) := isIso_apply_of_isIso f i
    have hm : Mono (f i) := monoAt f i
    have hn := (Simple.mono_isIso_iff_nonzero (f i)).mp hh
    exact hn (congrFun hzero i)
  · intro hnonzero
    have hi : f i ≠ 0 := by
      intro hi
      apply hnonzero
      apply GradedObject.hom_ext
      intro j
      by_cases hj : j = i
      · subst j
        exact hi
      · exact (line_zero_at i j hj).eq_of_tgt _ _
    let (j : Additive G) : IsIso (f j) := by
      let : Mono (f j) := monoAt f j
      by_cases hj : j = i
      · subst j
        exact isIso_of_mono_of_nonzero hi
      · let hz : IsZero (line k i j) := line_zero_at i j hj
        have h : f j = ((hz.of_mono (f j)).iso hz).hom := hz.eq_of_tgt _ _
        rw [h]
        infer_instance
    exact isIso_of_isIso_apply f

private theorem simple_is_line (X : GrVec k G) [Simple X] :
    ∃ i : Additive G, Nonempty (line k i ≅ X) := by
  have hin : ∃ i : Additive G, ∃ x : X i, x ≠ 0 := by
    by_contra! h
    have he : 𝟙 X = 0 := by
      apply GradedObject.hom_ext
      intro i
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change x = 0
      exact h i x
    exact (id_nonzero X) he
  obtain ⟨i, x, hx⟩ := hin
  let m : (𝟙_ (ModuleCat.{u} k)) ⟶ X i :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton k (X i) x)
  let : Mono m := by
    apply (ModuleCat.mono_iff_injective m).mpr
    intro a b hab
    change a • x = b • x at hab
    have h : (a - b) • x = 0 := by rw [sub_smul, hab, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right hx)
  let j := singleInclusion i m
  let : Mono j := monoSingleInclusion i m
  have hne : j ≠ 0 := by
    intro h
    have hi := congrFun h i
    change singleInclusion i m i = 0 at hi
    rw [singleInclusion_at] at hi
    have hm : m = 0 := (cancel_epi (singleObjApplyIso i (𝟙_ (ModuleCat.{u} k))).hom).mp
      (by simpa only [comp_zero] using hi)
    have hz := congrArg (fun z : (𝟙_ (ModuleCat.{u} k)) ⟶ X i => z (1 : k)) hm
    change (1 : k) • x = 0 at hz
    exact hx (by simpa using hz)
  let := isIso_of_mono_of_nonzero hne
  exact ⟨i, ⟨asIso j⟩⟩

private theorem offDiagonal (a b i j : Additive G) (h : i ≠ a ∨ j ≠ b) :
    IsZero (line k a i ⊗ line k b j) := by
  rcases h with hi | hj
  · exact (tensorRight (line k b j)).map_isZero (line_zero_at a i hi)
  · exact (tensorLeft (line k a i)).map_isZero (line_zero_at b j hj)

private def diagonal (a b : Additive G) :
    line k a a ⊗ line k b b ≅ line k (a + b) (a + b) :=
  tensorIso (singleObjApplyIso a (𝟙_ (ModuleCat.{u} k)))
    (singleObjApplyIso b (𝟙_ (ModuleCat.{u} k))) ≪≫
    λ_ (𝟙_ (ModuleCat.{u} k)) ≪≫ (singleObjApplyIso (a + b) (𝟙_ (ModuleCat.{u} k))).symm

private def tensorLine (a b : Additive G) :
    (line k a ⊗ line k b) ≅ line k (a + b) := by
  apply GradedObject.isoMk _ _
  intro n
  change Monoidal.tensorObj (line k a) (line k b) n ≅ line k (a + b) n
  by_cases hn : n = a + b
  · subst n
    let d : ∀ (i j : Additive G), i + j = a + b →
        ((line k a i ⊗ line k b j) ⟶ line k (a + b) (a + b)) :=
      fun i j _ => if hi : i = a then
        if hj : j = b then
          eqToHom (congrArg₂ (fun i j => line k a i ⊗ line k b j) hi hj) ≫ (diagonal a b).hom
        else 0
      else 0
    let inc := Monoidal.ιTensorObj (line k a) (line k b) a b (a + b) rfl
    refine ⟨Monoidal.tensorObjDesc d, (diagonal a b).inv ≫ inc, ?_, ?_⟩
    · apply Monoidal.tensorObj_ext
      intro i j h
      rw [Monoidal.ι_tensorObjDesc_assoc, Category.comp_id]
      by_cases hi : i = a
      · by_cases hj : j = b
        · subst i
          subst j
          simp [d, inc]
        · exact (offDiagonal a b i j (Or.inr hj)).eq_of_src _ _
      · exact (offDiagonal a b i j (Or.inl hi)).eq_of_src _ _
    · simp [inc, d]
  · apply IsZero.iso _ (line_zero_at (a + b) n hn)
    apply (IsZero.iff_id_eq_zero _).mpr
    apply Monoidal.tensorObj_ext
    intro i j hij
    have h : i ≠ a ∨ j ≠ b := by
      by_contra! h
      exact hn (hij.symm.trans (congrArg₂ (· + ·) h.1 h.2))
    exact (offDiagonal a b i j h).eq_of_src _ _

theorem OMA.solution : type_of% @OMA.S_mo_427512.main := by
  intro k G _ _
  refine ⟨abelianGrVec, ?_⟩
  let f : G →* Skeleton (GrVec k G) :=
    { toFun := fun g => toSkeleton (line k (Additive.ofMul g))
      map_one' := Skeleton.one_eq.symm
      map_mul' := fun g h => by
        rw [← Skeleton.toSkeleton_tensorObj]
        exact congr_toSkeleton_of_iso (tensorLine (Additive.ofMul g) (Additive.ofMul h)).symm }
  refine ⟨f, ?_, fun _ => rfl, ?_⟩
  · intro g h he
    have e := Skeleton.isoOfEq he
    by_contra hne
    have hdegree : Additive.ofMul g ≠ Additive.ofMul h := fun h => hne (Additive.ofMul.injective h)
    exact line_nonzero_at (k := k) (Additive.ofMul g)
      ((line_zero_at (k := k) (Additive.ofMul h) (Additive.ofMul g) hdegree).of_iso
        ((eval (Additive.ofMul g)).mapIso e))
  · intro X
    constructor
    · rintro ⟨g, hg⟩
      let := line_simple (k := k) (Additive.ofMul g)
      exact Simple.of_iso ((toSkeleton_eq_iff.mp hg).some.symm)
    · intro hX
      obtain ⟨i, ⟨e⟩⟩ := simple_is_line ((fromSkeleton _).obj X)
      exact ⟨Additive.toMul i, toSkeleton_eq_iff.mpr ⟨e⟩⟩
