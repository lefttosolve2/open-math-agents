import OMAStatements.S_mo_369270

open CategoryTheory

universe u

namespace OMA.S_mo_369270

lemma value_eq {A B : PartOrd.{u}} {f g : A ⟶ B} (h : f = g) (a : A) :
    f a = g a := congrArg (fun k : A ⟶ B => k a) h

lemma unique_diagonal {A B X Y : PartOrd.{u}} {e : A ⟶ B} {m : X ⟶ Y}
    (he : surjections e) (hm : orderEmbeddings m)
    {f : A ⟶ X} {g : B ⟶ Y} (sq : CommSq f e m g) :
    ∃! d : B ⟶ X, e ≫ d = f ∧ d ≫ m = g := by
  classical
  change Function.Surjective e at he
  choose s hs using he
  have hright (b : B) : m (f (s b)) = g b := by
    have h : m (f (s b)) = g (e (s b)) := value_eq sq.w (s b)
    rwa [hs] at h
  let d : B ⟶ X := PartOrd.ofHom
    { toFun := fun b => f (s b)
      monotone' := fun a b hab => hm (show m (f (s a)) ≤ m (f (s b)) by
        rw [hright, hright]
        exact g.hom.monotone hab) }
  have hd : d ≫ m = g := PartOrd.ext hright
  have hf : e ≫ d = f := by
    apply PartOrd.ext
    intro a
    change f (s (e a)) = f a
    have h : m (f (s (e a))) = m (f a) := (hright (e a)).trans (value_eq sq.w a).symm
    exact le_antisymm (hm h.le) (hm h.ge)
  refine ⟨d, ⟨hf, hd⟩, ?_⟩
  intro d' hd'
  apply PartOrd.ext
  intro b
  rw [← hs b]
  exact (value_eq hd'.1 (s b)).trans (value_eq hf (s b)).symm

lemma lifting_of_surj_emb {A B X Y : PartOrd.{u}} (e : A ⟶ B) (m : X ⟶ Y)
    (he : surjections e) (hm : orderEmbeddings m) : HasLiftingProperty e m := by
  constructor
  intro f g sq
  obtain ⟨d, hd, _⟩ := unique_diagonal he hm sq
  exact CommSq.HasLift.mk' ⟨d, hd.1, hd.2⟩

structure DiscreteCopy (α : Type u) where
  point : α

instance {α : Type u} : PartialOrder (DiscreteCopy α) where
  le := Eq
  le_refl := fun _ => rfl
  le_trans := fun _ _ _ h k => h.trans k
  le_antisymm := fun _ _ h _ => h

lemma monotone_disjoint {α β γ : Type u} [PartialOrder α] [PartialOrder γ]
    {f : α → γ} (hf : Monotone f) (g : DiscreteCopy β → γ) :
    Monotone (Sum.elim f g) := by
  intro a b h
  cases a with
  | inl a =>
    cases b with
    | inl b => exact hf (Sum.inl_le_inl_iff.mp h)
    | inr b => exact (Sum.not_inl_le_inr h).elim
  | inr a =>
    cases b with
    | inl b => exact (Sum.not_inr_le_inl h).elim
    | inr b =>
      have hab : a = b := Sum.inr_le_inr_iff.mp h
      exact (congrArg g hab).le

lemma first_factor {A B : PartOrd.{u}} (f : A ⟶ B) :
    Nonempty (MorphismProperty.MapFactorizationData surjections.llp surjections f) := by
  classical
  let Z := PartOrd.of (Sum A (DiscreteCopy B))
  let i : A ⟶ Z := PartOrd.ofHom ⟨Sum.inl, Sum.inl_mono⟩
  let p : Z ⟶ B := PartOrd.ofHom
    ⟨Sum.elim f DiscreteCopy.point, monotone_disjoint f.hom.monotone _⟩
  refine ⟨⟨Z, i, p, PartOrd.ext (fun _ => rfl), ?_, ?_⟩⟩
  · intro X Y q hq
    constructor
    intro t b sq
    change Function.Surjective q at hq
    choose s hs using hq
    let d : Z ⟶ X := PartOrd.ofHom
      ⟨Sum.elim t (fun x => s (b (Sum.inr x))), monotone_disjoint t.hom.monotone _⟩
    refine CommSq.HasLift.mk' ⟨d, PartOrd.ext (fun _ => rfl), ?_⟩
    apply PartOrd.ext
    intro z
    cases z with
    | inl a => exact value_eq sq.w a
    | inr a => exact hs (b (Sum.inr a))
  · intro b
    exact ⟨Sum.inr ⟨b⟩, rfl⟩

lemma first_wfs : MorphismProperty.IsWeakFactorizationSystem
    surjections.{u}.llp surjections.{u} where
  rlp := by
    apply le_antisymm
    · intro A B f hf
      obtain ⟨F⟩ := first_factor f
      have sq : CommSq (𝟙 A) F.i f F.p := ⟨by rw [Category.id_comp, F.fac]⟩
      haveI := (hf F.i F.hi).sq_hasLift sq
      intro b
      obtain ⟨z, hz⟩ := F.hp b
      exact ⟨sq.lift z, (value_eq sq.fac_right z).trans hz⟩
    · intro A B f hf X Y i hi
      exact hi f hf
  llp := rfl
  hasFactorization := ⟨first_factor⟩

lemma second_factor {A B : PartOrd.{u}} (f : A ⟶ B) :
    Nonempty (MorphismProperty.MapFactorizationData surjections orderEmbeddings f) := by
  let Z := PartOrd.of (Set.range f)
  let i : A ⟶ Z := PartOrd.ofHom
    ⟨fun a => ⟨f a, ⟨a, rfl⟩⟩, fun _ _ h => f.hom.monotone h⟩
  let p : Z ⟶ B := PartOrd.ofHom ⟨Subtype.val, fun _ _ h => h⟩
  refine ⟨⟨Z, i, p, PartOrd.ext (fun _ => rfl), ?_, ?_⟩⟩
  · intro z
    obtain ⟨a, ha⟩ := z.property
    exact ⟨a, Subtype.ext ha⟩
  · exact fun _ _ h => h

lemma second_wfs : MorphismProperty.IsWeakFactorizationSystem
    surjections.{u} orderEmbeddings.{u} where
  rlp := by
    apply le_antisymm
    · intro A B f hf
      obtain ⟨F⟩ := second_factor f
      have sq : CommSq (𝟙 A) F.i f F.p := ⟨by rw [Category.id_comp, F.fac]⟩
      haveI := (hf F.i F.hi).sq_hasLift sq
      intro x y hxy
      have he (a : A) : sq.lift (F.i a) = a := value_eq sq.fac_left a
      have h : F.p (F.i x) ≤ F.p (F.i y) := by
        change (F.i ≫ F.p) x ≤ (F.i ≫ F.p) y
        rwa [F.fac]
      have h' := sq.lift.hom.monotone (F.hp h)
      rwa [he, he] at h'
    · intro A B f hf X Y i hi
      exact lifting_of_surj_emb i f hi hf
  llp := by
    apply le_antisymm
    · intro A B f hf
      obtain ⟨F⟩ := second_factor f
      have sq : CommSq F.i f F.p (𝟙 B) := ⟨by rw [Category.comp_id, F.fac]⟩
      haveI := (hf F.p F.hp).sq_hasLift sq
      intro b
      obtain ⟨a, ha⟩ := F.hi (sq.lift b)
      refine ⟨a, ?_⟩
      calc
        f a = F.p (F.i a) := (value_eq F.fac a).symm
        _ = F.p (sq.lift b) := congrArg (fun z => F.p z) ha
        _ = b := value_eq sq.fac_right b
    · intro A B f hf X Y p hp
      exact lifting_of_surj_emb f p hf hp
  hasFactorization := ⟨second_factor⟩

end OMA.S_mo_369270

theorem OMA.solution : type_of% @OMA.S_mo_369270.main := by
  exact ⟨OMA.S_mo_369270.first_wfs, OMA.S_mo_369270.second_wfs,
    fun he hm _ _ sq => OMA.S_mo_369270.unique_diagonal he hm sq⟩
