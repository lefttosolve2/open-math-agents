import OMAStatements.S_mo_481366

/-!
Proof by Lozio.

Stonean evaluation preserves the allowed tests and jointly reflects
them. For the converse use the indiscrete topology followed by passage
to a condensed set. This fully faithful right adjoint preserves all the
limits in question. Epimorphisms of sets split, so it preserves them too.
-/

open CategoryTheory CategoryTheory.Limits Opposite OMA.S_mo_481366

namespace Lozio

universe u v w

variable {D : Type v} [Category.{w} D] {P : Conditions.{u,v,w} D}

section

variable {C E : Type*} [Category* C] [Category* E]

lemma mapBelow (H : C ⥤ E)
    (he : ∀ {A B : C} (p : A ⟶ B), Epi p → Epi (H.map p))
    {X Y Z : C} {f : X ⟶ Z} {g : Y ⟶ Z} (h : ImageBelow f g) :
    ImageBelow (H.map f) (H.map g) := by
  obtain ⟨R,p,q,hp,eq⟩ := h
  refine ⟨H.obj R,H.map p,H.map q,he p hp,?_⟩
  rw [← H.map_comp, ← H.map_comp, eq]

lemma pullbackEpi {X Y Z R : C} {f : X ⟶ Z} {g : Y ⟶ Z} {p : R ⟶ X} {q : R ⟶ Y}
    (b : IsPullback p q f g) (h : ImageBelow f g) : Epi p := by
  obtain ⟨W,a,d,ha,eq⟩ := h
  have : Epi (b.lift a d eq ≫ p) := by rw [b.lift_fst]; exact ha
  exact epi_of_epi (b.lift a d eq) p

lemma push (H : C ⥤ E) [PreservesLimitsOfSize.{u+1,u+1} H] [H.PreservesMonomorphisms]
    (he : ∀ {A B : C} (p : A ⟶ B), Epi p → Epi (H.map p))
    (F : D ⥤ C) (h : Models P F) : Models P (F ⋙ H) := by
  obtain ⟨eq,hm,hq,hi,hc⟩ := h
  refine ⟨fun f g hfg => congrArg H.map (eq f g hfg), ?_,
    fun f hf => he _ (hq f hf), fun f g hfg => mapBelow H he (hi f g hfg), ?_⟩
  · intro X Y f hf
    have := hm f hf
    exact H.map_mono (F.map f)
  · intro I cat K c h
    obtain ⟨l⟩ := hc c h
    exact ⟨isLimitOfPreserves H l⟩

end

lemma setBelow {X Y Z : Type (u+1)} (f : X ⟶ Z) (g : Y ⟶ Z) :
    ImageBelow f g ↔ ∀ x, ∃ y, f x = g y := by
  constructor
  · rintro ⟨R,p,q,hp,h⟩ x
    obtain ⟨r,rfl⟩ := (epi_iff_surjective p).mp hp x
    exact ⟨q r, ConcreteCategory.congr_hom h r⟩
  · intro h
    choose r hr using h
    exact ⟨X, 𝟙 X, ↾r, inferInstance, ConcreteCategory.hom_ext _ _ hr⟩

noncomputable abbrev restrictStonean :
    CondensedSet.{u} ⥤ Stonean.{u}ᵒᵖ ⥤ Type (u+1) :=
  (Condensed.StoneanCompHaus.equivalence _).inverse ⋙ sheafToPresheaf _ _

noncomputable abbrev sections (S : Stonean.{u}ᵒᵖ) :=
  restrictStonean ⋙ (evaluation _ _).obj S

lemma epiSections {X Y : CondensedSet.{u}} (p : X ⟶ Y) :
    Epi p ↔ ∀ S, Epi ((sections S).map p) := by
  rw [CondensedSet.epi_iff_surjective_on_stonean]
  constructor
  · intro h S
    exact (epi_iff_surjective _).mpr (h S.unop)
  · intro h S
    exact (epi_iff_surjective _).mp (h (op S))

lemma belowSections {X Y Z : CondensedSet.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) :
    ImageBelow f g ↔ ∀ S, ImageBelow ((sections S).map f) ((sections S).map g) := by
  constructor
  · intro h S
    exact mapBelow (sections S) (fun p hp => (epiSections p).mp hp S) h
  · intro h
    refine ⟨pullback f g, pullback.fst f g, pullback.snd f g, ?_, pullback.condition⟩
    apply (epiSections _).mpr
    intro S
    exact pullbackEpi ((sections S).map_isPullback (IsPullback.of_hasPullback f g)) (h S)

lemma testSections (F : D ⥤ CondensedSet.{u}) :
    Models P F ↔ ∀ S, Models P (F ⋙ sections S) := by
  constructor
  · intro h S
    exact push (sections S) (fun p hp => (epiSections p).mp hp S) F h
  · intro h
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro X Y f g hfg
      apply restrictStonean.map_injective
      apply NatTrans.ext
      funext S
      exact (h S).1 f g hfg
    · intro X Y f hf
      apply restrictStonean.mono_of_mono_map
      exact (NatTrans.mono_iff_mono_app _).mpr (fun S => (h S).2.1 f hf)
    · intro X Y f hf
      exact (epiSections _).mpr (fun S => (h S).2.2.1 f hf)
    · intro X Y Z f g hfg
      exact (belowSections _ _).mpr (fun S => (h S).2.2.2.1 f g hfg)
    · intro I cat K c hc
      refine ⟨isLimitOfReflects restrictStonean (evaluationJointlyReflectsLimits _ ?_)⟩
      intro S
      exact ((h S).2.2.2.2 c hc).some

noncomputable abbrev indiscrete : Type (u+1) ⥤ CondensedSet.{u} :=
  TopCat.trivial ⋙ topCatToCondensedSet

noncomputable def indAdj :
    condensedSetToTopCat.{u} ⋙ forget TopCat ⊣ indiscrete :=
  CondensedSet.topCatAdjunction.comp TopCat.adj₂

noncomputable def indFullyFaithful : indiscrete.{u}.FullyFaithful := by
  have : IsIso indAdj.{u}.counit := by
    apply (NatTrans.isIso_iff_isIso_app _).mpr
    intro X
    exact (isIso_iff_bijective _).mpr
      (CondensedSet.topCatAdjunctionCounit_bijective (TopCat.trivial.obj X))
  exact indAdj.fullyFaithfulROfIsIsoCounit

lemma indEpi {X Y : Type (u+1)} (f : X ⟶ Y) (h : Epi f) : Epi (indiscrete.map f) := by
  have : IsSplitEpi f := (isSplitEpi_iff_surjective f).mpr ((epi_iff_surjective f).mp h)
  infer_instance

lemma testIndiscrete (F : D ⥤ Type (u+1)) :
    Models P F ↔ Models P (F ⋙ indiscrete) := by
  have : indiscrete.{u}.IsRightAdjoint := indAdj.isRightAdjoint
  have : indiscrete.{u}.Full := indFullyFaithful.full
  have : indiscrete.{u}.Faithful := indFullyFaithful.faithful
  constructor
  · exact push indiscrete indEpi F
  · rintro ⟨eq,hm,hq,hi,hc⟩
    refine ⟨fun f g h => indiscrete.map_injective (eq f g h),
      fun f hf => indiscrete.mono_of_mono_map (hm f hf),
      fun f hf => indiscrete.epi_of_epi_map (hq f hf), ?_, ?_⟩
    · intro X Y Z f g hfg
      refine ⟨pullback (F.map f) (F.map g), pullback.fst _ _, pullback.snd _ _,
        ?_, pullback.condition⟩
      apply indiscrete.epi_of_epi_map
      exact pullbackEpi
        (indiscrete.map_isPullback (IsPullback.of_hasPullback (F.map f) (F.map g))) (hi f g hfg)
    · intro I cat K c h
      exact ⟨isLimitOfReflects indiscrete (hc c h).some⟩

end Lozio

open Lozio

theorem OMA.solution : type_of% @OMA.S_mo_481366.main := by
  intro D _
  constructor
  · intro P Q
    constructor
    · intro h F hF
      exact (testSections F).mpr (fun S => h _ ((testSections F).mp hF S))
    · intro h F hF
      exact (testIndiscrete F).mpr (h _ ((testIndiscrete F).mp hF))
  · intro X Y Z f g
    rw [belowSections]
    constructor
    · intro h S
      exact (setBelow _ _).mp (h (op S))
    · intro h S
      exact (setBelow _ _).mpr (h S.unop)
