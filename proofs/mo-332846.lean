import OMAStatements.S_mo_332846

/- Crux. For every category C in any object and morphism universes, if C is
abelian, has limits, enough injectives, and a separator, there exist a functor
M : C ⥤ CochainComplex C ℕ and a natural transformation ι : single₀ C ⟶ M
such that for every F : C and every n : ℕ, (M.obj F).X n is injective,
and for every F : C, ι.app F is a quasi-isomorphism. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OMA.S_mo_332846

universe u v

noncomputable section

namespace FunctorialResolution

section Product

variable {C : Type u} [Category.{v} C] [HasLimits C] (Q : C)

abbrev power : C ⥤ C where
  obj X := ∏ᶜ (fun _ : X ⟶ Q => Q)
  map {X Y} f := Pi.lift (fun g : Y ⟶ Q => Pi.π (fun _ : X ⟶ Q => Q) (f ≫ g))
  map_id X := by
    apply Pi.hom_ext
    intro g
    simp
  map_comp f g := by
    apply Pi.hom_ext
    intro h
    simp [Category.assoc]

def evaluation : 𝟭 C ⟶ power Q where
  app X := Pi.lift (fun g : X ⟶ Q => g)
  naturality X Y f := by
    apply Pi.hom_ext
    intro g
    simp [power, Category.assoc]

theorem evaluation_mono (hQ : IsCoseparator Q) (X : C) :
    Mono ((evaluation Q).app X) :=
  (isCoseparator_iff_mono Q).mp hQ X

theorem power_injective [Injective Q] (X : C) : Injective ((power Q).obj X) where
  factors g f hf := by
    let h := fun i : X ⟶ Q =>
      Injective.factorThru (g ≫ Pi.π (fun _ : X ⟶ Q => Q) i) f
    refine ⟨Pi.lift h, Pi.hom_ext _ _ (fun i => ?_)⟩
    rw [Category.assoc, Pi.lift_π]
    exact Injective.comp_factorThru _ _

end Product

section Complex

variable {C : Type u} [Category.{v} C] [Abelian C] {E : C ⥤ C} (e : 𝟭 C ⟶ E)

abbrev step : C ⥤ C where
  obj X := cokernel (e.app X)
  map f := cokernel.map _ _ f (E.map f) (e.naturality f).symm
  map_id X := by
    apply (cancel_epi (cokernel.π (e.app X))).1
    simp
  map_comp {X Y Z} f g := by
    apply (cancel_epi (cokernel.π (e.app X))).1
    simp [Category.assoc]

abbrev stages : ℕ → C ⥤ C
  | 0 => 𝟭 C
  | n + 1 => stages n ⋙ step e

theorem step_π_map {X Y : C} (f : X ⟶ Y) :
    cokernel.π (e.app X) ≫ (step e).map f = E.map f ≫ cokernel.π (e.app Y) :=
  cokernel.π_desc _ _ _

def differential (X : C) (n : ℕ) :
    E.obj ((stages e n).obj X) ⟶ E.obj ((stages e (n + 1)).obj X) :=
  cokernel.π (e.app ((stages e n).obj X)) ≫ e.app ((stages e (n + 1)).obj X)

theorem differential_sq (X : C) (n : ℕ) :
    differential e X n ≫ differential e X (n + 1) = 0 := by
  unfold differential
  simp only [Category.assoc, cokernel.condition_assoc, zero_comp, comp_zero]

abbrev complex (X : C) : CochainComplex C ℕ :=
  CochainComplex.of (fun n => E.obj ((stages e n).obj X)) (differential e X)
    (differential_sq e X)

theorem complex_d (X : C) (n : ℕ) :
    (complex e X).d n (n + 1) = differential e X n :=
  CochainComplex.of_d (fun i => E.obj ((stages e i).obj X)) (differential e X) n

abbrev complexFunctor : C ⥤ CochainComplex C ℕ where
  obj := complex e
  map f := CochainComplex.ofHom (fun n => E.map ((stages e n).map f)) (by
    intro n
    simp only [CochainComplex.of_d, differential]
    have h := e.naturality ((stages e (n + 1)).map f)
    change (stages e (n + 1)).map f ≫ _ = _ at h
    rw [Category.assoc, ← h]
    change E.map _ ≫ _ ≫ _ = _ ≫ (step e).map ((stages e n).map f) ≫ _
    rw [← Category.assoc, ← Category.assoc, step_π_map])
  map_id X := by
    apply HomologicalComplex.hom_ext
    intro n
    change E.map ((stages e n).map (𝟙 X)) = 𝟙 _
    simp
  map_comp f g := by
    apply HomologicalComplex.hom_ext
    intro n
    change E.map ((stages e n).map (f ≫ g)) = E.map _ ≫ E.map _
    simp

def augmentationComponent (X : C) : (CochainComplex.single₀ C).obj X ⟶ complex e X :=
  (CochainComplex.fromSingle₀Equiv (complex e X) X).symm
    ⟨e.app X, by
      rw [complex_d]
      change e.app X ≫ cokernel.π (e.app X) ≫ _ = 0
      rw [cokernel.condition_assoc, zero_comp]⟩

theorem augmentationComponent_f_zero (X : C) :
    (augmentationComponent e X).f 0 = e.app X := by
  unfold augmentationComponent
  rw [CochainComplex.fromSingle₀Equiv_symm_apply_f_zero]

abbrev augmentation : CochainComplex.single₀ C ⟶ complexFunctor e where
  app := augmentationComponent e
  naturality X Y f := by
    apply HomologicalComplex.from_single_hom_ext (j := 0)
    change ((CochainComplex.single₀ C).map f).f 0 ≫ (augmentationComponent e Y).f 0 =
      (augmentationComponent e X).f 0 ≫ E.map f
    rw [CochainComplex.single₀_map_f_zero, augmentationComponent_f_zero, augmentationComponent_f_zero]
    exact e.naturality f

theorem exactFactors {A B A' T' : C} (f : A ⟶ B)
    (p : A' ⟶ A) [Epi p] (m : cokernel f ⟶ T') [Mono m]
    (z : (p ≫ f) ≫ (cokernel.π f ≫ m) = 0) :
    (ShortComplex.mk _ _ z).Exact := by
  rw [ShortComplex.exact_iff_mono_cokernel_desc]
  change Mono (cokernel.desc (p ≫ f) (cokernel.π f ≫ m) z)
  have h : cokernel.desc (p ≫ f) (cokernel.π f ≫ m) z = (cokernelEpiComp p f).hom ≫ m := by
    rw [← cancel_epi (cokernel.π (p ≫ f))]
    simp [cokernelEpiComp]
  rw [h]
  infer_instance

theorem augmentation_quasiIso (he : ∀ X, Mono (e.app X)) (X : C) :
    QuasiIso ((augmentation e).app X) := by
  constructor
  intro n
  cases n with
  | zero =>
    rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros _ rfl rfl
      ((complex e X).shape 0 0 (by simp))]
    simp only [HomologicalComplex.shortComplexFunctor'_map_τ₂,
      HomologicalComplex.shortComplexFunctor'_obj_g, augmentationComponent_f_zero, complexFunctor]
    refine ⟨?_, he X⟩
    have : Mono (e.app ((stages e 1).obj X)) := he _
    have h := exactFactors (e.app X) (𝟙 X) (e.app ((stages e 1).obj X))
      (by rw [Category.id_comp, cokernel.condition_assoc, zero_comp])
    refine ShortComplex.exact_of_iso ?_ h
    refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
    · change 𝟙 X ≫ e.app X = (𝟙 X ≫ e.app X) ≫ 𝟙 _
      rw [Category.comp_id]
    · change 𝟙 _ ≫ (complex e X).d 0 1 = differential e X 0 ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id]
      exact complex_d e X 0
  | succ n =>
    rw [quasiIsoAt_iff_exactAt _ _ (CochainComplex.exactAt_succ_single_obj _ _)]
    change (complex e X).ExactAt (n + 1)
    rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 1 + 1) (by simp) (by simp)]
    have : Mono (e.app ((stages e (n + 1 + 1)).obj X)) := he _
    simpa only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor',
      CochainComplex.of_d, differential] using
      (exactFactors (e.app ((stages e (n + 1)).obj X))
        (cokernel.π (e.app ((stages e n).obj X))) (e.app ((stages e (n + 1 + 1)).obj X))
        (differential_sq e X n))

end Complex

end FunctorialResolution

private theorem existsFunctorialResolution (C : Type u) [Category.{v} C] [Abelian C]
    [HasLimits C] [EnoughInjectives C] [HasSeparator C] :
    ∃ (M : C ⥤ CochainComplex C ℕ) (ι : CochainComplex.single₀ C ⟶ M),
      (∀ F n, Injective ((M.obj F).X n)) ∧
      (∀ F, QuasiIso (ι.app F)) := by
  obtain ⟨Q, hQ, hC⟩ :=
    Abelian.has_injective_coseparator (separator C) (isSeparator_separator C)
  have : Injective Q := hQ
  let e := FunctorialResolution.evaluation Q
  refine ⟨FunctorialResolution.complexFunctor e, FunctorialResolution.augmentation e, ?_, ?_⟩
  · intro F n
    exact FunctorialResolution.power_injective Q ((FunctorialResolution.stages e n).obj F)
  · exact FunctorialResolution.augmentation_quasiIso e
      (FunctorialResolution.evaluation_mono Q hC)

theorem OMA.solution : type_of% @OMA.S_mo_332846.main := by
  intro X
  obtain ⟨M, ι, hI, hQ⟩ := existsFunctorialResolution (Coeff X)
  let R (F : Coeff X) : InjectiveResolution F :=
    { cocomplex := M.obj F
      injective := hI F
      ι := ι.app F
      quasiIso := hQ F }
  refine ⟨R, ?_, ?_⟩
  · refine ⟨fun f => M.map f, M.map_id, M.map_comp, ?_, ?_⟩
    · intro F G f
      exact (ι.naturality f).symm
    · intro F G f J
      refine ⟨InjectiveResolution.desc f J (R F), InjectiveResolution.desc_commutes f J (R F),
        ?_⟩
      intro b hb
      exact ⟨InjectiveResolution.descHomotopy f _ b (InjectiveResolution.desc_commutes f J (R F)) hb⟩
  · intro ℓ hℓ n
    exact ⟨⟨(R (integral X ℓ)).extAddEquivCohomologyClass⟩,
      ⟨(R (rational X ℓ)).extAddEquivCohomologyClass⟩⟩
