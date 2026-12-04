import OMAStatements.S_mo_472677
import Mathlib

namespace OMA.Aux_mo_472677
open CategoryTheory CategoryTheory.Limits HomologicalComplex

variable {C : Type*} [Category C] [Abelian C] (E : C)

lemma rel01 : (ComplexShape.up ℤ).Rel 0 1 := by simp

noncomputable abbrev X2 : CochainComplex C ℤ := double (𝟙 E) (rel01)
noncomputable abbrev X1 : CochainComplex C ℤ := (single C (ComplexShape.up ℤ) 1).obj E
noncomputable abbrev X3 : CochainComplex C ℤ := (single C (ComplexShape.up ℤ) 0).obj E

noncomputable def F : X1 E ⟶ X2 E :=
  mkHomFromSingle (doubleXIso₁ (𝟙 E) rel01 (by decide)).inv
    (fun k _ => by rw [double_d_eq_zero₀ _ _ _ _ (by decide)]; simp)

noncomputable def G : X2 E ⟶ X3 E :=
  mkHomToSingle (doubleXIso₀ (𝟙 E) rel01).hom
    (fun k _ => by rw [double_d_eq_zero₁ _ _ _ _ (by decide)]; simp)

lemma FG : F E ≫ G E = 0 := by
  refine HomologicalComplex.hom_ext _ _ (fun i => ?_)
  rw [comp_f, zero_f]
  by_cases h : i = 1
  · subst h
    exact (isZero_single_obj_X _ _ _ _ (by decide)).eq_of_tgt _ _
  · exact (isZero_single_obj_X _ _ _ _ h).eq_of_src _ _

noncomputable def S : ShortComplex (CochainComplex C ℤ) := ShortComplex.mk (F E) (G E) (FG E)

lemma F_f1 : (F E).f 1 = (singleObjXSelf (ComplexShape.up ℤ) 1 E).hom ≫ (doubleXIso₁ (𝟙 E) rel01 (by decide)).inv := by
  simp [F]

lemma G_f0 : (G E).f 0 = (doubleXIso₀ (𝟙 E) rel01).hom ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 E).inv := by
  simp [G]

lemma S_shortExact : (S E).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro i
  by_cases h0 : i = 0
  · subst h0
    have hz : IsZero ((X1 E).X 0) := isZero_single_obj_X _ _ _ _ (by decide)
    haveI : IsIso ((G E).f 0) := by rw [G_f0]; infer_instance
    haveI : Mono ((F E).f 0) := ⟨fun _ _ _ => hz.eq_of_tgt _ _⟩
    refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
    · exact (ShortComplex.exact_iff_mono _ (hz.eq_of_src _ _)).2 (inferInstance : Mono ((G E).f 0))
    · exact (inferInstance : Mono ((F E).f 0))
    · exact (inferInstance : Epi ((G E).f 0))
  · by_cases h1 : i = 1
    · subst h1
      have hz : IsZero ((X3 E).X 1) := isZero_single_obj_X _ _ _ _ (by decide)
      haveI : IsIso ((F E).f 1) := by rw [F_f1]; infer_instance
      haveI : Epi ((G E).f 1) := ⟨fun _ _ _ => hz.eq_of_src _ _⟩
      refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
      · exact (ShortComplex.exact_iff_epi _ (hz.eq_of_tgt _ _)).2 (inferInstance : Epi ((F E).f 1))
      · exact (inferInstance : Mono ((F E).f 1))
      · exact (inferInstance : Epi ((G E).f 1))
    · have h1z : IsZero ((X1 E).X i) := isZero_single_obj_X _ _ _ _ h1
      have h2z : IsZero ((X2 E).X i) := isZero_double_X _ _ _ h0 h1
      have h3z : IsZero ((X3 E).X i) := isZero_single_obj_X _ _ _ _ h0
      refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
      · exact ShortComplex.exact_of_isZero_X₂ _ h2z
      · exact ⟨fun _ _ _ => h1z.eq_of_tgt _ _⟩
      · exact ⟨fun _ _ _ => h3z.eq_of_src _ _⟩


lemma inj_of_zero {X : C} (h : IsZero X) : Injective X :=
  Injective.of_iso (h.iso (isZero_zero C)).symm inferInstance

lemma inj1 [Injective E] (n : ℤ) : Injective ((X1 E).X n) := by
  by_cases h : n = 1
  · subst h; exact Injective.of_iso (singleObjXIsoOfEq _ 1 E 1 rfl).symm ‹_›
  · exact inj_of_zero (isZero_single_obj_X _ _ _ _ h)

lemma inj3 [Injective E] (n : ℤ) : Injective ((X3 E).X n) := by
  by_cases h : n = 0
  · subst h; exact Injective.of_iso (singleObjXIsoOfEq _ 0 E 0 rfl).symm ‹_›
  · exact inj_of_zero (isZero_single_obj_X _ _ _ _ h)

lemma inj2 [Injective E] (n : ℤ) : Injective ((X2 E).X n) := by
  by_cases h0 : n = 0
  · subst h0; exact Injective.of_iso (doubleXIso₀ (𝟙 E) rel01).symm ‹_›
  · by_cases h1 : n = 1
    · subst h1; exact Injective.of_iso (doubleXIso₁ (𝟙 E) rel01 (by decide)).symm ‹_›
    · exact inj_of_zero (isZero_double_X _ _ _ h0 h1)

lemma bdd1 (n : ℤ) (h : n < 0 ∨ 1 < n) : IsZero ((X1 E).X n) :=
  isZero_single_obj_X _ _ _ _ (by omega)
lemma bdd3 (n : ℤ) (h : n < 0 ∨ 1 < n) : IsZero ((X3 E).X n) :=
  isZero_single_obj_X _ _ _ _ (by omega)
lemma bdd2 (n : ℤ) (h : n < 0 ∨ 1 < n) : IsZero ((X2 E).X n) :=
  isZero_double_X _ _ _ (by omega) (by omega)

lemma key (hE : ¬ IsZero E) (s0 : (X3 E).X 0 ⟶ (X2 E).X 0)
    (h2 : s0 ≫ (G E).f 0 = 𝟙 _) (h3 : s0 ≫ (X2 E).d 0 1 = 0) : False := by
  have : IsIso ((X2 E).d 0 1) := by
    rw [double_d _ _ (by decide)]; infer_instance
  have h4 : s0 = 0 := by
    have h5 : s0 ≫ (X2 E).d 0 1 = 0 ≫ (X2 E).d 0 1 := by rw [h3, zero_comp]
    exact (cancel_mono _).1 h5
  rw [h4, zero_comp] at h2
  have hz : IsZero ((X3 E).X 0) := by
    rw [IsZero.iff_id_eq_zero]; exact h2.symm
  exact hE (IsZero.of_iso hz (singleObjXIsoOfEq _ 0 E 0 rfl).symm)

lemma no_splitting (hE : ¬ IsZero E) (σ : (S E).Splitting) : False := by
  have h1 : σ.s ≫ G E = 𝟙 _ := σ.s_g
  have h2 : σ.s.f 0 ≫ (G E).f 0 = 𝟙 _ := congrArg (fun φ => HomologicalComplex.Hom.f φ 0) h1
  have h3 : σ.s.f 0 ≫ (X2 E).d 0 1 = 0 := by
    have := σ.s.comm 0 1
    change σ.s.f 0 ≫ (X2 E).d 0 1 = (X3 E).d 0 1 ≫ σ.s.f 1 at this
    have hd : (X3 E).d 0 1 = 0 := by simp
    rw [hd] at this
    exact this.trans (zero_comp)
  exact key E hE _ h2 h3

end OMA.Aux_mo_472677

namespace OMA.Aux_mo_472677
open CategoryTheory CategoryTheory.Limits HomologicalComplex
abbrev V := FGModuleCat.{0} ℚ

lemma ofHom_hom {X Y : V} (l : X.obj →ₗ[ℚ] Y.obj) : (FGModuleCat.ofHom l).hom.hom = l := rfl

lemma mono_inj {X Y : V} (f : X ⟶ Y) [Mono f] : Function.Injective f.hom.hom := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  let g : FGModuleCat.of ℚ ℚ ⟶ X := FGModuleCat.ofHom (LinearMap.toSpanSingleton ℚ X x)
  have hg : g.hom.hom 1 = x := by
    change (LinearMap.toSpanSingleton ℚ X x) 1 = x
    simp
  have h1 : g ≫ f = 0 ≫ f := by
    rw [zero_comp]
    apply FGModuleCat.hom_ext
    ext
    change f.hom.hom (g.hom.hom 1) = (0 : Y.obj)
    rw [hg]; exact hx
  have h2 : g = 0 := (cancel_mono f).1 h1
  rw [← hg, h2]
  rfl

lemma left_inv {X Y : V} (f : X ⟶ Y) [Mono f] : ∃ l : Y ⟶ X, f ≫ l = 𝟙 X := by
  obtain ⟨l, hl⟩ := LinearMap.exists_leftInverse_of_injective f.hom.hom
    (LinearMap.ker_eq_bot.2 (mono_inj f))
  refine ⟨FGModuleCat.ofHom l, ?_⟩
  apply FGModuleCat.hom_ext
  exact hl

def E0 : PUnit.{1} ⥤ V := (Functor.const PUnit).obj (FGModuleCat.of ℚ ℚ)

lemma E0_inj : Injective E0 := by
  refine ⟨fun {X Y} g f hf => ?_⟩
  haveI : Mono (f.app PUnit.unit) := inferInstance
  obtain ⟨l, hl⟩ := left_inv (f.app PUnit.unit)
  refine ⟨{ app := fun k => by cases k; exact l ≫ g.app PUnit.unit, naturality := ?_ }, ?_⟩
  · rintro ⟨⟩ ⟨⟩ φ
    have : φ = 𝟙 _ := Subsingleton.elim _ _
    subst this
    simp
  · ext ⟨⟩
    simp [← Category.assoc, hl]

lemma E0_ne : ¬ IsZero E0 := by
  intro h
  have h1 : IsZero (FGModuleCat.of ℚ ℚ) :=
    Functor.map_isZero ((evaluation _ _).obj PUnit.unit) h
  have h2 := (IsZero.iff_id_eq_zero _).1 h1
  have h3 := congrArg (fun φ => φ.hom.hom 1) h2
  exact one_ne_zero h3

end OMA.Aux_mo_472677

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_472677.main) := by
  intro h
  haveI := OMA.Aux_mo_472677.E0_inj
  obtain ⟨σ⟩ := h PUnit ℚ (OMA.Aux_mo_472677.S OMA.Aux_mo_472677.E0)
    (OMA.Aux_mo_472677.S_shortExact _)
    ⟨0, 1, fun n hn => OMA.Aux_mo_472677.bdd1 _ n hn⟩
    ⟨0, 1, fun n hn => OMA.Aux_mo_472677.bdd2 _ n hn⟩
    ⟨0, 1, fun n hn => OMA.Aux_mo_472677.bdd3 _ n hn⟩
    (fun n => OMA.Aux_mo_472677.inj1 _ n)
    (fun n => OMA.Aux_mo_472677.inj2 _ n)
    (fun n => OMA.Aux_mo_472677.inj3 _ n)
  exact OMA.Aux_mo_472677.no_splitting _ OMA.Aux_mo_472677.E0_ne σ
