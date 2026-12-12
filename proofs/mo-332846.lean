import OMAStatements.S_mo_332846
import Mathlib

-- Problem: mo-332846
-- Upstream: https://mathoverflow.net/questions/332846
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
open CochainComplex.HomComplex


namespace OMA.Aux_mo_332846

open CategoryTheory.Limits CategoryTheory.MorphismProperty CategoryTheory.Category
open CategoryTheory.IsGrothendieckAbelian
open scoped ZeroObject

universe w v u

noncomputable section

variable {C : Type u} [Category.{v} C] [Abelian C]

private def zeroArrow (C : Type u) [Category.{v} C] [Abelian C] : C ⥤ Arrow C where
  obj X := Arrow.mk (0 : X ⟶ (0 : C))
  map {X Y} f := Arrow.homMk' (f := (0 : X ⟶ (0 : C)))
    (g := (0 : Y ⟶ (0 : C))) f (𝟙 _) (by simp)
  map_id X := by ext <;> simp
  map_comp f g := by ext <;> simp

section

variable [IsGrothendieckAbelian.{w} C]

private abbrev factor (C : Type u) [Category.{v} C] [Abelian C]
    [IsGrothendieckAbelian.{w} C] :=
  functorialFactorizationData (monomorphisms C) (monomorphisms C).rlp

private abbrev embed : C ⥤ Arrow C where
  obj X := Arrow.mk ((factor C).i.app ((zeroArrow C).obj X))
  map {X Y} f := Arrow.homMk'
    (f := (factor C).i.app ((zeroArrow C).obj X))
    (g := (factor C).i.app ((zeroArrow C).obj Y))
    f ((factor C).Z.map ((zeroArrow C).map f))
    ((factor C).i.naturality ((zeroArrow C).map f))
  map_id X := by
    apply Arrow.hom_ext
    · rfl
    · change (factor C).Z.map ((zeroArrow C).map (𝟙 X)) = 𝟙 _
      rw [(zeroArrow C).map_id, (factor C).Z.map_id]
  map_comp f g := by
    apply Arrow.hom_ext
    · rfl
    · change (factor C).Z.map ((zeroArrow C).map (f ≫ g)) =
        (factor C).Z.map ((zeroArrow C).map f) ≫ (factor C).Z.map ((zeroArrow C).map g)
      rw [(zeroArrow C).map_comp, (factor C).Z.map_comp]

private abbrev stage : ℕ → C ⥤ Arrow C
  | 0 => embed
  | n + 1 => stage n ⋙ coker C ⋙ embed

private abbrev term (X : C) (n : ℕ) := ((stage (C := C) n).obj X).right

private abbrev incl (X : C) (n : ℕ) := ((stage (C := C) n).obj X).hom

private lemma mono_incl (X : C) (n : ℕ) : Mono (incl X n) := by
  cases n
  · exact (factor C).hi ((zeroArrow C).obj X)
  · exact (factor C).hi ((zeroArrow C).obj ((coker C).obj ((stage (C := C) _).obj X)))

private lemma injective_term (X : C) (n : ℕ) : Injective (term X n) := by
  cases n
  · exact inferInstanceAs (Injective (monoMapFactorizationDataRlp (0 : X ⟶ 0)).Z)
  · exact inferInstanceAs (Injective (monoMapFactorizationDataRlp
      (0 : (coker C).obj ((stage (C := C) _).obj X) ⟶ 0)).Z)

private def delta (X : C) (n : ℕ) : term X n ⟶ term X (n + 1) :=
  cokernel.π (incl X n) ≫ incl X (n + 1)

private lemma incl_delta (X : C) (n : ℕ) : incl X n ≫ delta X n = 0 := by
  exact (Category.assoc (incl X n) (cokernel.π (incl X n)) (incl X (n + 1))).symm.trans
    ((congrArg (fun f => f ≫ incl X (n + 1)) (cokernel.condition (incl X n))).trans
      zero_comp)

private lemma delta_delta (X : C) (n : ℕ) : delta X n ≫ delta X (n + 1) = 0 := by
  exact (Category.assoc (cokernel.π (incl X n)) (incl X (n + 1)) (delta X (n + 1))).trans
    ((congrArg (fun f => cokernel.π (incl X n) ≫ f) (incl_delta X (n + 1))).trans
      comp_zero)

private abbrev complex (X : C) : CochainComplex C ℕ :=
  CochainComplex.of (term X) (delta X) (delta_delta X)

private lemma exact_incl_delta (X : C) (n : ℕ) :
    (ShortComplex.mk (incl X n) (delta X n) (incl_delta X n)).Exact := by
  let S := ShortComplex.mk (incl X n) (cokernel.π (incl X n)) (cokernel.condition _)
  let T := ShortComplex.mk (incl X n) (delta X n) (incl_delta X n)
  let φ : S ⟶ T :=
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := incl X (n + 1)
      comm₁₂ := by simp [S, T]
      comm₂₃ := by simp [S, T, delta] }
  have : Epi φ.τ₁ := inferInstanceAs (Epi (𝟙 _))
  have : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
  have : Mono φ.τ₃ := mono_incl X (n + 1)
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).1
    (ShortComplex.exact_of_g_is_cokernel S (cokernelIsCokernel _))

private lemma exact_delta_delta (X : C) (n : ℕ) :
    (ShortComplex.mk (delta X n) (delta X (n + 1)) (delta_delta X n)).Exact := by
  let S := ShortComplex.mk (delta X n) (delta X (n + 1)) (delta_delta X n)
  let T := ShortComplex.mk (incl X (n + 1)) (delta X (n + 1)) (incl_delta X (n + 1))
  let φ : S ⟶ T :=
    { τ₁ := cokernel.π (incl X n)
      τ₂ := 𝟙 _
      τ₃ := 𝟙 _
      comm₁₂ := (Category.comp_id (delta X n)).symm
      comm₂₃ := by simp [S, T] }
  have : Epi φ.τ₁ := inferInstanceAs (Epi (cokernel.π (incl X n)))
  have : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
  have : Mono φ.τ₃ := inferInstanceAs (Mono (𝟙 _))
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 (exact_incl_delta X (n + 1))

private def augmentation (X : C) : (CochainComplex.single₀ C).obj X ⟶ complex X :=
  (CochainComplex.fromSingle₀Equiv _ _).symm ⟨incl X 0, by
    exact (congrArg (fun f => incl X 0 ≫ f)
      (CochainComplex.of_d (term X) (delta X) 0)).trans (incl_delta X 0)⟩

private lemma augmentation_zero (X : C) : (augmentation X).f 0 = incl X 0 :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

private def resolution (X : C) : InjectiveResolution X where
  cocomplex := complex X
  ι := augmentation X
  injective := injective_term X
  quasiIso := ⟨fun n => by
    cases n with
    | zero =>
      rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
      · refine (ShortComplex.exact_and_mono_f_iff_of_iso ?_).2
          ⟨exact_incl_delta X 0, mono_incl X 0⟩
        exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          ((Category.id_comp (incl X 0)).trans
            ((augmentation_zero X).symm.trans (Category.comp_id _).symm))
          ((Category.id_comp (delta X 0)).trans
            ((CochainComplex.of_d (term X) (delta X) 0).symm.trans
              (Category.comp_id _).symm))
      all_goals rfl
    | succ n =>
      rw [quasiIsoAt_iff_exactAt]
      · rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 1 + 1) (by simp) (by simp)]
        simpa only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor',
          CochainComplex.of_d] using exact_delta_delta X n
      · apply CochainComplex.exactAt_succ_single_obj⟩

private def resolutionMap {X Y : C} (f : X ⟶ Y) : complex X ⟶ complex Y where
  f n := ((stage n).map f).right
  comm' i j h := by
    change i + 1 = j at h
    subst j
    simp only [CochainComplex.of_d]
    have hp := (coker.π C).naturality ((stage i).map f)
    have hi := Arrow.w ((stage (i + 1)).map f)
    change ((stage i).map f).right ≫ cokernel.π (incl Y i) =
      cokernel.π (incl X i) ≫ (coker C).map ((stage i).map f) at hp
    change (coker C).map ((stage i).map f) ≫ incl Y (i + 1) =
      incl X (i + 1) ≫ ((stage (i + 1)).map f).right at hi
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun k => k ≫ incl Y (i + 1)) hp).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (fun k => cokernel.π (incl X i) ≫ k) hi).trans
            (Category.assoc _ _ _).symm)))

private lemma canonical : OMA.S_mo_332846.Canonical (resolution : ∀ X : C, InjectiveResolution X) := by
  refine ⟨fun f => resolutionMap f, ?_, ?_, ?_, ?_⟩
  · intro X
    apply HomologicalComplex.hom_ext
    intro n
    change ((stage n).map (𝟙 X)).right = 𝟙 (term X n)
    rw [(stage n).map_id]
    rfl
  · intro X Y Z f g
    apply HomologicalComplex.hom_ext
    intro n
    change ((stage n).map (f ≫ g)).right = ((stage n).map f).right ≫ ((stage n).map g).right
    rw [(stage n).map_comp]
    rfl
  · intro X Y f
    refine (InjectiveResolution.Hom.mk (I := resolution X) (I' := resolution Y)
      (f := f) (resolutionMap f) ?_).ι_comp_hom
    change (augmentation X).f 0 ≫ ((stage 0).map f).right =
      ((CochainComplex.single₀ C).map f).f 0 ≫ (augmentation Y).f 0
    simp only [augmentation_zero, CochainComplex.single₀_map_f_zero]
    exact (Arrow.w ((stage 0).map f)).symm
  · intro X Y f J
    refine ⟨InjectiveResolution.desc f J (resolution X),
      InjectiveResolution.desc_commutes f J (resolution X), fun b hb => ⟨?_⟩⟩
    exact InjectiveResolution.descHomotopy f _ b
      (InjectiveResolution.desc_commutes f J (resolution X)) hb

end

end

end OMA.Aux_mo_332846

open OMA.Aux_mo_332846 in
theorem OMA.solution : type_of% @OMA.S_mo_332846.main := by
  intro X
  refine ⟨resolution, canonical, ?_⟩
  intro ℓ hℓ n
  exact ⟨⟨InjectiveResolution.extAddEquivCohomologyClass _⟩,
    ⟨InjectiveResolution.extAddEquivCohomologyClass _⟩⟩
