import OMAStatements.S_mo_504729

/-!
Counterexample adapted from Jason Starr's response to MathOverflow 504729
(https://mathoverflow.net/questions/504729). Over Spec ℤ, glue the two open
charts D(x) and D(1 - x) in Spec (ℤ[x] / (2 * x * (1 - x))). Their overlap
identifies the two generic sections and agrees on the open part of the
special affine line. The sections agree over D(2), and their points over 2
are distinct.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Polynomial

namespace MO504729

noncomputable section

open WidePushoutShape

variable {S W : Scheme} {U : Bool → Scheme} (j : ∀ i, W ⟶ U i)
variable [∀ i, IsOpenImmersion (j i)]

abbrev diagram : WidePushoutShape Bool ⥤ Scheme := wideSpan W U j

instance spanMapsOpen {i₁ i₂ : WidePushoutShape Bool} (g : i₁ ⟶ i₂) :
    IsOpenImmersion ((diagram j).map g) := by
  change WidePushoutShape.Hom i₁ i₂ at g
  cases g with
  | id =>
    change IsOpenImmersion (𝟙 ((diagram j).obj i₁))
    infer_instance
  | init i => exact inferInstanceAs (IsOpenImmersion (j i))

abbrev glued : Scheme := colimit (diagram j)

abbrev chart (i : Bool) : U i ⟶ glued j := colimit.ι (diagram j) (some i)

def projection (k : ∀ i, U i ⟶ S) (h : j false ≫ k false = j true ≫ k true) :
    glued j ⟶ S :=
  colimit.desc (diagram j) <| mkCocone (j false ≫ k false) k (by
    intro i
    cases i
    · rfl
    · exact h.symm)

lemma chart_projection (k : ∀ i, U i ⟶ S) (h : j false ≫ k false = j true ≫ k true)
    (i : Bool) : chart j i ≫ projection j k h = k i := by
  exact colimit.ι_desc _ _

lemma cover (x : glued j) : ∃ (i : Bool) (y : U i), chart j i y = x := by
  obtain ⟨_ | i, y, hy⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (diagram j) x
  · refine ⟨false, j false y, ?_⟩
    change (colimit.ι (diagram j) (some false)) (((diagram j).map (.init false)) y) = x
    rw [← Scheme.Hom.comp_apply, colimit.w]
    exact hy
  · exact ⟨i, y, hy⟩

lemma distinct_charts {x₀ : U false} {x₁ : U true} (hx : x₀ ∉ Set.range (j false)) :
    chart j false x₀ ≠ chart j true x₁ := by
  intro he
  obtain ⟨_ | i, f, g, y, hf, hg⟩ :=
    (Scheme.IsLocallyDirected.ι_eq_ι_iff (diagram j)).mp he
  · change WidePushoutShape.Hom (none : WidePushoutShape Bool) (some false) at f
    cases f
    exact hx ⟨y, hf⟩
  · cases i
    · change WidePushoutShape.Hom (some false : WidePushoutShape Bool) (some true) at g
      cases g
    · change WidePushoutShape.Hom (some true : WidePushoutShape Bool) (some false) at f
      cases f

lemma notSeparated_of_distinct_agree {S' V : Scheme} [IsReduced S']
    {f g : S' ⟶ glued j} (d : V ⟶ S') [IsDominant d]
    (he : d ≫ f = d ≫ g) (hne : f ≠ g) : ¬ (glued j).IsSeparated := by
  intro hi
  exact hne (AlgebraicGeometry.ext_of_isDominant d he)

end

end MO504729

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

namespace MO504729

variable {X Y Z : Scheme} (f : X ⟶ Z) (g : Y ⟶ Z)

@[simp] lemma desc_inl_apply (x : X) :
    (coprod.desc f g) ((coprod.inl : X ⟶ X ⨿ Y) x) = f x := by
  rw [← Scheme.Hom.comp_apply, coprod.inl_desc]

@[simp] lemma desc_inr_apply (y : Y) :
    (coprod.desc f g) ((coprod.inr : Y ⟶ X ⨿ Y) y) = g y := by
  rw [← Scheme.Hom.comp_apply, coprod.inr_desc]

lemma coprod_range : Set.range (coprod.desc f g) = Set.range f ∪ Set.range g := by
  ext z
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨x | x, rfl⟩ := (coprodMk X Y).surjective y
    · exact Or.inl ⟨x, by rw [coprodMk_inl, desc_inl_apply]⟩
    · exact Or.inr ⟨x, by rw [coprodMk_inr, desc_inr_apply]⟩
  · rintro (⟨x, rfl⟩ | ⟨x, rfl⟩)
    · exact ⟨(coprod.inl : X ⟶ X ⨿ Y) x, desc_inl_apply f g x⟩
    · exact ⟨(coprod.inr : Y ⟶ X ⨿ Y) x, desc_inr_apply f g x⟩

lemma coprod_open [IsOpenImmersion f] [IsOpenImmersion g]
    (h : Disjoint (Set.range f) (Set.range g)) : IsOpenImmersion (coprod.desc f g) := by
  let j := coprod.desc f g
  have hl (x : X) : j ((coprod.inl : X ⟶ X ⨿ Y) x) = f x := desc_inl_apply f g x
  have hr (y : Y) : j ((coprod.inr : Y ⟶ X ⨿ Y) y) = g y := desc_inr_apply f g y
  change IsOpenImmersion j
  rw [IsOpenImmersion.iff_isIso_stalkMap]
  constructor
  · rw [isOpenEmbedding_iff_continuous_injective_isOpenMap]
    refine ⟨j.continuous, ?_, ?_⟩
    · intro p q he
      obtain ⟨x | x, rfl⟩ := (coprodMk X Y).surjective p <;>
        obtain ⟨y | y, rfl⟩ := (coprodMk X Y).surjective q
      · simp only [coprodMk_inl, hl] at he ⊢
        rw [f.isOpenEmbedding.injective he]
      · simp only [coprodMk_inl, coprodMk_inr, hl, hr] at he
        exact False.elim (Set.disjoint_left.mp h ⟨x, rfl⟩ ⟨y, he.symm⟩)
      · simp only [coprodMk_inl, coprodMk_inr, hl, hr] at he
        exact False.elim (Set.disjoint_left.mp h ⟨y, rfl⟩ ⟨x, he⟩)
      · simp only [coprodMk_inr, hr] at he ⊢
        rw [g.isOpenEmbedding.injective he]
    · intro s hs
      have he : j '' s = f '' ((coprod.inl : X ⟶ X ⨿ Y) ⁻¹' s) ∪
          g '' ((coprod.inr : Y ⟶ X ⨿ Y) ⁻¹' s) := by
        ext z
        constructor
        · rintro ⟨p, hp, rfl⟩
          obtain ⟨x | x, rfl⟩ := (coprodMk X Y).surjective p
          · rw [coprodMk_inl, hl]
            rw [coprodMk_inl] at hp
            exact Or.inl ⟨x, hp, rfl⟩
          · rw [coprodMk_inr, hr]
            rw [coprodMk_inr] at hp
            exact Or.inr ⟨x, hp, rfl⟩
        · rintro (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
          · exact ⟨(coprod.inl : X ⟶ X ⨿ Y) x, hx, hl x⟩
          · exact ⟨(coprod.inr : Y ⟶ X ⨿ Y) y, hy, hr y⟩
      rw [he]
      exact (f.isOpenEmbedding.isOpenMap _ (hs.preimage (coprod.inl : X ⟶ X ⨿ Y).continuous)).union
        (g.isOpenEmbedding.isOpenMap _ (hs.preimage (coprod.inr : Y ⟶ X ⨿ Y).continuous))
  · intro p
    obtain ⟨x | x, rfl⟩ := (coprodMk X Y).surjective p
    · rw [coprodMk_inl]
      have hopen : IsOpenImmersion ((coprod.inl : X ⟶ X ⨿ Y) ≫ j) := by
        change IsOpenImmersion (coprod.inl ≫ coprod.desc f g)
        rw [coprod.inl_desc]
        infer_instance
      have : IsIso (j.stalkMap ((coprod.inl : X ⟶ X ⨿ Y) x) ≫ (coprod.inl : X ⟶ X ⨿ Y).stalkMap x) := by
        rw [← Scheme.Hom.stalkMap_comp]
        exact (IsOpenImmersion.iff_isIso_stalkMap.mp hopen).2 x
      exact IsIso.of_isIso_comp_right _ ((coprod.inl : X ⟶ X ⨿ Y).stalkMap x)
    · rw [coprodMk_inr]
      have hopen : IsOpenImmersion ((coprod.inr : Y ⟶ X ⨿ Y) ≫ j) := by
        change IsOpenImmersion (coprod.inr ≫ coprod.desc f g)
        rw [coprod.inr_desc]
        infer_instance
      have : IsIso (j.stalkMap ((coprod.inr : Y ⟶ X ⨿ Y) x) ≫ (coprod.inr : Y ⟶ X ⨿ Y).stalkMap x) := by
        rw [← Scheme.Hom.stalkMap_comp]
        exact (IsOpenImmersion.iff_isIso_stalkMap.mp hopen).2 x
      exact IsIso.of_isIso_comp_right _ ((coprod.inr : Y ⟶ X ⨿ Y).stalkMap x)

end MO504729

open AlgebraicGeometry CategoryTheory
open scoped Polynomial

namespace MO504729

noncomputable section

def relation : ℤ[X] := Polynomial.C 2 * Polynomial.X * (1 - Polynomial.X)

abbrev I : Ideal ℤ[X] := Ideal.span {relation}
abbrev A := ℤ[X] ⧸ I
abbrev q : ℤ[X] →+* A := Ideal.Quotient.mk I
abbrev z : ℤ →+* A := q.comp Polynomial.C
abbrev x : A := q Polynomial.X

def factor : Bool → A
  | false => x
  | true => 1 - x

def value : Bool → ℤ
  | false => 1
  | true => 0

lemma relation_zero : z 2 * x * (1 - x) = 0 := by
  simpa only [relation, map_mul, map_sub, map_one, RingHom.comp_apply] using
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self relation) :
      q relation = 0)

def evaluation (i : Bool) : A →+* ℤ :=
  Ideal.Quotient.lift I (Polynomial.evalRingHom (value i)) (by
    have h : I ≤ RingHom.ker (Polynomial.evalRingHom (value i)) := by
      rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      cases i <;> simp [relation, value]
    exact fun f hf => RingHom.mem_ker.mp (h hf))

@[simp] lemma evaluation_q (i : Bool) (f : ℤ[X]) :
    evaluation i (q f) = Polynomial.eval (value i) f := rfl

@[simp] lemma evaluation_z (i : Bool) (n : ℤ) : evaluation i (z n) = n := by
  simp [z]

@[simp] lemma evaluation_factor (i : Bool) : evaluation i (factor i) = 1 := by
  cases i <;> simp [factor, value]

@[simp] lemma evaluation_x (i : Bool) : evaluation i x = value i := by simp

abbrev genericRing := Localization.Away (2 : ℤ)
abbrev genericMap : ℤ →+* genericRing := algebraMap ℤ genericRing
abbrev genericFactor (i : Bool) := z 2 * factor i
abbrev localized (i : Bool) := Localization.Away (genericFactor i)
abbrev localMap (i : Bool) : A →+* localized i := algebraMap A (localized i)

def localEval (i : Bool) : localized i →+* genericRing :=
  IsLocalization.Away.lift (genericFactor i) (g := genericMap.comp (evaluation i)) (by
    change IsUnit (genericMap (evaluation i (z 2 * factor i)))
    simpa only [map_mul, evaluation_z, evaluation_factor, mul_one] using
      IsLocalization.Away.algebraMap_isUnit (S := genericRing) (2 : ℤ))

lemma localTwoIsUnit (i : Bool) : IsUnit (localMap i (z 2)) := by
  have h := IsLocalization.Away.algebraMap_isUnit (S := localized i) (genericFactor i)
  exact (IsUnit.mul_iff.mp (by simpa only [map_mul] using h)).1

lemma localFactorIsUnit (i : Bool) : IsUnit (localMap i (factor i)) := by
  have h := IsLocalization.Away.algebraMap_isUnit (S := localized i) (genericFactor i)
  exact (IsUnit.mul_iff.mp (by simpa only [map_mul] using h)).2

def localConst (i : Bool) : genericRing →+* localized i :=
  IsLocalization.Away.lift (2 : ℤ) (g := (localMap i).comp z) (localTwoIsUnit i)

lemma local_x (i : Bool) : localMap i x = (value i : localized i) := by
  have h := congrArg (localMap i) relation_zero
  simp only [map_mul, map_sub, map_one, map_zero] at h
  have h' : localMap i x * (1 - localMap i x) = 0 :=
    (localTwoIsUnit i).mul_left_cancel (by rw [← mul_assoc, mul_zero, h])
  cases i
  · have hx : IsUnit (localMap false x) := localFactorIsUnit false
    have hz : 1 - localMap false x = 0 := hx.mul_left_cancel (by rw [mul_zero, h'])
    simpa [value] using (sub_eq_zero.mp hz).symm
  · have hx : IsUnit (1 - localMap true x) := by simpa [factor] using localFactorIsUnit true
    have hz : localMap true x = 0 := hx.mul_right_cancel (by rw [zero_mul, h'])
    simpa [value] using hz

lemma const_eval (i : Bool) : (localConst i).comp (localEval i) = RingHom.id (localized i) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (genericFactor i))
  apply Ideal.Quotient.ringHom_ext
  apply Polynomial.ringHom_ext
  · intro p
    simp [localEval, localConst]
  · simp [localEval, localConst, local_x]

lemma eval_const (i : Bool) : (localEval i).comp (localConst i) = RingHom.id genericRing := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (2 : ℤ))
  ext n
  simp [localEval, localConst]

def localEquiv (i : Bool) : localized i ≃+* genericRing :=
  RingEquiv.ofRingHom (localEval i) (localConst i) (eval_const i) (const_eval i)

end

end MO504729

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace MO504729

noncomputable section

abbrev base := Spec (.of ℤ)
abbrev ambient := Spec (.of A)
abbrev generic := Spec (.of genericRing)
abbrev projAmbient : ambient ⟶ base := Spec.map (CommRingCat.ofHom z)
abbrev evalSpec (i : Bool) : base ⟶ ambient := Spec.map (CommRingCat.ofHom (evaluation i))

abbrev invert {R : Type} [CommRing R] (r : R) :
    Spec (.of (Localization.Away r)) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r)))

abbrev genericBase : generic ⟶ base := invert (2 : ℤ)
abbrev principal (a : A) : ambient.Opens := PrimeSpectrum.basicOpen a
abbrev U (i : Bool) : Scheme := principal (factor i)
abbrev uι (i : Bool) : U i ⟶ ambient := (principal (factor i)).ι
abbrev projU (i : Bool) : U i ⟶ base := uι i ≫ projAmbient

abbrev overlapFactor : A := x * (1 - x)
abbrev special : Scheme := principal overlapFactor
abbrev specialι : special ⟶ ambient := (principal overlapFactor).ι

set_option maxHeartbeats 900000 in
lemma gen_to_ambient (i : Bool) :
    genericBase ≫ evalSpec i = Spec.map (localEquiv i).toCommRingCatIso.hom ≫
      invert (genericFactor i) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  change genericMap.comp (evaluation i) = (localEval i).comp (localMap i)
  symm
  exact IsLocalization.Away.lift_comp (genericFactor i) _

instance (i : Bool) : IsOpenImmersion (genericBase ≫ evalSpec i) := by
  rw [gen_to_ambient]; infer_instance

lemma gen_range (i : Bool) : Set.range (genericBase ≫ evalSpec i) =
    (principal (genericFactor i) : Set ambient) := by
  rw [gen_to_ambient]
  change Set.range ((invert (genericFactor i)) ∘
    (Spec.map (localEquiv i).toCommRingCatIso.hom)) = _
  have hs : Function.Surjective (Spec.map (localEquiv i).toCommRingCatIso.hom) :=
    (Spec.map (localEquiv i).toCommRingCatIso.hom).homeomorph.surjective
  rw [Set.range_comp, Set.range_eq_univ.mpr hs, Set.image_univ]
  exact PrimeSpectrum.localization_away_comap_range _ _

lemma section_range (i : Bool) : Set.range (evalSpec i) ⊆ Set.range (uι i) := by
  rintro _ ⟨s, rfl⟩
  rw [Scheme.Opens.range_ι]
  change evaluation i (factor i) ∉ s.asIdeal
  rw [evaluation_factor]
  exact fun h => s.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h isUnit_one)

lemma special_range (i : Bool) : Set.range specialι ⊆ Set.range (uι i) := by
  simp only [Scheme.Opens.range_ι]
  cases i
  · exact PrimeSpectrum.basicOpen_mul_le_left x (1 - x)
  · exact PrimeSpectrum.basicOpen_mul_le_right x (1 - x)

abbrev sectionU (i : Bool) : base ⟶ U i :=
  IsOpenImmersion.lift (uι i) (evalSpec i) (section_range i)
abbrev genericU (i : Bool) : generic ⟶ U i := genericBase ≫ sectionU i
abbrev specialU (i : Bool) : special ⟶ U i :=
  IsOpenImmersion.lift (uι i) specialι (special_range i)

@[simp] lemma sectionU_ι (i : Bool) : sectionU i ≫ uι i = evalSpec i :=
  IsOpenImmersion.lift_fac _ _ _

@[simp] lemma specialU_ι (i : Bool) : specialU i ≫ uι i = specialι :=
  IsOpenImmersion.lift_fac _ _ _

@[simp] lemma sectionU_proj (i : Bool) : sectionU i ≫ projU i = 𝟙 base := by
  change sectionU i ≫ uι i ≫ projAmbient = _
  rw [← Category.assoc, sectionU_ι, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.ext (evaluation_z i)

instance (i : Bool) : IsOpenImmersion (genericU i) := by
  have : IsOpenImmersion (genericU i ≫ uι i) := by
    rw [Category.assoc, sectionU_ι]; infer_instance
  exact IsOpenImmersion.of_comp _ (uι i)

instance (i : Bool) : IsOpenImmersion (specialU i) := by
  have : IsOpenImmersion (specialU i ≫ uι i) := by rw [specialU_ι]; infer_instance
  exact IsOpenImmersion.of_comp _ (uι i)

lemma generic_special_disjoint (i : Bool) :
    Disjoint (Set.range (genericU i)) (Set.range (specialU i)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
  have hg : uι i (genericU i a) ∈ Set.range (genericBase ≫ evalSpec i) := by
    refine ⟨a, ?_⟩
    rw [← Scheme.Hom.comp_apply, Category.assoc, sectionU_ι]
  have hs : uι i (genericU i a) ∈ Set.range specialι := by
    exact ⟨b, by rw [← hb, ← Scheme.Hom.comp_apply, specialU_ι]⟩
  rw [gen_range] at hg
  change _ ∈ PrimeSpectrum.basicOpen (z 2 * factor i) at hg
  rw [PrimeSpectrum.basicOpen_mul] at hg
  rw [Scheme.Opens.range_ι] at hs
  change _ ∈ PrimeSpectrum.basicOpen (x * (1 - x)) at hs
  rw [PrimeSpectrum.basicOpen_mul] at hs
  let p := uι i (genericU i a)
  have hn2 : z 2 ∉ p.asIdeal := hg.1
  have hnx : x ∉ p.asIdeal := hs.1
  have hn1x : 1 - x ∉ p.asIdeal := hs.2
  exact ((p.isPrime.mul_mem_iff_mem_or_mem.mp (show z 2 * x * (1 - x) ∈ p.asIdeal by
    rw [relation_zero]; exact p.asIdeal.zero_mem)).elim
    (fun ht => (p.isPrime.mul_mem_iff_mem_or_mem.mp ht).elim hn2 hnx) hn1x)

abbrev common := generic ⨿ special
abbrev join (i : Bool) : common ⟶ U i := coprod.desc (genericU i) (specialU i)
instance (i : Bool) : IsOpenImmersion (join i) :=
  coprod_open _ _ (generic_special_disjoint i)

lemma compatible : join false ≫ projU false = join true ≫ projU true := by
  apply coprod.hom_ext
  · simp only [join, coprod.inl_desc_assoc, genericU, Category.assoc, sectionU_proj]
  · simp only [join, coprod.inr_desc_assoc]
    simp only [projU, ← Category.assoc, specialU_ι]

abbrev answer := glued join
abbrev projectionToBase : answer ⟶ base := projection join projU compatible
abbrev sectionAnswer (i : Bool) : base ⟶ answer := sectionU i ≫ chart join i

end

end MO504729

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Polynomial

namespace MO504729

noncomputable section

variable (K : Type) [CommRing K]

abbrev coefficientMap : ℤ →+* K := Int.castRingHom K

lemma specializationDesc (h : (2 : K) = 0) :
    I ≤ RingHom.ker (Polynomial.mapRingHom (coefficientMap K)) := by
  rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
  simp only [relation, Polynomial.coe_mapRingHom, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_X, Polynomial.map_sub, Polynomial.map_one]
  have h' : coefficientMap K 2 = 0 := by simpa using h
  rw [h', map_zero, zero_mul, zero_mul]

def specialize (h : (2 : K) = 0) : A →+* K[X] :=
  Ideal.Quotient.lift I (Polynomial.mapRingHom (coefficientMap K))
    fun _ hp => RingHom.mem_ker.mp (specializationDesc K h hp)

@[simp] lemma specialize_q (h : (2 : K) = 0) (p : ℤ[X]) :
    specialize K h (q p) = p.map (coefficientMap K) := rfl

@[simp] lemma specialize_x (h : (2 : K) = 0) : specialize K h x = Polynomial.X := by simp

@[simp] lemma specialize_z (h : (2 : K) = 0) (n : ℤ) :
    specialize K h (z n) = Polynomial.C (coefficientMap K n) := by simp [z]

lemma polynomialPushout (h : (2 : K) = 0) :
    IsPushout (CommRingCat.ofHom z) (CommRingCat.ofHom (coefficientMap K))
      (CommRingCat.ofHom (specialize K h)) (CommRingCat.ofHom Polynomial.C) := by
  apply IsPushout.mk'
  · apply CommRingCat.hom_ext
    apply RingHom.ext
    exact specialize_z K h
  · intro T f g ha hb
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · intro c
      exact congrArg (fun m : CommRingCat.of K ⟶ T => m.hom c) hb
    · have hs := congrArg (fun m : CommRingCat.of A ⟶ T => m.hom x) ha
      change f.hom (specialize K h x) = g.hom (specialize K h x) at hs
      rwa [specialize_x] at hs
  · intro T f g hfg
    let F := Polynomial.eval₂RingHom g.hom (f.hom x)
    refine ⟨CommRingCat.ofHom F, ?_, ?_⟩
    · apply CommRingCat.hom_ext
      apply Ideal.Quotient.ringHom_ext
      apply Polynomial.ringHom_ext
      · intro n
        change F (specialize K h (q (Polynomial.C n))) = f.hom (q (Polynomial.C n))
        simp only [specialize_q, Polynomial.map_C, F, Polynomial.coe_eval₂RingHom,
          Polynomial.eval₂_C]
        exact congrArg (fun m : CommRingCat.of ℤ ⟶ T => m.hom n) hfg.symm
      · simp [F]
    · apply CommRingCat.hom_ext
      exact Polynomial.eval₂RingHom_comp_C _ _

abbrev line (K : Type) [CommRing K] := Spec (.of K[X])

theorem affineLinePullback (h : (2 : K) = 0) :
    IsPullback (Spec.map (CommRingCat.ofHom (specialize K h)))
      (Spec.map (CommRingCat.ofHom Polynomial.C))
      (Spec.map (CommRingCat.ofHom z)) (Spec.map (CommRingCat.ofHom (coefficientMap K))) :=
  AlgebraicGeometry.isPullback_SpecMap_of_isPushout _ _ _ _ (polynomialPushout K h)

end

end MO504729

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Polynomial

namespace MO504729

noncomputable section

abbrev genericToAnswer : generic ⟶ answer := genericU false ≫ chart join false

instance chart_open (i : Bool) : IsOpenImmersion (chart join i) := by
  change IsOpenImmersion (colimit.ι (diagram join) (some i))
  infer_instance

instance : IsOpenImmersion genericToAnswer := by
  change IsOpenImmersion (genericU false ≫ chart join false)
  infer_instance

lemma genericBase_range : Set.range genericBase =
    (PrimeSpectrum.basicOpen (2 : ℤ) : Set (PrimeSpectrum ℤ)) :=
  PrimeSpectrum.localization_away_comap_range genericRing (2 : ℤ)

lemma chart_join (i : Bool) : join i ≫ chart join i = colimit.ι (diagram join) none :=
  colimit.w (diagram join) (.init i)

lemma genericToAnswer_eq (i : Bool) : genericU i ≫ chart join i = genericToAnswer := by
  have hi := chart_join i
  have h0 := chart_join false
  have h := congrArg (fun f : common ⟶ answer => (coprod.inl : generic ⟶ common) ≫ f)
    (hi.trans h0.symm)
  simpa only [← Category.assoc, join, coprod.inl_desc] using h

lemma agrees_on_generic : genericBase ≫ sectionAnswer false = genericBase ≫ sectionAnswer true :=
  (Category.assoc genericBase _ _).symm.trans (genericToAnswer_eq true).symm |>.trans
    (Category.assoc genericBase _ _)

@[simp] lemma generic_proj : genericToAnswer ≫ projectionToBase = genericBase := by
  simp only [genericToAnswer, genericU, Category.assoc, chart_projection, sectionU_proj, Category.comp_id]

abbrev prime2 : base := (Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod 2))))
  (IsLocalRing.closedPoint (ZMod 2))

lemma two_mem_prime2 : (2 : ℤ) ∈ prime2.asIdeal := by
  change (Int.castRingHom (ZMod 2)) 2 ∈ (IsLocalRing.closedPoint (ZMod 2)).asIdeal
  have hz : (Int.castRingHom (ZMod 2)) 2 = 0 := by decide
  rw [hz]
  exact Ideal.zero_mem _

lemma section_outside_join : sectionU false prime2 ∉ Set.range (join false) := by
  rw [coprod_range]
  rintro (⟨a, ha⟩ | ⟨b, hb⟩)
  · have he : genericBase a = prime2 := by
      apply_fun projU false at ha
      change ((genericBase ≫ sectionU false) ≫ projU false) a = (sectionU false ≫ projU false) prime2 at ha
      simp only [Category.assoc, sectionU_proj, Category.comp_id] at ha
      exact ha
    have hg : prime2 ∈ Set.range genericBase := ⟨a, he⟩
    have hng : (2 : ℤ) ∉ prime2.asIdeal := by
      rw [genericBase_range] at hg
      exact hg
    exact hng two_mem_prime2
  · have hs : evalSpec false prime2 ∈ Set.range specialι := by
      refine ⟨b, ?_⟩
      calc
        specialι b = (specialU false ≫ uι false) b := by rw [specialU_ι]
        _ = uι false (sectionU false prime2) := congrArg (uι false) hb
        _ = evalSpec false prime2 := congrArg (fun f : base ⟶ ambient => f prime2) (sectionU_ι false)
    rw [Scheme.Opens.range_ι] at hs
    change evaluation false (x * (1 - x)) ∉ prime2.asIdeal at hs
    simp [value] at hs

lemma distinct_sections : sectionAnswer false ≠ sectionAnswer true := by
  intro h
  apply distinct_charts join section_outside_join
  exact congrArg (fun f : base ⟶ answer => f prime2) h

instance generic_dominant : IsDominant genericBase := by
  rw [isDominant_iff]
  change Dense (Set.range genericBase)
  rw [genericBase_range]
  apply (PrimeSpectrum.basicOpen (2 : ℤ)).isOpen.dense
  refine ⟨⟨⊥, Ideal.isPrime_bot⟩, ?_⟩
  change (2 : ℤ) ∉ (⊥ : Ideal ℤ)
  simp

lemma not_separated : ¬ answer.IsSeparated :=
  notSeparated_of_distinct_agree join genericBase agrees_on_generic distinct_sections

abbrev answerCover : answer.OpenCover where
  I₀ := Bool
  X := U
  f := chart join
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨fun a => by simpa [Set.mem_range] using cover join a, chart_open⟩

instance (i : Bool) : IsAffine (U i) := IsAffineOpen.Spec_basicOpen (R := .of A) (factor i)

instance (i : Bool) : IsLocallyNoetherian (U i) :=
  isLocallyNoetherian_of_isOpenImmersion (uι i)

instance : IsNoetherian answer := by
  have hi : ∀ i, IsAffine (answerCover.X i) := fun i => inferInstanceAs (IsAffine (U i))
  apply (isNoetherian_iff_of_finite_affine_openCover (𝒰 := answerCover)).mpr
  intro i
  exact IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top (U i)⟩

instance : LocallyOfFiniteType projAmbient := by
  apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
  change z.FiniteType
  apply RingHom.FiniteType.comp_surjective (f := Polynomial.C)
  · exact RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType ℤ ℤ[X])
  · exact Ideal.Quotient.mk_surjective

instance : LocallyOfFiniteType projectionToBase := by
  have hi : ∀ i, IsAffine (answerCover.X i) := fun i => inferInstanceAs (IsAffine (U i))
  apply HasRingHomProperty.of_source_openCover (P := @LocallyOfFiniteType) answerCover
  intro i
  change (chart join i ≫ projectionToBase).appTop.hom.FiniteType
  rw [chart_projection]
  exact HasRingHomProperty.appTop (P := @LocallyOfFiniteType) _ (by infer_instance)

end

end MO504729

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace MO504729

noncomputable section

lemma generic_range (a : answer) :
    a ∈ Set.range genericToAnswer ↔ (2 : ℤ) ∉ (projectionToBase a).asIdeal := by
  constructor
  · rintro ⟨a, rfl⟩
    have h : projectionToBase (genericToAnswer a) ∈ Set.range genericBase := by
      refine ⟨a, ?_⟩
      rw [← Scheme.Hom.comp_apply, generic_proj]
    rw [genericBase_range] at h
    exact h
  · intro ha
    obtain ⟨i, y, rfl⟩ := cover join a
    rw [← Scheme.Hom.comp_apply, chart_projection] at ha
    change z 2 ∉ (uι i y).asIdeal at ha
    have hfactor : factor i ∉ (uι i y).asIdeal := y.2
    have h : uι i y ∈ Set.range (genericBase ≫ evalSpec i) := by
      rw [gen_range]
      change z 2 * factor i ∉ (uι i y).asIdeal
      exact fun hp => (uι i y).isPrime.mul_mem_iff_mem_or_mem.mp hp |>.elim ha hfactor
    obtain ⟨a, ha⟩ := h
    have hs : genericU i a = y := by
      apply (uι i).isOpenEmbedding.injective
      rw [← Scheme.Hom.comp_apply, Category.assoc, sectionU_ι]
      exact ha
    refine ⟨a, ?_⟩
    rw [← genericToAnswer_eq i, Scheme.Hom.comp_apply, hs]

def genericFiberIso (s : base) (h : (2 : ℤ) ∉ s.asIdeal) :
    projectionToBase.fiber s ≅ Spec (base.residueField s) := by
  let k := base.fromSpecResidueField s
  have hk : Set.range k ⊆ Set.range genericBase := by
    intro y hy
    rw [Scheme.range_fromSpecResidueField] at hy
    rw [Set.mem_singleton_iff] at hy
    rwa [hy, genericBase_range]
  let t := IsOpenImmersion.lift genericBase k hk
  have ht : t ≫ genericBase = k := IsOpenImmersion.lift_fac _ _ _
  have hc : (t ≫ genericToAnswer) ≫ projectionToBase = (𝟙 _) ≫ k := by
    rw [Category.assoc, generic_proj, ht, Category.id_comp]
  let invMap := pullback.lift (t ≫ genericToAnswer) (𝟙 _) hc
  let p : pullback projectionToBase k ⟶ Spec (base.residueField s) := pullback.snd _ _
  let a : pullback projectionToBase k ⟶ answer := pullback.fst _ _
  have ha : Set.range a ⊆ Set.range genericToAnswer := by
    intro y hy
    rw [generic_range]
    change y ∈ Set.range (projectionToBase.fiberι s) at hy
    rw [Scheme.Hom.range_fiberι, Set.mem_preimage, Set.mem_singleton_iff] at hy
    rwa [hy]
  let b := IsOpenImmersion.lift genericToAnswer a ha
  have hb : b ≫ genericToAnswer = a := IsOpenImmersion.lift_fac _ _ _
  have he : p ≫ t = b := by
    rw [← cancel_mono genericBase, Category.assoc, ht, ← generic_proj,
      ← Category.assoc, hb]
    exact (Scheme.Hom.fiber_fac projectionToBase s).symm
  refine ⟨p, invMap, ?_, ?_⟩
  · apply pullback.hom_ext
    · change (p ≫ invMap) ≫ a = (𝟙 _) ≫ a
      rw [Category.id_comp, Category.assoc]
      change p ≫ (invMap ≫ pullback.fst _ _) = a
      rw [pullback.lift_fst, ← Category.assoc, he, hb]
    · change (p ≫ invMap) ≫ p = (𝟙 _) ≫ p
      rw [Category.id_comp, Category.assoc]
      change p ≫ (invMap ≫ pullback.snd _ _) = p
      rw [pullback.lift_snd, Category.comp_id]
  · exact pullback.lift_snd _ _ _

end

end MO504729

open AlgebraicGeometry CategoryTheory Topology TopologicalSpace

namespace MO504729

lemma isIso_of_cover {X Y : Scheme} (𝒰 : X.OpenCover) (f : X ⟶ Y)
    (hf : ∀ i, IsOpenImmersion (𝒰.f i ≫ f)) (hinj : Function.Injective f)
    (hsurj : Function.Surjective f) : IsIso f := by
  have hOpen : topologically IsOpenMap f :=
    (IsZariskiLocalAtSource.iff_of_openCover (P := topologically IsOpenMap) 𝒰).2
      (fun i => by
        let _ := hf i
        exact (𝒰.f i ≫ f).isOpenEmbedding.isOpenMap)
  have : IsOpenImmersion f := by
    rw [IsOpenImmersion.iff_isIso_stalkMap]
    refine ⟨isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr ⟨f.continuous, hinj, hOpen⟩, ?_⟩
    intro x
    obtain ⟨y, hy⟩ := 𝒰.covers x
    have hi := (IsOpenImmersion.iff_isIso_stalkMap.mp (hf (𝒰.idx x))).2 y
    rw [Scheme.Hom.stalkMap_comp] at hi
    rw [← hy]
    let _ : IsIso (f.stalkMap (𝒰.f (𝒰.idx x) y) ≫ (𝒰.f (𝒰.idx x)).stalkMap y) := hi
    exact IsIso.of_isIso_comp_right _ ((𝒰.f (𝒰.idx x)).stalkMap y)
  apply isIso_of_isOpenImmersion_of_opensRange_eq_top
  apply Opens.ext
  exact Set.range_eq_univ.mpr hsurj

end MO504729

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Polynomial

namespace MO504729

noncomputable section

variable (s : base)

abbrev K := (base.residueField s : Type)
abbrev point := base.fromSpecResidueField s

lemma point_spec : point s = Spec.map (CommRingCat.ofHom (coefficientMap (K s))) := by
  change (Spec (.of ℤ)).fromSpecResidueField s = _
  rw [← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField (.of ℤ) s,
    ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact Subsingleton.elim _ _

lemma characteristic (hs : (2 : ℤ) ∈ s.asIdeal) : (2 : K s) = 0 := by
  have : s.asIdeal.IsPrime := s.isPrime
  have hcast : algebraMap ℤ s.asIdeal.ResidueField 2 = 0 :=
    Ideal.algebraMap_residueField_eq_zero.mpr hs
  let e := (Scheme.Spec.residueFieldIso (.of ℤ) s).inv.hom
  calc
    (2 : K s) = e (algebraMap ℤ s.asIdeal.ResidueField 2) := by
      rw [show algebraMap ℤ s.asIdeal.ResidueField 2 = (2 : s.asIdeal.ResidueField) from
        map_natCast _ 2]
      exact (map_natCast e 2).symm
    _ = 0 := (congrArg e hcast).trans (map_zero e)

abbrev specialLine := line (K s)
abbrev lineToPoint : specialLine s ⟶ Spec (base.residueField s) :=
  Spec.map (CommRingCat.ofHom Polynomial.C)

variable (h : (2 : K s) = 0)

abbrev lineToAmbient : specialLine s ⟶ ambient := Spec.map (CommRingCat.ofHom (specialize (K s) h))

lemma line_square : IsPullback (lineToPoint s) (lineToAmbient s h) (point s) projAmbient := by
  rw [point_spec]
  exact (affineLinePullback (K s) h).flip

instance : IsPreimmersion (lineToAmbient s h) :=
  MorphismProperty.of_isPullback (line_square s h)
    (inferInstanceAs (IsPreimmersion (base.fromSpecResidueField s)))

abbrev lineOpen (i : Bool) : (specialLine s).Opens := (lineToAmbient s h) ⁻¹ᵁ principal (factor i)
abbrev lineChart (i : Bool) : Scheme := lineOpen s h i
abbrev lineChartι (i : Bool) : lineChart s h i ⟶ specialLine s := (lineOpen s h i).ι

lemma lineOpen_cover (y : specialLine s) : ∃ i, y ∈ lineOpen s h i := by
  by_cases hx : x ∈ (lineToAmbient s h y).asIdeal
  · refine ⟨true, ?_⟩
    change 1 - x ∉ (lineToAmbient s h y).asIdeal
    intro h₁
    have ha := (lineToAmbient s h y).asIdeal.add_mem h₁ hx
    rw [sub_add_cancel] at ha
    exact (lineToAmbient s h y).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ ha isUnit_one)
  · exact ⟨false, hx⟩

abbrev lineCover : (specialLine s).OpenCover where
  I₀ := Bool
  X := lineChart s h
  f := lineChartι s h
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨?_, fun i => inferInstanceAs (IsOpenImmersion (lineChartι s h i))⟩
    intro y
    obtain ⟨i, hy⟩ := lineOpen_cover s h y
    exact ⟨i, ⟨⟨y, hy⟩, rfl⟩⟩

lemma lineChart_range (i : Bool) :
    Set.range (lineChartι s h i ≫ lineToAmbient s h) ⊆ Set.range (uι i) := by
  intro y hy
  obtain ⟨p, rfl⟩ := hy
  rw [Scheme.Opens.range_ι]
  exact p.2

def lineChartToU (i : Bool) : lineChart s h i ⟶ U i :=
  IsOpenImmersion.lift (uι i) (lineChartι s h i ≫ lineToAmbient s h) (lineChart_range s h i)

@[simp] lemma lineChartToU_fac (i : Bool) :
    lineChartToU s h i ≫ uι i = lineChartι s h i ≫ lineToAmbient s h :=
  IsOpenImmersion.lift_fac _ _ _

lemma lineChart_square (i : Bool) :
    IsPullback (lineChartι s h i) (lineChartToU s h i) (lineToAmbient s h) (uι i) := by
  refine (IsOpenImmersion.isPullback (lineChartToU s h i) (lineChartι s h i) (uι i)
    (lineToAmbient s h) (lineChartToU_fac s h i).symm ?_).flip
  simp only [Scheme.Opens.opensRange_ι]

abbrev P := projectionToBase.fiber s
abbrev Pι := projectionToBase.fiberι s
abbrev Ppoint := projectionToBase.fiberToSpecResidueField s

def lineChartToP (i : Bool) : lineChart s h i ⟶ P s :=
  pullback.lift (lineChartToU s h i ≫ chart join i) (lineChartι s h i ≫ lineToPoint s) (by
    rw [Category.assoc, chart_projection, lineToPoint]
    exact ((lineChart_square s h i).paste_horiz (line_square s h)).w.symm)

@[simp] lemma lineChartToP_ι (i : Bool) :
    lineChartToP s h i ≫ Pι s = lineChartToU s h i ≫ chart join i :=
  pullback.lift_fst _ _ _

@[simp] lemma lineChartToP_point (i : Bool) :
    lineChartToP s h i ≫ Ppoint s = lineChartι s h i ≫ lineToPoint s :=
  pullback.lift_snd _ _ _

lemma lineChartToP_square (i : Bool) :
    IsPullback (lineChartToP s h i) (lineChartToU s h i) (Pι s) (chart join i) := by
  apply IsPullback.of_right (h₁₂ := Ppoint s) (v₁₃ := point s) (h₂₂ := projectionToBase)
  · rw [lineChartToP_point, chart_projection]
    exact (lineChart_square s h i).paste_horiz (line_square s h)
  · exact lineChartToP_ι s h i
  · exact (IsPullback.of_hasPullback projectionToBase (point s)).flip

instance (i : Bool) : IsOpenImmersion (lineChartToP s h i) :=
  MorphismProperty.of_isPullback (lineChartToP_square s h i).flip (chart_open i)

end

end MO504729

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace MO504729

noncomputable section

variable (s : base) (h : (2 : K s) = 0)

lemma special_to_answer (i j : Bool) : specialU i ≫ chart join i = specialU j ≫ chart join j := by
  have he := (chart_join i).trans (chart_join j).symm
  have hc := congrArg (fun f : common ⟶ answer => (coprod.inr : special ⟶ common) ≫ f) he
  simpa only [← Category.assoc, join, coprod.inr_desc] using hc

lemma cross_compatible {T : Scheme} {i j : Bool} (hij : i ≠ j)
    (a : T ⟶ lineChart s h i) (b : T ⟶ lineChart s h j)
    (he : a ≫ lineChartι s h i = b ≫ lineChartι s h j) :
    a ≫ lineChartToP s h i = b ≫ lineChartToP s h j := by
  let m := (a ≫ lineChartι s h i) ≫ lineToAmbient s h
  have ha : (a ≫ lineChartToU s h i) ≫ uι i = m := by
    rw [Category.assoc, lineChartToU_fac, ← Category.assoc]
  have hb : (b ≫ lineChartToU s h j) ≫ uι j = m := by
    rw [Category.assoc, lineChartToU_fac, ← Category.assoc, ← he]
  have hm : Set.range m ⊆ Set.range specialι := by
    rintro _ ⟨y, rfl⟩
    have h₀ : factor i ∉ (m y).asIdeal := by
      rw [← ha]
      exact (lineChartToU s h i (a y)).2
    have h₁ : factor j ∉ (m y).asIdeal := by
      rw [← hb]
      exact (lineChartToU s h j (b y)).2
    rw [Scheme.Opens.range_ι]
    change x * (1 - x) ∉ (m y).asIdeal
    intro hn
    have hn' := (m y).isPrime.mul_mem_iff_mem_or_mem.mp hn
    cases i <;> cases j <;> first | exact (hij rfl).elim | exact hn'.elim h₀ h₁ | exact hn'.elim h₁ h₀
  let t := IsOpenImmersion.lift specialι m hm
  have hta : a ≫ lineChartToU s h i = t ≫ specialU i := by
    rw [← cancel_mono (uι i), ha, Category.assoc, specialU_ι]
    exact (IsOpenImmersion.lift_fac _ _ _).symm
  have htb : b ≫ lineChartToU s h j = t ≫ specialU j := by
    rw [← cancel_mono (uι j), hb, Category.assoc, specialU_ι]
    exact (IsOpenImmersion.lift_fac _ _ _).symm
  apply pullback.hom_ext
  · change (a ≫ lineChartToP s h i) ≫ Pι s = (b ≫ lineChartToP s h j) ≫ Pι s
    simp only [Category.assoc, lineChartToP_ι]
    rw [← Category.assoc a, ← Category.assoc b, hta, htb, Category.assoc, Category.assoc,
      special_to_answer i j]
  · change (a ≫ lineChartToP s h i) ≫ Ppoint s = (b ≫ lineChartToP s h j) ≫ Ppoint s
    simp only [Category.assoc, lineChartToP_point]
    rw [← Category.assoc a, ← Category.assoc b, he]

lemma compatible_lineCharts (i j : (lineCover s h).I₀) :
    pullback.fst ((lineCover s h).f i) ((lineCover s h).f j) ≫ lineChartToP s h i =
      pullback.snd _ _ ≫ lineChartToP s h j := by
  change pullback.fst (lineChartι s h i) (lineChartι s h j) ≫ lineChartToP s h i =
    pullback.snd _ _ ≫ lineChartToP s h j
  by_cases hij : i = j
  · subst j
    have he : pullback.fst (lineChartι s h i) (lineChartι s h i) = pullback.snd _ _ :=
      (cancel_mono (lineChartι s h i)).mp pullback.condition
    rw [he]
  · exact cross_compatible s h hij _ _ pullback.condition

abbrev lineToP : specialLine s ⟶ P s :=
  (lineCover s h).glueMorphisms (lineChartToP s h) (compatible_lineCharts s h)

@[simp] lemma lineChartι_toP (i : Bool) :
    lineChartι s h i ≫ lineToP s h = lineChartToP s h i :=
  (lineCover s h).ι_glueMorphisms _ _ i

lemma lineToP_surjective : Function.Surjective (lineToP s h) := by
  intro y
  obtain ⟨i, z, hz⟩ := cover join (Pι s y)
  obtain ⟨q, hq, _⟩ := Scheme.exists_preimage_of_isPullback (lineChartToP_square s h i) y z hz.symm
  refine ⟨lineChartι s h i q, ?_⟩
  rw [← Scheme.Hom.comp_apply, lineChartι_toP]
  exact hq

lemma chart_overlap {a : U false} {b : U true} (he : chart join false a = chart join true b) :
    ∃ c : common, join false c = a ∧ join true c = b := by
  obtain ⟨_ | i, f, g, c, hf, hg⟩ :=
    (Scheme.IsLocallyDirected.ι_eq_ι_iff (diagram join)).mp he
  · change WidePushoutShape.Hom (none : WidePushoutShape Bool) (some false) at f
    change WidePushoutShape.Hom (none : WidePushoutShape Bool) (some true) at g
    cases f
    cases g
    exact ⟨c, hf, hg⟩
  · cases i
    · change WidePushoutShape.Hom (some false : WidePushoutShape Bool) (some true) at g
      cases g
    · change WidePushoutShape.Hom (some true : WidePushoutShape Bool) (some false) at f
      cases f

lemma at_special (y : specialLine s) : (2 : ℤ) ∈ (projAmbient (lineToAmbient s h y)).asIdeal := by
  rw [← Scheme.Hom.comp_apply, ← (line_square s h).w, Scheme.Hom.comp_apply, point_spec]
  change coefficientMap (K s) 2 ∈ (lineToPoint s y).asIdeal
  have htwo : coefficientMap (K s) 2 = 0 := by simpa using h
  rw [htwo]
  exact Ideal.zero_mem _

lemma opposite_equal {a : lineChart s h false} {b : lineChart s h true}
    (he : lineChartToP s h false a = lineChartToP s h true b) :
    lineChartι s h false a = lineChartι s h true b := by
  have hcharts : chart join false (lineChartToU s h false a) =
      chart join true (lineChartToU s h true b) := by
    have he' := congrArg (Pι s) he
    rwa [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, lineChartToP_ι, lineChartToP_ι] at he'
  obtain ⟨c, ha, hb⟩ := chart_overlap hcharts
  obtain ⟨c | c, rfl⟩ := (coprodMk generic special).surjective c
  · simp only [coprodMk_inl, join, desc_inl_apply] at ha
    have he' := congrArg (projU false) ha
    change ((genericBase ≫ sectionU false) ≫ projU false) c =
      (lineChartToU s h false ≫ uι false ≫ projAmbient) a at he'
    simp only [Category.assoc, sectionU_proj, Category.comp_id] at he'
    rw [← Category.assoc (lineChartToU s h false), lineChartToU_fac] at he'
    have hz : projAmbient (lineToAmbient s h (lineChartι s h false a)) ∈ Set.range genericBase :=
      ⟨c, he'⟩
    rw [genericBase_range] at hz
    exact False.elim (hz (at_special s h (lineChartι s h false a)))
  · simp only [coprodMk_inr, join, desc_inr_apply] at ha hb
    apply (lineToAmbient s h).isEmbedding.injective
    have ha' := congrArg (uι false) ha
    have hb' := congrArg (uι true) hb
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, specialU_ι, lineChartToU_fac] at ha' hb'
    exact ha'.symm.trans hb'

lemma lineToP_injective : Function.Injective (lineToP s h) := by
  intro a b he
  obtain ⟨i, hi⟩ := lineOpen_cover s h a
  obtain ⟨j, hj⟩ := lineOpen_cover s h b
  let a' : lineChart s h i := ⟨a, hi⟩
  let b' : lineChart s h j := ⟨b, hj⟩
  change lineChartι s h i a' = lineChartι s h j b'
  change lineToP s h (lineChartι s h i a') = lineToP s h (lineChartι s h j b') at he
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, lineChartι_toP, lineChartι_toP] at he
  cases i <;> cases j
  · rw [(lineChartToP s h false).isOpenEmbedding.injective he]
  · exact opposite_equal s h he
  · exact (opposite_equal s h he.symm).symm
  · rw [(lineChartToP s h true).isOpenEmbedding.injective he]

def specialFiberIso : specialLine s ≅ P s := by
  have : IsIso (lineToP s h) := isIso_of_cover (lineCover s h) (lineToP s h) (fun i => by
    change IsOpenImmersion (lineChartι s h i ≫ lineToP s h)
    rw [lineChartι_toP]
    infer_instance) (lineToP_injective s h) (lineToP_surjective s h)
  exact asIso (lineToP s h)

end

end MO504729

namespace MO504729

lemma every_fiber (s : base) :
    IsAffine (projectionToBase.fiber s) ∧ IrreducibleSpace (projectionToBase.fiber s) := by
  by_cases h : (2 : ℤ) ∈ s.asIdeal
  · let e := specialFiberIso s (characteristic s h)
    have ha : IsAffine (specialLine s) := inferInstance
    have hi : IrreducibleSpace (specialLine s) := inferInstance
    exact ⟨IsAffine.of_isIso e.inv, e.hom.homeomorph.irreducibleSpace_iff.mp hi⟩
  · let e := genericFiberIso s h
    have ha : IsAffine (Spec (base.residueField s)) := inferInstance
    have hi : IrreducibleSpace (Spec (base.residueField s)) := inferInstance
    exact ⟨IsAffine.of_isIso e.hom, e.hom.homeomorph.irreducibleSpace_iff.mpr hi⟩

end MO504729

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_504729.main) := by
  intro proposed
  exact MO504729.not_separated
    (proposed MO504729.answer MO504729.base MO504729.projectionToBase
      inferInstance inferInstance inferInstance inferInstance inferInstance MO504729.every_fiber)
