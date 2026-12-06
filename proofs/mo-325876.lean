import OMAStatements.S_mo_325876

namespace OMA.S_mo_325876

open Set TopologicalSpace

noncomputable section

universe u v
variable {X : Type u} [TopologicalSpace X]

theorem Cuts.ext_truth {θ : Ordinal.{v}} {C D : Cuts X θ} (h : C.truth = D.truth) : C = D := by
  cases C
  cases D
  cases h
  rfl

def encode {θ : Ordinal.{v}} (f : X → Values θ) (hf : openCutoffs f) : Cuts X θ where
  truth a := ⟨cutoff f a, hf a⟩
  monotone _ _ h _ hx := hx.trans h
  cover := by
    apply Opens.ext
    ext x
    change x ∈ (⨆ a : Values θ, (⟨cutoff f a, hf a⟩ : Opens X)) ↔ x ∈ (⊤ : Opens X)
    rw [Opens.mem_iSup]
    constructor
    · intro _; trivial
    · intro _
      refine ⟨f x, ?_⟩
      change f x ≤ f x
      exact le_rfl

theorem inhabited_cut {θ : Ordinal.{v}} (C : Cuts X θ) (x : X) :
    ∃ a, x ∈ C.truth a := by
  have h : x ∈ (⨆ a, C.truth a : Opens X) := by rw [C.cover]; trivial
  simpa only [Opens.mem_iSup] using h

def decode {θ : Ordinal.{v}} (C : Cuts X θ) (x : X) : Values θ :=
  wellFounded_lt.min {a | x ∈ C.truth a} (inhabited_cut C x)

theorem decode_le {θ : Ordinal.{v}} (C : Cuts X θ) (x : X) (a : Values θ) :
    decode C x ≤ a ↔ x ∈ C.truth a := by
  constructor
  · intro h
    exact C.monotone h (wellFounded_lt.min_mem _ (inhabited_cut C x))
  · intro h
    exact le_of_not_gt (wellFounded_lt.not_lt_min {b : Values θ | x ∈ C.truth b} h)

theorem decode_cutoff {θ : Ordinal.{v}} (C : Cuts X θ) (a : Values θ) :
    cutoff (decode C) a = C.truth a := by
  ext x
  exact decode_le C x a

theorem decode_open {θ : Ordinal.{v}} (C : Cuts X θ) : openCutoffs (decode C) := by
  intro a
  rw [decode_cutoff]
  exact (C.truth a).isOpen

def upperEquiv (X : Type u) [TopologicalSpace X] (θ : Ordinal.{v}) :
    {f : X → Values θ // openCutoffs f} ≃ Cuts X θ where
  toFun f := encode f.1 f.2
  invFun C := ⟨decode C, decode_open C⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    apply le_antisymm
    · apply (decode_le (encode f.1 f.2) x (f.1 x)).mpr
      change f.1 x ≤ f.1 x
      exact le_rfl
    · exact (decode_le (encode f.1 f.2) x (decode (encode f.1 f.2) x)).mp le_rfl
  right_inv C := by
    apply Cuts.ext_truth
    funext a
    apply Opens.ext
    exact decode_cutoff C a

theorem decode_pullback {Y : Type*} [TopologicalSpace Y] (g : C(Y, X))
    {θ : Ordinal.{v}} (C : Cuts X θ) :
    decode (pullback g C) = decode C ∘ g := by
  funext y
  apply le_antisymm
  · exact (decode_le (pullback g C) y _).mpr ((decode_le C (g y) _).mp le_rfl)
  · exact (decode_le C (g y) _).mpr ((decode_le (pullback g C) y _).mp le_rfl)


section Envelopes

variable {A : Type*} [CompleteLinearOrder A] [WellFoundedLT A]

theorem upper_sublevel (f : X → A) (a : A) :
    {x | upperEnvelope f x ≤ a} = interior {x | f x ≤ a} := by
  ext x
  change upperEnvelope f x ≤ a ↔ x ∈ interior {y | f y ≤ a}
  rw [mem_interior_iff_mem_nhds, mem_nhds_iff]
  constructor
  · intro h
    obtain ⟨U, hU⟩ := ciInf_mem (fun U : OpenAround x => ⨆ y : (U.1 : Set X), f y)
    change (⨆ y : (U.1 : Set X), f y) = upperEnvelope f x at hU
    refine ⟨U.1, ?_, U.1.isOpen, U.2⟩
    intro y hy
    exact (le_iSup (fun z : (U.1 : Set X) => f z) ⟨y, hy⟩).trans (hU.trans_le h)
  · rintro ⟨s, hs, hopen, hx⟩
    let U : OpenAround x := ⟨⟨s, hopen⟩, hx⟩
    exact (iInf_le (fun U : OpenAround x => ⨆ y : (U.1 : Set X), f y) U).trans
      (iSup_le fun y => hs y.2)

theorem lower_superlevel (f : X → A) (a : A) :
    {x | a < lowerEnvelope f x} = interior {x | a < f x} := by
  ext x
  change a < lowerEnvelope f x ↔ x ∈ interior {y | a < f y}
  rw [mem_interior_iff_mem_nhds, mem_nhds_iff, lowerEnvelope, lt_iSup_iff]
  constructor
  · rintro ⟨U, hU⟩
    exact ⟨U.1, fun y hy => hU.trans_le (iInf_le (fun z : (U.1 : Set X) => f z) ⟨y, hy⟩),
      U.1.isOpen, U.2⟩
  · rintro ⟨s, hs, hopen, hx⟩
    let U : OpenAround x := ⟨⟨s, hopen⟩, hx⟩
    let : Nonempty (U.1 : Set X) := ⟨⟨x, hx⟩⟩
    obtain ⟨y, he⟩ := ciInf_mem (fun z : (U.1 : Set X) => f z)
    exact ⟨U, (show a < f y from hs y.2).trans_eq he⟩

theorem normal_sublevel (f : X → A) (a : A) :
    {x | upperEnvelope (lowerEnvelope f) x ≤ a} = interior (closure {x | f x ≤ a}) := by
  rw [upper_sublevel]
  have hl (g : X → A) : {x | g x ≤ a} = {x | a < g x}ᶜ := by
    ext x
    simp
  rw [hl (lowerEnvelope f), lower_superlevel, ← closure_compl, ← hl]

omit [WellFoundedLT A] in
theorem value_le_upper (f : X → A) (x : X) : f x ≤ upperEnvelope f x :=
  le_iInf fun U => le_iSup (fun y : (U.1 : Set X) => f y) ⟨x, U.2⟩

omit [WellFoundedLT A] in
theorem lower_le_value (f : X → A) (x : X) : lowerEnvelope f x ≤ f x :=
  iSup_le fun U => iInf_le (fun y : (U.1 : Set X) => f y) ⟨x, U.2⟩

omit [WellFoundedLT A] in
theorem upper_mono {f g : X → A} (h : f ≤ g) : upperEnvelope f ≤ upperEnvelope g := by
  intro x
  exact iInf_mono fun U => iSup_mono fun y => h y

end Envelopes

theorem isUpper_iff {θ : Ordinal.{v}} (f : X → Values θ) :
    isUpper f ↔ openCutoffs f := by
  constructor
  · intro h a
    have he := upper_sublevel (asTop f) ((a.1 : Ordinal.{v}) : WithTop Ordinal.{v})
    rw [h] at he
    have hh : {x | asTop f x ≤ (a.1 : WithTop Ordinal.{v})} = cutoff f a := by
      ext x
      simp [asTop, asOrdinal, cutoff]
    rw [hh] at he
    rw [he]
    exact isOpen_interior
  · intro hf
    funext x
    apply le_antisymm _ (value_le_upper _ _)
    have he := upper_sublevel (asTop f) (asTop f x)
    have hs : {y | asTop f y ≤ asTop f x} = cutoff f (f x) := by
      ext y
      simp [asTop, asOrdinal, cutoff]
    rw [hs, (hf (f x)).interior_eq] at he
    show x ∈ {y | upperEnvelope (asTop f) y ≤ asTop f x}
    rw [he]
    exact (show f x ≤ f x from le_rfl)

theorem continuous_iff {θ : Ordinal.{v}} (f : X → Values θ) :
    Continuous f ↔ openCutoffs f ∧ ∀ a, IsOpen (cutoff f a)ᶜ := by
  rw [continuous_induced_rng]
  change Continuous (asOrdinal f) ↔ _
  rw [OrderTopology.continuous_iff]
  constructor
  · intro h
    constructor
    · intro a
      convert (h (Order.succ a.1)).2 using 1
      ext x
      change (f x).1 ≤ a.1 ↔ (f x).1 < Order.succ a.1
      exact (Order.lt_succ_iff_of_not_isMax (not_isMax a.1)).symm
    · intro a
      convert (h a.1).1 using 1
      ext x
      change ¬ (f x).1 ≤ a.1 ↔ a.1 < (f x).1
      exact not_le
  · rintro ⟨h₁, h₂⟩ a
    constructor
    · by_cases ha : a < θ
      · convert h₂ ⟨a, ha⟩ using 1
        ext x
        change a < (f x).1 ↔ ¬ (f x).1 ≤ a
        exact not_le.symm
      · convert isOpen_empty (X := X) using 1
        ext x
        simp only [mem_preimage, mem_Ioi, mem_empty_iff_false, iff_false]
        exact not_lt_of_ge ((f x).2.le.trans (le_of_not_gt ha))
    · have he : asOrdinal f ⁻¹' Iio a = ⋃ b : {b : Values θ // b.1 < a}, cutoff f b.1 := by
        ext x
        constructor
        · intro hx
          exact mem_iUnion.mpr ⟨⟨f x, hx⟩, (show f x ≤ f x from le_rfl)⟩
        · intro hx
          obtain ⟨b, hb⟩ := mem_iUnion.mp hx
          exact lt_of_le_of_lt hb b.2
      rw [he]
      exact isOpen_iUnion fun b => h₁ b.1



omit [TopologicalSpace X] in
theorem asTop_sublevel {θ : Ordinal.{v}} (f : X → Values θ) (a : Values θ) :
    {x | asTop f x ≤ (a.1 : WithTop Ordinal.{v})} = cutoff f a := by
  ext x
  simp [asTop, asOrdinal, cutoff]

theorem normal_sublevel_actual {θ : Ordinal.{v}} (f : X → Values θ) (a : Values θ) :
    {x | upperEnvelope (lowerEnvelope (asTop f)) x ≤ (a.1 : WithTop Ordinal.{v})} =
      interior (closure (cutoff f a)) := by
  rw [normal_sublevel, asTop_sublevel]

theorem normal_iff {θ : Ordinal.{v}} (f : X → Values θ) :
    isNormal f ↔ ∀ a, interior (closure (cutoff f a)) = cutoff f a := by
  constructor
  · intro hf a
    have h := normal_sublevel_actual f a
    rw [hf, asTop_sublevel] at h
    exact h.symm
  · intro h
    have hopen : openCutoffs f := fun a => (h a).symm ▸ isOpen_interior
    have hu : upperEnvelope (asTop f) = asTop f := (isUpper_iff f).mpr hopen
    have hb : upperEnvelope (lowerEnvelope (asTop f)) ≤ asTop f := by
      exact (upper_mono (lower_le_value (asTop f))).trans hu.le
    funext x
    apply le_antisymm (hb x)
    have hn : upperEnvelope (lowerEnvelope (asTop f)) x ≠ ⊤ :=
      ne_top_of_le_ne_top (WithTop.coe_ne_top : asTop f x ≠ ⊤) (hb x)
    let b := (upperEnvelope (lowerEnvelope (asTop f)) x).untop hn
    have he : (b : WithTop Ordinal.{v}) = upperEnvelope (lowerEnvelope (asTop f)) x :=
      WithTop.coe_untop _ hn
    have hb₁ : b ≤ (f x).1 := by
      apply WithTop.coe_le_coe.mp
      exact he.trans_le (hb x)
    let a : Values θ := ⟨b, hb₁.trans_lt (f x).2⟩
    have hx : x ∈ {y | upperEnvelope (lowerEnvelope (asTop f)) y ≤ (a.1 : WithTop Ordinal.{v})} :=
      he.symm.le
    rw [normal_sublevel_actual, h] at hx
    exact (show asTop f x ≤ (a.1 : WithTop Ordinal.{v}) from WithTop.coe_le_coe.mpr hx).trans he.le

theorem normal_is_upper {θ : Ordinal.{v}} {f : X → Values θ} (hf : isNormal f) : isUpper f := by
  apply (isUpper_iff f).mpr
  intro a
  rw [← (normal_iff f).mp hf a]
  exact isOpen_interior



/-- The open-set interpretation of decidability of an internal truth value. -/
theorem open_truth_em (U : Opens X) : U ⊔ Uᶜ = ⊤ ↔ IsOpen ((U : Set X)ᶜ) := by
  constructor
  · intro h
    have he : (U : Set X)ᶜ = interior ((U : Set X)ᶜ) := by
      apply subset_antisymm _ interior_subset
      intro x hx
      have ht : x ∈ U ⊔ Uᶜ := by rw [h]; trivial
      have hc := (Opens.mem_sup.mp ht).resolve_left hx
      change x ∈ ((Uᶜ : Opens X) : Set X) at hc
      rwa [Opens.coe_compl_eq_interior_compl] at hc
    rw [he]
    exact isOpen_interior
  · intro h
    apply Opens.ext
    rw [Opens.coe_sup, Opens.coe_compl_eq_interior_compl, h.interior_eq, union_compl_self]
    rfl

/-- The open-set interpretation of stability under double negation. -/
theorem open_truth_nn (U : Opens X) :
    Uᶜᶜ = U ↔ interior (closure (U : Set X)) = (U : Set X) := by
  have he : ((Uᶜᶜ : Opens X) : Set X) = interior (closure (U : Set X)) := by
    rw [Opens.coe_compl_eq_interior_compl, Opens.coe_compl_eq_interior_compl, ← closure_compl, compl_compl]
  constructor
  · intro h
    rw [← he, h]
  · intro h
    apply Opens.ext
    rw [he, h]

theorem source_implies_open (k : Kind) {θ : Ordinal.{v}} {f : X → Values θ}
    (h : sourceCondition k f) : openCutoffs f := by
  cases k with
  | upper => exact (isUpper_iff f).mp h
  | normal => exact (isUpper_iff f).mp (normal_is_upper h)
  | continuous => exact ((continuous_iff f).mp h).1

theorem internal_decode_iff (k : Kind) {θ : Ordinal.{v}} (C : Cuts X θ) :
    internalCondition k C ↔ sourceCondition k (decode C) := by
  cases k with
  | upper =>
    simp [internalCondition, sourceCondition, isUpper_iff, decode_open]
  | normal =>
    change (∀ a, (C.truth a)ᶜᶜ = C.truth a) ↔ isNormal (decode C)
    rw [normal_iff]
    simp only [open_truth_nn, decode_cutoff]
  | continuous =>
    change (∀ a, C.truth a ⊔ (C.truth a)ᶜ = ⊤) ↔ Continuous (decode C)
    rw [continuous_iff]
    simp only [decode_open, true_and, open_truth_em, decode_cutoff]

theorem decode_pointwise_le {θ : Ordinal.{v}} (C D : Cuts X θ) :
    (∀ x, decode C x ≤ decode D x) ↔ cutsLe C D := by
  constructor
  · intro h a x hx
    exact (decode_le C x a).mp ((h x).trans ((decode_le D x a).mpr hx))
  · intro h x
    exact (decode_le C x _).mpr (h _ ((decode_le D x _).mp le_rfl))

theorem decode_pointwise_lt {θ : Ordinal.{v}} (C D : Cuts X θ) :
    (∀ x, decode C x < decode D x) ↔ cutsLt C D := by
  constructor
  · intro h a x hx
    have hb : decode C x < a := (h x).trans_le ((decode_le D x a).mpr hx)
    exact Opens.mem_iSup.mpr ⟨⟨decode C x, hb⟩, (decode_le C x _).mp le_rfl⟩
  · intro h x
    have hx := h (decode D x) ((decode_le D x _).mp le_rfl)
    obtain ⟨b, hb⟩ := Opens.mem_iSup.mp hx
    exact ((decode_le C x b.1).mpr hb).trans_lt b.2

theorem pullback_cond {Y : Type*} [TopologicalSpace Y] (g : C(Y, X)) (hg : IsOpenMap g)
    (k : Kind) {θ : Ordinal.{v}} (C : Cuts X θ) :
    internalCondition k C → internalCondition k (pullback g C) := by
  intro h
  cases k with
  | upper => trivial
  | continuous =>
    intro a
    apply (open_truth_em _).mpr
    exact ((open_truth_em _).mp (h a)).preimage g.continuous
  | normal =>
    intro a
    have he := (open_truth_nn (C.truth a)).mp (h a)
    apply (open_truth_nn _).mpr
    change interior (closure (g ⁻¹' (C.truth a : Set X))) = g ⁻¹' (C.truth a : Set X)
    rw [← hg.preimage_closure_eq_closure_preimage g.continuous,
      ← hg.preimage_interior_eq_interior_preimage g.continuous, he]



theorem encode_decode {θ : Ordinal.{v}} (f : X → Values θ) (hf : openCutoffs f) :
    decode (encode f hf) = f :=
  congrArg Subtype.val ((upperEquiv X θ).left_inv ⟨f, hf⟩)

theorem decode_encode {θ : Ordinal.{v}} (C : Cuts X θ) :
    encode (decode C) (decode_open C) = C :=
  (upperEquiv X θ).right_inv C

def sectionEquiv (X : Type u) [TopologicalSpace X] (θ : Ordinal.{v}) (k : Kind) :
    sourceSections X θ k ≃ truthSections X θ k where
  toFun f :=
    ⟨encode f.1 (source_implies_open k f.2), (internal_decode_iff k _).mpr (by
      rw [encode_decode]
      exact f.2)⟩
  invFun C := ⟨decode C.1, (internal_decode_iff k C.1).mp C.2⟩
  left_inv f := Subtype.ext (encode_decode f.1 _)
  right_inv C := Subtype.ext (decode_encode C.1)

theorem sectionEquiv_truth (θ : Ordinal.{v}) (k : Kind) (f : sourceSections X θ k) (a : Values θ) :
    (((sectionEquiv X θ k f).1.truth a) : Set X) = cutoff f.1 a := rfl

theorem sectionEquiv_inv_restrict {Y : Type*} [TopologicalSpace Y]
    (θ : Ordinal.{v}) (k : Kind) (g : C(Y, X)) (hg : IsOpenMap g)
    (C : truthSections X θ k) :
    ((sectionEquiv Y θ k).symm ⟨pullback g C.1, pullback_cond g hg k C.1 C.2⟩).1 =
      ((sectionEquiv X θ k).symm C).1 ∘ g :=
  decode_pullback g C.1

theorem section_res {Y : Type*} [TopologicalSpace Y]
    (g : C(Y, X)) (hg : IsOpenMap g) {θ : Ordinal.{v}} {k : Kind}
    {f : X → Values θ} (hf : sourceCondition k f) : sourceCondition k (f ∘ g) := by
  let C := sectionEquiv X θ k ⟨f, hf⟩
  have h := (internal_decode_iff k (pullback g C.1)).mp (pullback_cond g hg k C.1 C.2)
  rw [decode_pullback] at h
  change sourceCondition k (decode (encode f _) ∘ g) at h
  rwa [encode_decode] at h

open CategoryTheory Opposite

theorem openInclusion_open {T : TopCat} {U V : Opens T} (i : U ⟶ V) :
    IsOpenMap (openInclusion i) :=
  (Opens.isOpenEmbedding_of_le i.le).isOpenMap

theorem isOpen_cutoff_of_local {T : TopCat} {U : Opens T} {θ : Ordinal.{v}}
    (f : U → Values θ) (a : Values θ)
    (h : ∀ x : U, ∃ (V : Opens T) (_ : x.val ∈ V) (i : V ⟶ U),
      IsOpen (cutoff (f ∘ openInclusion i) a)) : IsOpen (cutoff f a) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨V, hxV, i, ho⟩ := h x
  let y : V := ⟨x.val, hxV⟩
  have hy : openInclusion i y = x := rfl
  have hopen := openInclusion_open i _ ho
  have hmem : x ∈ openInclusion i '' cutoff (f ∘ openInclusion i) a :=
    ⟨y, by simpa only [cutoff, mem_ofPred_eq, Function.comp_apply, hy] using hx, hy⟩
  apply Filter.mem_of_superset (hopen.mem_nhds hmem)
  rintro _ ⟨y, hy, rfl⟩
  exact hy

def ordinalLocal (T : TopCat) (θ : Ordinal.{v}) (k : Kind) :
    TopCat.LocalPredicate (fun _ : T => Values θ) where
  pred f := sourceCondition k f
  res i _ h := section_res (openInclusion i) (openInclusion_open i) h
  locality {U} f h := by
    cases k with
    | upper =>
      apply (isUpper_iff f).mpr
      intro a
      apply isOpen_cutoff_of_local f a
      intro x
      obtain ⟨V, hxV, i, hi⟩ := h x
      exact ⟨V, hxV, i, (isUpper_iff _).mp hi a⟩
    | normal =>
      apply (normal_iff f).mpr
      intro a
      ext x
      obtain ⟨V, hxV, i, hi⟩ := h x
      let g := openInclusion i
      let y : V := ⟨x.val, hxV⟩
      have hy : g y = x := rfl
      have he := (normal_iff (f ∘ g)).mp hi a
      have hpre : g ⁻¹' cutoff f a = cutoff (f ∘ g) a := rfl
      have hg := openInclusion_open i
      rw [← hpre, ← hg.preimage_closure_eq_closure_preimage g.continuous,
        ← hg.preimage_interior_eq_interior_preimage g.continuous] at he
      have hy' : y ∈ g ⁻¹' interior (closure (cutoff f a)) ↔ y ∈ g ⁻¹' cutoff f a := he ▸ Iff.rfl
      simpa only [mem_preimage, hy] using hy'
    | continuous =>
      exact (TopCat.continuousLocal T (Values θ)).locality f h

def ordinalSheaf (T : TopCat.{u}) (θ : Ordinal.{v}) (k : Kind) :
    TopCat.Sheaf (Type (max u (v + 1))) T :=
  TopCat.subsheafToTypes (ordinalLocal T θ k)

def cutPresheaf (T : TopCat.{u}) (θ : Ordinal.{v}) (k : Kind) :
    TopCat.Presheaf (Type (max u (v + 1))) T where
  obj U := truthSections (↑(unop U : Opens T) : Type u) θ k
  map i := ↾fun C =>
    ⟨pullback (openInclusion i.unop) C.1,
      pullback_cond (openInclusion i.unop) (openInclusion_open i.unop) k C.1 C.2⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def cutIso (T : TopCat.{u}) (θ : Ordinal.{v}) (k : Kind) :
    cutPresheaf T θ k ≅ (ordinalSheaf T θ k).presheaf :=
  NatIso.ofComponents
    (fun U => ((sectionEquiv (↑(unop U : Opens T) : Type u) θ k).symm).toIso)
    (by
      intro U V i
      apply ConcreteCategory.hom_ext
      intro C
      apply Subtype.ext
      exact decode_pullback (openInclusion i.unop) C.1)



theorem classified_exists (T : TopCat.{u}) (θ : Ordinal.{v}) (k : Kind) :
    classifiedSections T θ k := by
  refine ⟨cutPresheaf T θ k, ordinalLocal T θ k, fun _ _ => Iff.rfl,
    cutIso T θ k, fun _ => Equiv.refl _, ?_, ?_, ?_⟩
  · intros
    rfl
  · intro U c a
    exact (decode_cutoff c.1 a).symm
  · intro U c d
    exact ⟨decode_pointwise_le c.1 d.1, decode_pointwise_lt c.1 d.1⟩


end

end OMA.S_mo_325876

open OMA.S_mo_325876

theorem OMA.solution : type_of% @OMA.S_mo_325876.main := by
  intro T θ k
  exact classified_exists T θ k
