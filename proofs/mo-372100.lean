import OMAStatements.S_mo_372100

open OMA.S_mo_372100
open Set Topology
open scoped unitInterval

namespace OMA.P_mo_372100

section CollapseTopology

lemma mk_continuous {X : Type*} [TopologicalSpace X] (s : Set X) :
    Continuous (mk s) :=
  continuous_quotient_mk'

lemma mk_surjective {X : Type*} (s : Set X) :
    Function.Surjective (mk s) :=
  Quotient.mk_surjective

lemma mk_eq_iff {X : Type*} {s : Set X} {x y : X} :
    mk s x = mk s y ↔ x = y ∨ (x ∈ s ∧ y ∈ s) :=
  Quotient.eq

lemma collapse_compact {X : Type*} [TopologicalSpace X] [CompactSpace X] (s : Set X) :
    CompactSpace (Collapse s) :=
  ⟨by
    rw [← (mk_surjective s).range_eq]
    exact isCompact_range (mk_continuous s)⟩

lemma preimage_image_mk_of_subset {X : Type*} {s U : Set X} (hU : s ⊆ U) :
    mk s ⁻¹' (mk s '' U) = U := by
  ext a
  constructor
  · rintro ⟨b, hb, hba⟩
    rcases mk_eq_iff.mp hba with rfl | ⟨_, ha⟩
    · exact hb
    · exact hU ha
  · intro ha
    exact ⟨a, ha, rfl⟩

lemma preimage_image_mk_of_disjoint {X : Type*} {s U : Set X} (hU : Disjoint U s) :
    mk s ⁻¹' (mk s '' U) = U := by
  ext a
  constructor
  · rintro ⟨b, hb, hba⟩
    rcases mk_eq_iff.mp hba with rfl | ⟨hbs, _⟩
    · exact hb
    · exact False.elim (Set.disjoint_left.mp hU hb hbs)
  · intro ha
    exact ⟨a, ha, rfl⟩

lemma isOpen_image_mk_of_preimage {X : Type*} [TopologicalSpace X] {s U : Set X}
    (hopen : IsOpen U) (hpre : mk s ⁻¹' (mk s '' U) = U) :
    IsOpen (mk s '' U) := by
  rw [isOpen_coinduced]
  change IsOpen (mk s ⁻¹' (mk s '' U))
  rw [hpre]
  exact hopen

lemma disjoint_image_mk_of_preimage {X : Type*} {s U V : Set X}
    (hdisj : Disjoint U V) (hpre : mk s ⁻¹' (mk s '' U) = U) :
    Disjoint (mk s '' U) (mk s '' V) := by
  rw [Set.disjoint_left]
  rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
  have hbU : b ∈ U := by
    rw [← hpre]
    exact ⟨a, ha, hba.symm⟩
  exact Set.disjoint_left.mp hdisj hbU hb

lemma collapse_t2 {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {s : Set X} (hs : IsClosed s) : T2Space (Collapse s) := by
  refine ⟨fun q₁ q₂ hq => ?_⟩
  induction q₁ using Quotient.inductionOn with
  | h x =>
    induction q₂ using Quotient.inductionOn with
    | h y =>
      have hne : x ≠ y := fun h => hq (congrArg (mk s) h)
      have hnotboth : ¬ (x ∈ s ∧ y ∈ s) := fun h => hq (Quotient.sound (Or.inr h))
      by_cases hx : x ∈ s
      · have hy : y ∉ s := fun hy => hnotboth ⟨hx, hy⟩
        obtain ⟨U, V, hUo, hVo, hsU, hyV, hUV⟩ :=
          normal_separation hs isClosed_singleton (Set.disjoint_singleton_right.mpr hy)
        have hUpre : mk s ⁻¹' (mk s '' U) = U := preimage_image_mk_of_subset hsU
        have hVdisj : Disjoint V s :=
          (hUV.mono_left hsU).symm
        have hVpre : mk s ⁻¹' (mk s '' V) = V := preimage_image_mk_of_disjoint hVdisj
        exact ⟨mk s '' U, mk s '' V,
          isOpen_image_mk_of_preimage hUo hUpre,
          isOpen_image_mk_of_preimage hVo hVpre,
          ⟨x, hsU hx, rfl⟩,
          ⟨y, hyV rfl, rfl⟩,
          disjoint_image_mk_of_preimage hUV hUpre⟩
      · by_cases hy : y ∈ s
        · obtain ⟨U, V, hUo, hVo, hxU, hsV, hUV⟩ :=
            normal_separation isClosed_singleton hs (Set.disjoint_singleton_left.mpr hx)
          have hVpre : mk s ⁻¹' (mk s '' V) = V := preimage_image_mk_of_subset hsV
          have hUdisj : Disjoint U s := hUV.mono_right hsV
          have hUpre : mk s ⁻¹' (mk s '' U) = U := preimage_image_mk_of_disjoint hUdisj
          exact ⟨mk s '' U, mk s '' V,
            isOpen_image_mk_of_preimage hUo hUpre,
            isOpen_image_mk_of_preimage hVo hVpre,
            ⟨x, hxU rfl, rfl⟩,
            ⟨y, hsV hy, rfl⟩,
            disjoint_image_mk_of_preimage hUV hUpre⟩
        · obtain ⟨U, V, hUo, hVo, hxU, hyV, hUV⟩ := t2_separation hne
          let U' := U \ s
          let V' := V \ s
          have hU'o : IsOpen U' := hUo.sdiff hs
          have hV'o : IsOpen V' := hVo.sdiff hs
          have hU'pre : mk s ⁻¹' (mk s '' U') = U' :=
            preimage_image_mk_of_disjoint disjoint_sdiff_self_left
          have hV'pre : mk s ⁻¹' (mk s '' V') = V' :=
            preimage_image_mk_of_disjoint disjoint_sdiff_self_left
          have hU'V' : Disjoint U' V' := hUV.mono diff_subset diff_subset
          exact ⟨mk s '' U', mk s '' V',
            isOpen_image_mk_of_preimage hU'o hU'pre,
            isOpen_image_mk_of_preimage hV'o hV'pre,
            ⟨x, ⟨hxU, hx⟩, rfl⟩,
            ⟨y, ⟨hyV, hy⟩, rfl⟩,
            disjoint_image_mk_of_preimage hU'V' hU'pre⟩

lemma isClosedMap_of_compact_t2 {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [T2Space Y] {f : X → Y} (hf : Continuous f) : IsClosedMap f :=
  fun _ hs => (hs.isCompact.image hf).isClosed

lemma isQuotientMap_of_compact_t2 {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [T2Space Y] {f : X → Y} (hf : Continuous f) (hs : Function.Surjective f) :
    IsQuotientMap f :=
  (isClosedMap_of_compact_t2 hf).isQuotientMap hf hs

lemma isEmbedding_of_compact_t2 {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [T2Space Y] {f : X → Y} (hf : Continuous f) (hi : Function.Injective f) :
    IsEmbedding f := by
  have hcl : IsClosedMap f := isClosedMap_of_compact_t2 hf
  refine ⟨⟨?_⟩, hi⟩
  apply TopologicalSpace.ext_iff.mpr
  intro U
  constructor
  · intro hU
    refine ⟨(f '' Uᶜ)ᶜ, (hcl Uᶜ hU.isClosed_compl).isOpen_compl, ?_⟩
    ext x
    simp [hi.mem_set_image]
  · rintro ⟨V, hV, rfl⟩
    exact hV.preimage hf

lemma isClosed_rimSet : IsClosed rimSet :=
  (isClosed_eq continuous_fst continuous_const).union
    (isClosed_eq continuous_snd continuous_const)

lemma rim_compact : CompactSpace Rim :=
  isCompact_iff_compactSpace.mp isClosed_rimSet.isCompact

lemma isClosed_coneBad {A : Type*} [TopologicalSpace A] [T2Space A] (a : A) :
    IsClosed (coneBad a) :=
  (isClosed_eq continuous_fst continuous_const).union
    (isClosed_eq continuous_snd continuous_const)

lemma isClosed_smashBad {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [T2Space A] [T2Space B] (a : A) (b : B) :
    IsClosed (smashBad a b) :=
  (isClosed_eq continuous_fst continuous_const).union
    (isClosed_eq continuous_snd continuous_const)

lemma isClosed_joinBad {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [T2Space A] [T2Space B] (a : A) (b : B) :
    IsClosed (joinBad a b) := by
  have h1 : IsClosed {p : (A × B) × Rim | p.1.1 = a} :=
    isClosed_eq (continuous_fst.comp continuous_fst) continuous_const
  have h2 : IsClosed {p : (A × B) × Rim | p.1.2 = b} :=
    isClosed_eq (continuous_snd.comp continuous_fst) continuous_const
  have h3 : IsClosed {p : (A × B) × Rim | p.2.val.1 = 0} :=
    isClosed_eq (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)) continuous_const
  have h4 : IsClosed {p : (A × B) × Rim | p.2.val.2 = 0} :=
    isClosed_eq (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)) continuous_const
  exact h1.union (h2.union (h3.union h4))

lemma cone_compact {A : Type*} [TopologicalSpace A] [CompactSpace A] (a : A) :
    CompactSpace (Cone a) :=
  collapse_compact (coneBad a)

lemma cone_t2 {A : Type*} [TopologicalSpace A] [CompactSpace A] [T2Space A] (a : A) :
    T2Space (Cone a) :=
  collapse_t2 (isClosed_coneBad a)

lemma smash_compact {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [CompactSpace A] [CompactSpace B] (a : A) (b : B) :
    CompactSpace (Smash a b) :=
  collapse_compact (smashBad a b)

lemma smash_t2 {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [CompactSpace A] [CompactSpace B] [T2Space A] [T2Space B] (a : A) (b : B) :
    T2Space (Smash a b) :=
  collapse_t2 (isClosed_smashBad a b)

lemma join_compact {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [CompactSpace A] [CompactSpace B] (a : A) (b : B) :
    CompactSpace (Join a b) := by
  have : CompactSpace Rim := rim_compact
  exact collapse_compact (joinBad a b)

lemma join_t2 {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [CompactSpace A] [CompactSpace B] [T2Space A] [T2Space B] (a : A) (b : B) :
    T2Space (Join a b) := by
  have : CompactSpace Rim := rim_compact
  exact collapse_t2 (isClosed_joinBad a b)

end CollapseTopology

section ReducedJoinProof

lemma continuous_coneIn {A : Type*} [TopologicalSpace A] (a : A) :
    Continuous (coneIn a) :=
  (mk_continuous _).comp (continuous_id.prodMk continuous_const)

lemma continuous_smashMap {A B C D : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace D]
    {a : A} {b : B} {c : C} {d : D}
    {f : A → C} {g : B → D} (hf : f a = c) (hg : g b = d)
    (hfc : Continuous f) (hgc : Continuous g) :
    Continuous (smashMap f g hf hg) :=
  continuous_quot_lift _ ((mk_continuous _).comp (hfc.prodMap hgc))

lemma continuous_intoLeft {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (a : A) (b : B) : Continuous (intoLeft a b) :=
  continuous_smashMap _ _ (continuous_coneIn a) continuous_id

lemma continuous_intoRight {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (a : A) (b : B) : Continuous (intoRight a b) :=
  continuous_smashMap _ _ continuous_id (continuous_coneIn b)

lemma coneMk_eq_conePt {A : Type*} {a x : A} {r : I} (h : x = a ∨ r = 0) :
    coneMk a x r = conePt a :=
  Quotient.sound (Or.inr ⟨h, Or.inl rfl⟩)

lemma smashMk_eq_smashPt {A B : Type*} {a : A} {b : B} {x : A} {y : B}
    (h : x = a ∨ y = b) : smashMk a b x y = smashPt a b :=
  Quotient.sound (Or.inr ⟨h, Or.inl rfl⟩)

lemma joinMk_eq_joinPt {A B : Type*} {a : A} {b : B} {x : A} {y : B} {p : Rim}
    (h : x = a ∨ y = b ∨ p.val.1 = 0 ∨ p.val.2 = 0) :
    joinMk a b x y p = joinPt a b :=
  Quotient.sound (Or.inr ⟨h, Or.inl rfl⟩)

def joinIPre {A B : Type*} (a : A) (b : B) : Cone a × B → Join a b :=
  fun q =>
    Quotient.lift (fun p : A × I => joinMk a b p.1 q.2 (topEdge p.2)) (by
      intro p₁ p₂ h
      rcases h with rfl | ⟨h₁, h₂⟩
      · rfl
      · have e₁ : joinMk a b p₁.1 q.2 (topEdge p₁.2) = joinPt a b :=
          joinMk_eq_joinPt (by
            rcases h₁ with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inr (Or.inl h)))
        have e₂ : joinMk a b p₂.1 q.2 (topEdge p₂.2) = joinPt a b :=
          joinMk_eq_joinPt (by
            rcases h₂ with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inr (Or.inl h)))
        exact e₁.trans e₂.symm) q.1

lemma joinIPre_eq_joinPt {A B : Type*} {a : A} {b : B} {q : Cone a × B}
    (hq : q ∈ smashBad (conePt a) b) : joinIPre a b q = joinPt a b := by
  rcases q with ⟨c, y⟩
  rcases hq with rfl | rfl
  · exact joinMk_eq_joinPt (Or.inl rfl)
  · induction c using Quotient.inductionOn with
    | h p => exact joinMk_eq_joinPt (Or.inr (Or.inl rfl))

def joinI {A B : Type*} (a : A) (b : B) : Smash (conePt a) b → Join a b :=
  Quotient.lift (joinIPre a b) (by
    intro q₁ q₂ h
    rcases h with rfl | ⟨h₁, h₂⟩
    · rfl
    · exact (joinIPre_eq_joinPt h₁).trans (joinIPre_eq_joinPt h₂).symm)

lemma continuous_joinI {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [CompactSpace A] [CompactSpace B] [T2Space A] [T2Space B] (a : A) (b : B) :
    Continuous (joinI a b) := by
  have : CompactSpace (Cone a) := cone_compact a
  have : T2Space (Cone a) := cone_t2 a
  apply continuous_quot_lift
  let q : (A × I) × B → Cone a × B := Prod.map (mk (coneBad a)) id
  have hq : IsQuotientMap q :=
    isQuotientMap_of_compact_t2 ((mk_continuous _).prodMap continuous_id)
      ((mk_surjective _).prodMap Function.surjective_id)
  rw [hq.continuous_iff]
  have hcomp : joinIPre a b ∘ q = fun p : (A × I) × B => joinMk a b p.1.1 p.2 (topEdge p.1.2) :=
    rfl
  rw [hcomp]
  have htop : Continuous topEdge :=
    (continuous_id.prodMk continuous_const).subtype_mk _
  exact (mk_continuous _).comp
    (((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk
      (htop.comp (continuous_snd.comp continuous_fst)))

def joinKPre {A B : Type*} (a : A) (b : B) : A × Cone b → Join a b :=
  fun q =>
    Quotient.lift (fun p : B × I => joinMk a b q.1 p.1 (rightEdge p.2)) (by
      intro p₁ p₂ h
      rcases h with rfl | ⟨h₁, h₂⟩
      · rfl
      · have e₁ : joinMk a b q.1 p₁.1 (rightEdge p₁.2) = joinPt a b :=
          joinMk_eq_joinPt (by
            rcases h₁ with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inr h)))
        have e₂ : joinMk a b q.1 p₂.1 (rightEdge p₂.2) = joinPt a b :=
          joinMk_eq_joinPt (by
            rcases h₂ with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inr h)))
        exact e₁.trans e₂.symm) q.2

lemma joinKPre_eq_joinPt {A B : Type*} {a : A} {b : B} {q : A × Cone b}
    (hq : q ∈ smashBad a (conePt b)) : joinKPre a b q = joinPt a b := by
  rcases q with ⟨x, c⟩
  rcases hq with rfl | rfl
  · induction c using Quotient.inductionOn with
    | h p => exact joinMk_eq_joinPt (Or.inl rfl)
  · exact joinMk_eq_joinPt (Or.inr (Or.inl rfl))

def joinK {A B : Type*} (a : A) (b : B) : Smash a (conePt b) → Join a b :=
  Quotient.lift (joinKPre a b) (by
    intro q₁ q₂ h
    rcases h with rfl | ⟨h₁, h₂⟩
    · rfl
    · exact (joinKPre_eq_joinPt h₁).trans (joinKPre_eq_joinPt h₂).symm)

lemma continuous_joinK {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [CompactSpace A] [CompactSpace B] [T2Space A] [T2Space B] (a : A) (b : B) :
    Continuous (joinK a b) := by
  have : CompactSpace (Cone b) := cone_compact b
  have : T2Space (Cone b) := cone_t2 b
  apply continuous_quot_lift
  let q : A × (B × I) → A × Cone b := Prod.map id (mk (coneBad b))
  have hq : IsQuotientMap q :=
    isQuotientMap_of_compact_t2 (continuous_id.prodMap (mk_continuous _))
      (Function.surjective_id.prodMap (mk_surjective _))
  rw [hq.continuous_iff]
  have hcomp : joinKPre a b ∘ q = fun p : A × (B × I) => joinMk a b p.1 p.2.1 (rightEdge p.2.2) :=
    rfl
  rw [hcomp]
  have hright : Continuous rightEdge :=
    (continuous_const.prodMk continuous_id).subtype_mk _
  exact (mk_continuous _).comp
    ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
      (hright.comp (continuous_snd.comp continuous_snd)))

lemma join_isPointedPushout {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [CompactSpace A] [CompactSpace B] [T2Space A] [T2Space B] (a : A) (b : B) :
    IsPointedPushout (smashPt a b) (smashPt (conePt a) b) (smashPt a (conePt b))
      (joinPt a b) (intoLeft a b) (intoRight a b) (joinI a b) (joinK a b) where
  continuous_f := continuous_intoLeft a b
  continuous_g := continuous_intoRight a b
  continuous_i := continuous_joinI a b
  continuous_k := continuous_joinK a b
  pointed_f := Quotient.sound (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩)
  pointed_g := Quotient.sound (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩)
  pointed_i := joinMk_eq_joinPt (Or.inl rfl)
  pointed_k := joinMk_eq_joinPt (Or.inl rfl)
  commutes := by
    intro q
    induction q using Quotient.inductionOn with
    | h p =>
      change joinMk a b p.1 p.2 (topEdge 1) = joinMk a b p.1 p.2 (rightEdge 1)
      rfl
  universal := by
    intro W _ w u v hu hv hu0 hv0 huv
    classical
    let F₁ : (A × B) × Rim → W :=
      fun p => u (smashMk (conePt a) b (coneMk a p.1.1 p.2.val.1) p.1.2)
    let F₂ : (A × B) × Rim → W :=
      fun p => v (smashMk a (conePt b) p.1.1 (coneMk b p.1.2 p.2.val.2))
    let F : (A × B) × Rim → W :=
      fun p => if p.2.val.2 = 1 then F₁ p else F₂ p
    have hF₁c : Continuous F₁ :=
      hu.comp ((mk_continuous _).comp
        (((mk_continuous _).comp
          ((continuous_fst.comp continuous_fst).prodMk
            (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))).prodMk
          (continuous_snd.comp continuous_fst)))
    have hF₂c : Continuous F₂ :=
      hv.comp ((mk_continuous _).comp
        ((continuous_fst.comp continuous_fst).prodMk
          ((mk_continuous _).comp
            ((continuous_snd.comp continuous_fst).prodMk
              (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))))))
    have hagree : ∀ p : (A × B) × Rim, p.2.val.2 = 1 → p.2.val.1 = 1 → F₁ p = F₂ p := by
      intro p h2 h1
      change u (smashMk (conePt a) b (coneMk a p.1.1 p.2.val.1) p.1.2) =
        v (smashMk a (conePt b) p.1.1 (coneMk b p.1.2 p.2.val.2))
      rw [h1, h2]
      exact huv (smashMk a b p.1.1 p.1.2)
    have hFc : Continuous F := by
      rw [continuous_iff_isClosed]
      intro S hS
      let C₁ : Set ((A × B) × Rim) := {p | p.2.val.2 = 1}
      let C₂ : Set ((A × B) × Rim) := {p | p.2.val.1 = 1}
      have hC₁ : IsClosed C₁ :=
        isClosed_eq (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
          continuous_const
      have hC₂ : IsClosed C₂ :=
        isClosed_eq (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
          continuous_const
      have hpre : F ⁻¹' S = (C₁ ∩ F₁ ⁻¹' S) ∪ (C₂ ∩ F₂ ⁻¹' S) := by
        ext p
        constructor
        · intro hp
          by_cases h2 : p.2.val.2 = 1
          · left
            refine ⟨h2, ?_⟩
            simpa [F, h2] using hp
          · right
            have h1 : p.2.val.1 = 1 := by
              rcases p.2.property with h1 | h2'
              · exact h1
              · exact False.elim (h2 h2')
            refine ⟨h1, ?_⟩
            simpa [F, h2] using hp
        · rintro (⟨h2, hp⟩ | ⟨h1, hp⟩)
          · have h2' : p.2.val.2 = 1 := h2
            simpa [F, h2'] using hp
          · by_cases h2 : p.2.val.2 = 1
            · rw [mem_preimage]
              simp only [F, h2, ↓reduceIte, hagree p h2 h1]
              exact hp
            · simpa [F, h2] using hp
      rw [hpre]
      exact (hC₁.inter (hS.preimage hF₁c)).union (hC₂.inter (hS.preimage hF₂c))
    have hFbad : ∀ p ∈ joinBad a b, F p = w := by
      intro p hp
      rcases p with ⟨⟨x, y⟩, r⟩
      rcases hp with rfl | rfl | hr1 | hr2
      · by_cases h2 : r.val.2 = 1
        · simp only [F, h2, ↓reduceIte, F₁]
          rw [coneMk_eq_conePt (Or.inl rfl), smashMk_eq_smashPt (Or.inl rfl), hu0]
        · simp only [F, h2, ↓reduceIte, F₂]
          rw [smashMk_eq_smashPt (Or.inl rfl), hv0]
      · by_cases h2 : r.val.2 = 1
        · simp only [F, h2, ↓reduceIte, F₁]
          rw [smashMk_eq_smashPt (Or.inr rfl), hu0]
        · simp only [F, h2, ↓reduceIte, F₂]
          rw [coneMk_eq_conePt (Or.inl rfl), smashMk_eq_smashPt (Or.inr rfl), hv0]
      · change r.val.1 = 0 at hr1
        have h2 : r.val.2 = 1 := by
          rcases r.property with h1 | h2
          · exfalso
            have : (0 : I) = 1 := hr1.symm.trans h1
            exact zero_ne_one this
          · exact h2
        simp only [F, h2, ↓reduceIte, F₁, hr1]
        rw [coneMk_eq_conePt (Or.inr rfl), smashMk_eq_smashPt (Or.inl rfl), hu0]
      · change r.val.2 = 0 at hr2
        have h2 : r.val.2 ≠ 1 := by
          intro h2
          have : (0 : I) = 1 := hr2.symm.trans h2
          exact zero_ne_one this
        simp only [F, h2, ↓reduceIte, F₂]
        rw [hr2, coneMk_eq_conePt (Or.inr rfl), smashMk_eq_smashPt (Or.inr rfl), hv0]
    let h : Join a b → W :=
      Quotient.lift F (by
        intro p₁ p₂ hp
        rcases hp with rfl | ⟨h₁, h₂⟩
        · rfl
        · exact (hFbad p₁ h₁).trans (hFbad p₂ h₂).symm)
    refine ⟨h, ⟨continuous_quot_lift _ hFc, ?_, ?_, ?_⟩, ?_⟩
    · exact hFbad _ (Or.inl rfl)
    · intro q
      induction q using Quotient.inductionOn with
      | h q' =>
        rcases q' with ⟨c, y⟩
        induction c using Quotient.inductionOn with
        | h p =>
          change F ((p.1, y), topEdge p.2) = u (smashMk (conePt a) b (coneMk a p.1 p.2) y)
          simp [F, F₁, topEdge]
    · intro q
      induction q using Quotient.inductionOn with
      | h q' =>
        rcases q' with ⟨x, c⟩
        induction c using Quotient.inductionOn with
        | h p =>
          change F ((x, p.1), rightEdge p.2) = v (smashMk a (conePt b) x (coneMk b p.1 p.2))
          by_cases h2 : p.2 = 1
          · simp only [F, rightEdge, h2, ↓reduceIte]
            exact hagree ((x, p.1), rightEdge 1) rfl rfl
          · simp [F, F₂, rightEdge, h2]
    · rintro h' ⟨_, _, hi', hk'⟩
      funext z
      induction z using Quotient.inductionOn with
      | h q =>
        rcases q with ⟨⟨x, y⟩, r⟩
        rcases r.property with h1 | h2
        · have hr : r = rightEdge r.val.2 := Subtype.ext (Prod.ext h1 rfl)
          rw [hr]
          have e1 : joinMk a b x y (rightEdge r.val.2) =
              joinK a b (smashMk a (conePt b) x (coneMk b y r.val.2)) := rfl
          change h' (joinMk a b x y (rightEdge r.val.2)) = h (joinMk a b x y (rightEdge r.val.2))
          rw [e1, hk']
          change v (smashMk a (conePt b) x (coneMk b y r.val.2)) = F ((x, y), rightEdge r.val.2)
          by_cases h2' : r.val.2 = 1
          · simp only [F, rightEdge, h2', ↓reduceIte]
            exact (hagree ((x, y), rightEdge 1) rfl rfl).symm
          · simp [F, F₂, rightEdge, h2']
        · have hr : r = topEdge r.val.1 := Subtype.ext (Prod.ext rfl h2)
          rw [hr]
          have e1 : joinMk a b x y (topEdge r.val.1) =
              joinI a b (smashMk (conePt a) b (coneMk a x r.val.1) y) := rfl
          change h' (joinMk a b x y (topEdge r.val.1)) = h (joinMk a b x y (topEdge r.val.1))
          rw [e1, hi']
          change u (smashMk (conePt a) b (coneMk a x r.val.1) y) = F ((x, y), topEdge r.val.1)
          simp [F, F₁, topEdge]

def radialRaw {A B : Type*} (a : A) (b : B) :
    ((A × B) × Rim) × I → Smash (conePt a) (conePt b) :=
  fun q =>
    smashMk (conePt a) (conePt b)
      (coneMk a q.1.1.1 (q.2 * q.1.2.val.1))
      (coneMk b q.1.1.2 (q.2 * q.1.2.val.2))

lemma radialRaw_eq_smashPt_of_joinBad {A B : Type*} {a : A} {b : B}
    {p : (A × B) × Rim} (hp : p ∈ joinBad a b) (r : I) :
    radialRaw a b (p, r) = smashPt (conePt a) (conePt b) := by
  rcases p with ⟨⟨x, y⟩, u⟩
  rcases hp with rfl | rfl | h1 | h2
  · rw [radialRaw, coneMk_eq_conePt (Or.inl rfl)]
    exact smashMk_eq_smashPt (Or.inl rfl)
  · rw [radialRaw, coneMk_eq_conePt (Or.inl rfl)]
    exact smashMk_eq_smashPt (Or.inr rfl)
  · rw [radialRaw, h1, mul_zero, coneMk_eq_conePt (Or.inr rfl)]
    exact smashMk_eq_smashPt (Or.inl rfl)
  · rw [radialRaw, h2, mul_zero, coneMk_eq_conePt (Or.inr rfl)]
    exact smashMk_eq_smashPt (Or.inr rfl)

def radialPre {A B : Type*} (a : A) (b : B) :
    Join a b × I → Smash (conePt a) (conePt b) :=
  fun q =>
    Quotient.lift (fun p => radialRaw a b (p, q.2)) (by
      intro p₁ p₂ hp
      rcases hp with rfl | ⟨h₁, h₂⟩
      · rfl
      · exact (radialRaw_eq_smashPt_of_joinBad h₁ q.2).trans
          (radialRaw_eq_smashPt_of_joinBad h₂ q.2).symm) q.1

lemma radialPre_eq_smashPt {A B : Type*} {a : A} {b : B} {q : Join a b × I}
    (hq : q ∈ coneBad (joinPt a b)) :
    radialPre a b q = smashPt (conePt a) (conePt b) := by
  rcases q with ⟨z, r⟩
  rcases hq with rfl | rfl
  · exact radialRaw_eq_smashPt_of_joinBad (p := ((a, b), rimTop)) (Or.inl rfl) r
  · induction z using Quotient.inductionOn with
    | h p =>
      change radialRaw a b (p, 0) = smashPt (conePt a) (conePt b)
      rw [radialRaw, zero_mul, coneMk_eq_conePt (Or.inr rfl)]
      exact smashMk_eq_smashPt (Or.inl rfl)

def radialFun {A B : Type*} (a : A) (b : B) :
    Cone (joinPt a b) → Smash (conePt a) (conePt b) :=
  Quotient.lift (radialPre a b) (by
    intro q₁ q₂ hq
    rcases hq with rfl | ⟨h₁, h₂⟩
    · rfl
    · exact (radialPre_eq_smashPt h₁).trans (radialPre_eq_smashPt h₂).symm)

lemma continuous_radialFun {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [CompactSpace A] [CompactSpace B] [T2Space A] [T2Space B] (a : A) (b : B) :
    Continuous (radialFun a b) := by
  have : CompactSpace Rim := rim_compact
  have : CompactSpace (Join a b) := join_compact a b
  have : T2Space (Join a b) := join_t2 a b
  apply continuous_quot_lift
  let q : ((A × B) × Rim) × I → Join a b × I := Prod.map (mk (joinBad a b)) id
  have hq : IsQuotientMap q :=
    isQuotientMap_of_compact_t2 ((mk_continuous _).prodMap continuous_id)
      ((mk_surjective _).prodMap Function.surjective_id)
  rw [hq.continuous_iff]
  have hcomp : radialPre a b ∘ q = radialRaw a b := rfl
  rw [hcomp]
  unfold radialRaw
  have hc1 : Continuous (fun p : ((A × B) × Rim) × I => p.2 * p.1.2.val.1) :=
    continuous_snd.mul (continuous_fst.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))
  have hc2 : Continuous (fun p : ((A × B) × Rim) × I => p.2 * p.1.2.val.2) :=
    continuous_snd.mul (continuous_snd.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))
  have hA : Continuous (fun p : ((A × B) × Rim) × I => coneMk a p.1.1.1 (p.2 * p.1.2.val.1)) :=
    (mk_continuous _).comp ((continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk hc1)
  have hB : Continuous (fun p : ((A × B) × Rim) × I => coneMk b p.1.1.2 (p.2 * p.1.2.val.2)) :=
    (mk_continuous _).comp ((continuous_snd.comp (continuous_fst.comp continuous_fst)).prodMk hc2)
  exact (mk_continuous _).comp (hA.prodMk hB)

lemma max_rim_eq_one (p : Rim) : max p.val.1 p.val.2 = 1 := by
  rcases p.property with h1 | h2
  · rw [h1]
    exact max_eq_left p.val.2.2.2
  · rw [h2]
    exact max_eq_right p.val.1.2.2

lemma max_mul_rim (r : I) (p : Rim) : max (r * p.val.1) (r * p.val.2) = r := by
  apply Subtype.ext
  change max ((r : ℝ) * (p.val.1 : ℝ)) ((r : ℝ) * (p.val.2 : ℝ)) = (r : ℝ)
  rw [← mul_max_of_nonneg _ _ r.2.1]
  have hmax : max (p.val.1 : ℝ) (p.val.2 : ℝ) = 1 := by
    have := congrArg Subtype.val (max_rim_eq_one p)
    exact this
  rw [hmax, mul_one]

lemma coneMk_eq_conePt_iff {A : Type*} {a x : A} {r : I} :
    coneMk a x r = conePt a ↔ x = a ∨ r = 0 := by
  constructor
  · intro h
    rcases mk_eq_iff.mp h with h' | ⟨h', _⟩
    · exact Or.inr (congrArg Prod.snd h')
    · exact h'
  · exact coneMk_eq_conePt

lemma radialFun_injective {A B : Type*} (a : A) (b : B) :
    Function.Injective (radialFun a b) := by
  intro q₁ q₂ hq
  induction q₁ using Quotient.inductionOn with
  | h c₁ =>
    rcases c₁ with ⟨z₁, r₁⟩
    induction z₁ using Quotient.inductionOn with
    | h p₁ =>
      rcases p₁ with ⟨⟨x₁, y₁⟩, u₁⟩
      induction q₂ using Quotient.inductionOn with
      | h c₂ =>
        rcases c₂ with ⟨z₂, r₂⟩
        induction z₂ using Quotient.inductionOn with
        | h p₂ =>
          rcases p₂ with ⟨⟨x₂, y₂⟩, u₂⟩
          change smashMk (conePt a) (conePt b)
            (coneMk a x₁ (r₁ * u₁.val.1)) (coneMk b y₁ (r₁ * u₁.val.2)) =
            smashMk (conePt a) (conePt b)
            (coneMk a x₂ (r₂ * u₂.val.1)) (coneMk b y₂ (r₂ * u₂.val.2)) at hq
          have bad_to_pt : ∀ (x : A) (y : B) (u : Rim) (r : I),
              (coneMk a x (r * u.val.1) = conePt a ∨ coneMk b y (r * u.val.2) = conePt b) →
              coneMk (joinPt a b) (joinMk a b x y u) r = conePt (joinPt a b) := by
            intro x y u r hbad
            rcases hbad with h1 | h2
            · rcases coneMk_eq_conePt_iff.mp h1 with rfl | hr
              · rw [joinMk_eq_joinPt (Or.inl rfl)]
                exact coneMk_eq_conePt (Or.inl rfl)
              · have hzero : (r : ℝ) * (u.val.1 : ℝ) = 0 := congrArg Subtype.val hr
                rcases mul_eq_zero.mp hzero with hr0 | hu0
                · exact coneMk_eq_conePt (Or.inr (Subtype.ext hr0))
                · rw [joinMk_eq_joinPt (Or.inr (Or.inr (Or.inl (Subtype.ext hu0))))]
                  exact coneMk_eq_conePt (Or.inl rfl)
            · rcases coneMk_eq_conePt_iff.mp h2 with rfl | hr
              · rw [joinMk_eq_joinPt (Or.inr (Or.inl rfl))]
                exact coneMk_eq_conePt (Or.inl rfl)
              · have hzero : (r : ℝ) * (u.val.2 : ℝ) = 0 := congrArg Subtype.val hr
                rcases mul_eq_zero.mp hzero with hr0 | hu0
                · exact coneMk_eq_conePt (Or.inr (Subtype.ext hr0))
                · rw [joinMk_eq_joinPt (Or.inr (Or.inr (Or.inr (Subtype.ext hu0))))]
                  exact coneMk_eq_conePt (Or.inl rfl)
          rcases mk_eq_iff.mp hq with heq | ⟨hb1, hb2⟩
          · have hcA : coneMk a x₁ (r₁ * u₁.val.1) = coneMk a x₂ (r₂ * u₂.val.1) :=
              congrArg Prod.fst heq
            have hcB : coneMk b y₁ (r₁ * u₁.val.2) = coneMk b y₂ (r₂ * u₂.val.2) :=
              congrArg Prod.snd heq
            by_cases hA : coneMk a x₁ (r₁ * u₁.val.1) = conePt a
            · exact (bad_to_pt x₁ y₁ u₁ r₁ (Or.inl hA)).trans
                (bad_to_pt x₂ y₂ u₂ r₂ (Or.inl (hcA.symm.trans hA))).symm
            · by_cases hB : coneMk b y₁ (r₁ * u₁.val.2) = conePt b
              · exact (bad_to_pt x₁ y₁ u₁ r₁ (Or.inr hB)).trans
                  (bad_to_pt x₂ y₂ u₂ r₂ (Or.inr (hcB.symm.trans hB))).symm
              · rcases mk_eq_iff.mp hcA with hAeq | ⟨hAbad, _⟩
                · rcases mk_eq_iff.mp hcB with hBeq | ⟨hBbad, _⟩
                  · have hx : x₁ = x₂ := congrArg Prod.fst hAeq
                    have hy : y₁ = y₂ := congrArg Prod.fst hBeq
                    have hm1 : r₁ * u₁.val.1 = r₂ * u₂.val.1 := congrArg Prod.snd hAeq
                    have hm2 : r₁ * u₁.val.2 = r₂ * u₂.val.2 := congrArg Prod.snd hBeq
                    have hr : r₁ = r₂ := by
                      rw [← max_mul_rim r₁ u₁, ← max_mul_rim r₂ u₂, hm1, hm2]
                    have hr0 : (r₁ : ℝ) ≠ 0 := by
                      intro hr0
                      apply hA
                      have : r₁ = 0 := Subtype.ext hr0
                      rw [this, zero_mul]
                      exact coneMk_eq_conePt (Or.inr rfl)
                    have hu1 : u₁.val.1 = u₂.val.1 := by
                      apply Subtype.ext
                      have hmul : (r₁ : ℝ) * (u₁.val.1 : ℝ) = (r₁ : ℝ) * (u₂.val.1 : ℝ) := by
                        rw [← hr] at hm1
                        exact congrArg Subtype.val hm1
                      exact mul_left_cancel₀ hr0 hmul
                    have hu2 : u₁.val.2 = u₂.val.2 := by
                      apply Subtype.ext
                      have hmul : (r₁ : ℝ) * (u₁.val.2 : ℝ) = (r₁ : ℝ) * (u₂.val.2 : ℝ) := by
                        rw [← hr] at hm2
                        exact congrArg Subtype.val hm2
                      exact mul_left_cancel₀ hr0 hmul
                    have hu : u₁ = u₂ := Subtype.ext (Prod.ext hu1 hu2)
                    subst hx; subst hy; subst hu; subst hr
                    rfl
                  · exact False.elim (hB (coneMk_eq_conePt hBbad))
                · exact False.elim (hA (coneMk_eq_conePt hAbad))
          · exact (bad_to_pt x₁ y₁ u₁ r₁ hb1).trans (bad_to_pt x₂ y₂ u₂ r₂ hb2).symm

lemma radialFun_surjective {A B : Type*} (a : A) (b : B) :
    Function.Surjective (radialFun a b) := by
  intro q
  induction q using Quotient.inductionOn with
  | h p =>
    rcases p with ⟨cA, cB⟩
    induction cA using Quotient.inductionOn with
    | h pA =>
      rcases pA with ⟨x, s⟩
      induction cB using Quotient.inductionOn with
      | h pB =>
        rcases pB with ⟨y, t⟩
        by_cases hst : s = 0 ∨ t = 0
        · refine ⟨conePt (joinPt a b), ?_⟩
          change radialPre a b (joinPt a b, 0) =
            smashMk (conePt a) (conePt b) (coneMk a x s) (coneMk b y t)
          rw [radialPre_eq_smashPt (Or.inl rfl)]
          rcases hst with rfl | rfl
          · rw [coneMk_eq_conePt (Or.inr rfl), smashMk_eq_smashPt (Or.inl rfl)]
          · rw [coneMk_eq_conePt (Or.inr rfl), smashMk_eq_smashPt (Or.inr rfl)]
        · push Not at hst
          rcases hst with ⟨hs0, ht0⟩
          have hs_pos : (0 : ℝ) < (s : ℝ) :=
            lt_of_le_of_ne s.2.1 (fun h => hs0 (Subtype.ext h.symm))
          have ht_pos : (0 : ℝ) < (t : ℝ) :=
            lt_of_le_of_ne t.2.1 (fun h => ht0 (Subtype.ext h.symm))
          let r : I := max s t
          have hr_pos : (0 : ℝ) < (r : ℝ) := lt_of_lt_of_le hs_pos (le_max_left _ _)
          have hr_ne : (r : ℝ) ≠ 0 := ne_of_gt hr_pos
          let u1 : I := ⟨(s : ℝ) / (r : ℝ), div_nonneg s.2.1 (le_of_lt hr_pos),
            (div_le_one hr_pos).mpr (le_max_left (s : ℝ) (t : ℝ))⟩
          let u2 : I := ⟨(t : ℝ) / (r : ℝ), div_nonneg t.2.1 (le_of_lt hr_pos),
            (div_le_one hr_pos).mpr (le_max_right (s : ℝ) (t : ℝ))⟩
          have hu_mem : (u1, u2) ∈ rimSet := by
            rcases le_total (s : ℝ) (t : ℝ) with hle | hle
            · right
              apply Subtype.ext
              change (t : ℝ) / max (s : ℝ) (t : ℝ) = 1
              rw [max_eq_right hle, div_self (ne_of_gt ht_pos)]
            · left
              apply Subtype.ext
              change (s : ℝ) / max (s : ℝ) (t : ℝ) = 1
              rw [max_eq_left hle, div_self (ne_of_gt hs_pos)]
          let u : Rim := ⟨(u1, u2), hu_mem⟩
          refine ⟨coneMk (joinPt a b) (joinMk a b x y u) r, ?_⟩
          change smashMk (conePt a) (conePt b)
            (coneMk a x (r * u1)) (coneMk b y (r * u2)) =
            smashMk (conePt a) (conePt b) (coneMk a x s) (coneMk b y t)
          have hru1 : r * u1 = s := by
            apply Subtype.ext
            change (r : ℝ) * ((s : ℝ) / (r : ℝ)) = (s : ℝ)
            exact mul_div_cancel₀ _ hr_ne
          have hru2 : r * u2 = t := by
            apply Subtype.ext
            change (r : ℝ) * ((t : ℝ) / (r : ℝ)) = (t : ℝ)
            exact mul_div_cancel₀ _ hr_ne
          rw [hru1, hru2]

lemma coneIn_injective {A : Type*} (a : A) : Function.Injective (coneIn a) := by
  intro x y h
  rcases mk_eq_iff.mp h with heq | ⟨hx, hy⟩
  · exact congrArg Prod.fst heq
  · rcases hx with rfl | h0
    · rcases hy with rfl | h0
      · rfl
      · exact False.elim (one_ne_zero h0)
    · exact False.elim (one_ne_zero h0)

lemma reducedConeJoin_proof {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [CompactSpace A] [CompactSpace B] [T2Space A] [T2Space B] (a : A) (b : B) :
    ReducedConeJoin a b := by
  have : CompactSpace (Join a b) := join_compact a b
  have : T2Space (Join a b) := join_t2 a b
  have : CompactSpace (Cone (joinPt a b)) := cone_compact (joinPt a b)
  have : T2Space (Cone (joinPt a b)) := cone_t2 (joinPt a b)
  have : CompactSpace (Cone a) := cone_compact a
  have : T2Space (Cone a) := cone_t2 a
  have : CompactSpace (Cone b) := cone_compact b
  have : T2Space (Cone b) := cone_t2 b
  have : T2Space (Smash (conePt a) (conePt b)) := smash_t2 (conePt a) (conePt b)
  let e : Cone (joinPt a b) ≃ Smash (conePt a) (conePt b) :=
    Equiv.ofBijective (radialFun a b) ⟨radialFun_injective a b, radialFun_surjective a b⟩
  let h : Cone (joinPt a b) ≃ₜ Smash (conePt a) (conePt b) :=
    Continuous.homeoOfEquivCompactToT2 (f := e) (continuous_radialFun a b)
  let j : Join a b → Smash (conePt a) (conePt b) := fun z => h (coneIn (joinPt a b) z)
  refine ⟨joinI a b, joinK a b, j, h, join_isPointedPushout a b, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y s; rfl
  · intro x y t; rfl
  · exact h.isEmbedding.comp
      (isEmbedding_of_compact_t2 (continuous_coneIn (joinPt a b)) (coneIn_injective (joinPt a b)))
  · change radialPre a b (joinPt a b, 1) = smashPt (conePt a) (conePt b)
    exact radialPre_eq_smashPt (Or.inl rfl)
  · intro q
    induction q using Quotient.inductionOn with
    | h q' =>
      rcases q' with ⟨c, y⟩
      induction c using Quotient.inductionOn with
      | h p =>
        change smashMk (conePt a) (conePt b)
          (coneMk a p.1 (1 * p.2)) (coneMk b y (1 * 1)) =
          smashMk (conePt a) (conePt b) (coneMk a p.1 p.2) (coneMk b y 1)
        rw [one_mul, one_mul]
  · intro q
    induction q using Quotient.inductionOn with
    | h q' =>
      rcases q' with ⟨x, c⟩
      induction c using Quotient.inductionOn with
      | h p =>
        change smashMk (conePt a) (conePt b)
          (coneMk a x (1 * 1)) (coneMk b p.1 (1 * p.2)) =
          smashMk (conePt a) (conePt b) (coneMk a x 1) (coneMk b p.1 p.2)
        rw [one_mul, one_mul]
  · intro z; rfl
  · change radialPre a b (joinPt a b, 0) = smashPt (conePt a) (conePt b)
    exact radialPre_eq_smashPt (Or.inl rfl)
  · intro x y p r; rfl

end ReducedJoinProof

section SingletonProof

lemma coneUnit_subsingleton : Subsingleton (Cone ()) := by
  refine ⟨fun q₁ q₂ => ?_⟩
  induction q₁ using Quotient.inductionOn with
  | h p₁ =>
    induction q₂ using Quotient.inductionOn with
    | h p₂ =>
      exact Quotient.sound (Or.inr ⟨Or.inl (Subsingleton.elim p₁.1 ()),
        Or.inl (Subsingleton.elim p₂.1 ())⟩)

lemma singletonCartesianJoin_proof {A : Type} [TopologicalSpace A] (a : A) :
    SingletonCartesianJoin a := by
  have : Subsingleton (Cone ()) := coneUnit_subsingleton
  refine ⟨?_, ?_⟩
  · refine
      { continuous_f := (continuous_coneIn a).comp continuous_fst |>.prodMk continuous_snd
        continuous_g := continuous_fst.prodMk ((continuous_coneIn ()).comp continuous_snd)
        continuous_i := continuous_fst
        continuous_k := (continuous_coneIn a).comp continuous_fst
        pointed_f := Prod.ext (coneMk_eq_conePt (Or.inl rfl)) rfl
        pointed_g := Prod.ext rfl (Subsingleton.elim _ _)
        pointed_i := rfl
        pointed_k := coneMk_eq_conePt (Or.inl rfl)
        commutes := fun _ => rfl
        universal := by
          intro W _ w u v hu _ hu0 _ huv
          let h : Cone a → W := fun c => u (c, ())
          refine ⟨h, ⟨hu.comp (continuous_id.prodMk continuous_const), hu0, ?_, ?_⟩, ?_⟩
          · rintro ⟨c, ⟨⟩⟩; rfl
          · rintro ⟨x, c⟩
            change u (coneIn a x, ()) = v (x, c)
            have hc : coneIn () () = c := Subsingleton.elim _ _
            rw [← hc]
            exact huv (x, ())
          · rintro h' ⟨_, _, hi', _⟩
            funext c
            exact hi' (c, ()) }
  · refine ⟨{
      toFun := Prod.fst
      invFun := fun c => (c, conePt ())
      left_inv := fun ⟨c, u⟩ => Prod.ext rfl (Subsingleton.elim _ _)
      right_inv := fun _ => rfl
      continuous_toFun := continuous_fst
      continuous_invFun := continuous_id.prodMk continuous_const
    }⟩

end SingletonProof

section TriodObstruction

lemma no_triod_in_real {X : Type*} [TopologicalSpace X]
    (f : X → ℝ) (hf : Continuous f) (hinj : Function.Injective f)
    (p : X) (γ : Fin 3 → I → X)
    (hcont : ∀ i, Continuous (γ i))
    (h0 : ∀ i, γ i 0 = p)
    (h1 : ∀ i, γ i 1 ≠ p)
    (hdisj : ∀ i j, i ≠ j → ∀ t : I, t ≠ 0 → γ i 1 ≠ γ j t) : False := by
  let y : Fin 3 → ℝ := fun i => f (γ i 1)
  have hne : ∀ i : Fin 3, y i ≠ f p := fun i h => h1 i (hinj h)
  have hlt_or_gt : ∀ i : Fin 3, y i < f p ∨ f p < y i :=
    fun i => lt_or_gt_of_ne (hne i)
  have hit_ray : ∀ i j : Fin 3, i ≠ j →
      (f p < y i ∧ y i ≤ y j) ∨ (y j ≤ y i ∧ y i < f p) → False := by
    intro i j hij hord
    let g : ℝ → ℝ := fun t => f (γ j (Set.projIcc (0 : ℝ) 1 zero_le_one t))
    have hg : Continuous g := hf.comp ((hcont j).comp continuous_projIcc)
    have hg0 : g 0 = f p := by
      simp [g, Set.projIcc_left, h0 j]
    have hg1 : g 1 = y j := by
      simp [g, Set.projIcc_right, y]
    obtain ⟨t, ht_mem, hgt⟩ : ∃ t ∈ Set.Icc (0 : ℝ) 1, g t = y i := by
      rcases hord with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · have hmem : y i ∈ Set.Icc (g 0) (g 1) := ⟨by rw [hg0]; exact le_of_lt h1', by rw [hg1]; exact h2'⟩
        exact intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hg.continuousOn hmem
      · have hmem : y i ∈ Set.Icc (g 1) (g 0) := ⟨by rw [hg1]; exact h1', by rw [hg0]; exact le_of_lt h2'⟩
        exact intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hg.continuousOn hmem
    let tI : I := ⟨t, ht_mem⟩
    have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one t = tI :=
      Set.projIcc_of_mem zero_le_one ht_mem
    have heq : γ j tI = γ i 1 := hinj (by simpa [g, hproj, y] using hgt)
    by_cases ht0 : tI = 0
    · rw [ht0, h0 j] at heq
      exact h1 i heq.symm
    · exact hdisj i j hij tI ht0 heq.symm
  rcases hlt_or_gt 0 with h0lt | h0gt
  · rcases hlt_or_gt 1 with h1lt | h1gt
    · rcases le_total (y 0) (y 1) with hle | hle
      · exact hit_ray 1 0 (by decide) (Or.inr ⟨hle, h1lt⟩)
      · exact hit_ray 0 1 (by decide) (Or.inr ⟨hle, h0lt⟩)
    · rcases hlt_or_gt 2 with h2lt | h2gt
      · rcases le_total (y 0) (y 2) with hle | hle
        · exact hit_ray 2 0 (by decide) (Or.inr ⟨hle, h2lt⟩)
        · exact hit_ray 0 2 (by decide) (Or.inr ⟨hle, h0lt⟩)
      · rcases le_total (y 1) (y 2) with hle | hle
        · exact hit_ray 1 2 (by decide) (Or.inl ⟨h1gt, hle⟩)
        · exact hit_ray 2 1 (by decide) (Or.inl ⟨h2gt, hle⟩)
  · rcases hlt_or_gt 1 with h1lt | h1gt
    · rcases hlt_or_gt 2 with h2lt | h2gt
      · rcases le_total (y 1) (y 2) with hle | hle
        · exact hit_ray 2 1 (by decide) (Or.inr ⟨hle, h2lt⟩)
        · exact hit_ray 1 2 (by decide) (Or.inr ⟨hle, h1lt⟩)
      · rcases le_total (y 0) (y 2) with hle | hle
        · exact hit_ray 0 2 (by decide) (Or.inl ⟨h0gt, hle⟩)
        · exact hit_ray 2 0 (by decide) (Or.inl ⟨h2gt, hle⟩)
    · rcases le_total (y 0) (y 1) with hle | hle
      · exact hit_ray 0 1 (by decide) (Or.inl ⟨h0gt, hle⟩)
      · exact hit_ray 1 0 (by decide) (Or.inl ⟨h1gt, hle⟩)

def coneFin3Raw : Fin 3 × I → ℝ :=
  fun p => if p.1 = 1 then (p.2 : ℝ) else if p.1 = 2 then -(p.2 : ℝ) else 0

lemma coneFin3Raw_bad {p : Fin 3 × I} (hp : p ∈ coneBad (0 : Fin 3)) :
    coneFin3Raw p = 0 := by
  rcases p with ⟨x, t⟩
  rcases hp with rfl | rfl
  · simp [coneFin3Raw]
  · simp [coneFin3Raw]

def coneFin3ToReal : Cone (0 : Fin 3) → ℝ :=
  Quotient.lift coneFin3Raw (by
    intro p₁ p₂ h
    rcases h with rfl | ⟨h₁, h₂⟩
    · rfl
    · exact (coneFin3Raw_bad h₁).trans (coneFin3Raw_bad h₂).symm)

lemma continuous_coneFin3ToReal : Continuous coneFin3ToReal := by
  apply continuous_quot_lift
  rw [continuous_iff_continuousAt]
  intro ⟨x, t⟩
  have hopen : IsOpen ({x} ×ˢ (Set.univ : Set I)) :=
    (isOpen_discrete {x}).prod isOpen_univ
  have hmem : (x, t) ∈ ({x} ×ˢ (Set.univ : Set I)) := ⟨rfl, trivial⟩
  have hcont_on : ContinuousOn coneFin3Raw ({x} ×ˢ (Set.univ : Set I)) := by
    fin_cases x
    · refine (continuous_const (y := (0 : ℝ))).continuousOn.congr ?_
      rintro ⟨a, s⟩ ⟨ha, _⟩
      have ha' : a = 0 := ha
      subst ha'
      simp [coneFin3Raw]
    · refine (continuous_subtype_val.comp continuous_snd).continuousOn.congr ?_
      rintro ⟨a, s⟩ ⟨ha, _⟩
      have ha' : a = 1 := ha
      subst ha'
      simp [coneFin3Raw]
    · refine (continuous_subtype_val.comp continuous_snd).neg.continuousOn.congr ?_
      rintro ⟨a, s⟩ ⟨ha, _⟩
      have ha' : a = 2 := ha
      subst ha'
      simp [coneFin3Raw]
  exact hcont_on.continuousAt (hopen.mem_nhds hmem)

lemma coneFin3ToReal_injective : Function.Injective coneFin3ToReal := by
  intro q₁ q₂ h
  induction q₁ using Quotient.inductionOn with
  | h p₁ =>
    rcases p₁ with ⟨x₁, t₁⟩
    induction q₂ using Quotient.inductionOn with
    | h p₂ =>
      rcases p₂ with ⟨x₂, t₂⟩
      change coneFin3Raw (x₁, t₁) = coneFin3Raw (x₂, t₂) at h
      fin_cases x₁ <;> fin_cases x₂ <;> simp [coneFin3Raw] at h
      · exact Quotient.sound (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩)
      · exact Quotient.sound (Or.inr ⟨Or.inl rfl, Or.inr (Subtype.ext h.symm)⟩)
      · exact Quotient.sound (Or.inr ⟨Or.inl rfl, Or.inr h⟩)
      · exact Quotient.sound (Or.inr ⟨Or.inr h, Or.inl rfl⟩)
      · rw [Subtype.ext h]
      · have ht1 : (t₁ : ℝ) = 0 := by linarith [t₁.2.1, t₂.2.1]
        have ht2 : (t₂ : ℝ) = 0 := by linarith [t₁.2.1, t₂.2.1]
        exact Quotient.sound (Or.inr ⟨Or.inr (Subtype.ext ht1), Or.inr (Subtype.ext ht2)⟩)
      · exact Quotient.sound (Or.inr ⟨Or.inr h, Or.inl rfl⟩)
      · have ht1 : (t₁ : ℝ) = 0 := by linarith [t₁.2.1, t₂.2.1]
        have ht2 : (t₂ : ℝ) = 0 := by linarith [t₁.2.1, t₂.2.1]
        exact Quotient.sound (Or.inr ⟨Or.inr (Subtype.ext ht1), Or.inr (Subtype.ext ht2)⟩)
      · rw [Subtype.ext h]

lemma not_homeo_double_cone :
    ¬ Nonempty (Cone (conePt (0 : Fin 3)) ≃ₜ Cone (0 : Fin 3)) := by
  rintro ⟨e⟩
  let half : I := ⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩
  let pts : Fin 3 → Cone (0 : Fin 3) := fun i =>
    match i with
    | ⟨0, _⟩ => coneMk 0 1 1
    | ⟨1, _⟩ => coneMk 0 1 half
    | ⟨2, _⟩ => coneMk 0 2 1
  have hpts_ne_pt : ∀ i : Fin 3, pts i ≠ conePt (0 : Fin 3) := by
    intro i h
    fin_cases i
    · rcases coneMk_eq_conePt_iff.mp h with h1 | h2
      · exact absurd h1 (by decide)
      · exact one_ne_zero h2
    · rcases coneMk_eq_conePt_iff.mp h with h1 | h2
      · exact absurd h1 (by decide)
      · have : ((1 : ℝ) / 2) = 0 := congrArg Subtype.val h2
        norm_num at this
    · rcases coneMk_eq_conePt_iff.mp h with h1 | h2
      · exact absurd h1 (by decide)
      · exact one_ne_zero h2
  have hpts_inj : Function.Injective pts := by
    intro i j hij
    have hval := congrArg coneFin3ToReal hij
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals
      change coneFin3Raw _ = coneFin3Raw _ at hval
      simp [coneFin3Raw, half] at hval
      try norm_num at hval
  let γ : Fin 3 → I → Cone (conePt (0 : Fin 3)) :=
    fun i t => coneMk (conePt (0 : Fin 3)) (pts i) t
  exact no_triod_in_real
    (coneFin3ToReal ∘ e)
    (continuous_coneFin3ToReal.comp e.continuous)
    (coneFin3ToReal_injective.comp e.injective)
    (conePt (conePt (0 : Fin 3)))
    γ
    (fun i => (mk_continuous _).comp (continuous_const.prodMk continuous_id))
    (fun i => coneMk_eq_conePt (Or.inr rfl))
    (fun i h => by
      rcases coneMk_eq_conePt_iff.mp h with h1 | h2
      · exact hpts_ne_pt i h1
      · exact one_ne_zero h2)
    (fun i j hij t ht h => by
      rcases mk_eq_iff.mp h with heq | ⟨hb, _⟩
      · exact hij (hpts_inj (congrArg Prod.fst heq))
      · rcases hb with h1 | h2
        · exact hpts_ne_pt i h1
        · exact one_ne_zero h2)

lemma not_homeo_double_cone_prod :
    ¬ Nonempty (Cone (conePt (0 : Fin 3)) ≃ₜ (Cone (0 : Fin 3) × Cone ())) := by
  rintro ⟨e⟩
  obtain ⟨e2⟩ := (singletonCartesianJoin_proof (0 : Fin 3)).2
  exact not_homeo_double_cone ⟨e.trans e2⟩

lemma not_homeo_ordinary_cone :
    ¬ Nonempty (OrdinaryCone (Fin 3) ≃ₜ Cone (0 : Fin 3)) := by
  rintro ⟨e⟩
  let p : OrdinaryCone (Fin 3) := mk ordinaryBad (0, 0)
  let γ : Fin 3 → I → OrdinaryCone (Fin 3) := fun i t => mk ordinaryBad (i, t)
  exact no_triod_in_real
    (coneFin3ToReal ∘ e)
    (continuous_coneFin3ToReal.comp e.continuous)
    (coneFin3ToReal_injective.comp e.injective)
    p
    γ
    (fun i => (mk_continuous _).comp (continuous_const.prodMk continuous_id))
    (fun i => Quotient.sound (Or.inr ⟨rfl, rfl⟩))
    (fun i h => by
      rcases mk_eq_iff.mp h with heq | ⟨hb, _⟩
      · exact one_ne_zero (congrArg Prod.snd heq)
      · exact one_ne_zero hb)
    (fun i j hij t ht h => by
      rcases mk_eq_iff.mp h with heq | ⟨hb, _⟩
      · exact hij (congrArg Prod.fst heq)
      · exact one_ne_zero hb)

end TriodObstruction

end OMA.P_mo_372100

theorem OMA.solution : type_of% @OMA.S_mo_372100.main :=
  ⟨fun a b => OMA.P_mo_372100.reducedConeJoin_proof a b,
   fun a => OMA.P_mo_372100.singletonCartesianJoin_proof a,
   OMA.P_mo_372100.not_homeo_double_cone,
   OMA.P_mo_372100.not_homeo_double_cone_prod,
   OMA.P_mo_372100.not_homeo_ordinary_cone⟩
