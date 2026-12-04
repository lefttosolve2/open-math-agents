import OMAStatements.S_mo_54348

open Set Topology
open scoped Classical

namespace OMA.P_mo_54348

private def collapseRel {X : Type} (F : Set X) (x y : X) : Prop :=
  x = y ∨ (x ∈ F ∧ y ∈ F)

private def collapseSetoid {X : Type} (F : Set X) : Setoid X where
  r := collapseRel F
  iseqv := {
    refl := fun _ => Or.inl rfl
    symm := by
      rintro x y (rfl | ⟨hx, hy⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨hy, hx⟩
    trans := by
      rintro x y z (rfl | ⟨hx, hy⟩) (rfl | ⟨_, hz⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨‹_›, hz⟩
      · exact Or.inr ⟨hx, hy⟩
      · exact Or.inr ⟨hx, hz⟩
  }

private abbrev CollapseQuot {X : Type} (F : Set X) : Type :=
  Quotient (collapseSetoid F)

private def collapseMap {X : Type} (F : Set X) : X → CollapseQuot F :=
  Quotient.mk (collapseSetoid F)

private lemma collapseMap_eq_iff {X : Type} {F : Set X} {x y : X} :
    collapseMap F x = collapseMap F y ↔ x = y ∨ (x ∈ F ∧ y ∈ F) :=
  Quotient.eq (r := collapseSetoid F)

private lemma collapseMap_isQuotientMap {X : Type} [TopologicalSpace X] (F : Set X) :
    IsQuotientMap (collapseMap F) :=
  isQuotientMap_quotient_mk'

private lemma collapseMap_surjective {X : Type} (F : Set X) :
    Function.Surjective (collapseMap F) :=
  Quotient.mk_surjective

private lemma preimage_image_of_saturated {X : Type} {F V : Set X}
    (hsat : F ⊆ V ∨ Disjoint F V) :
    collapseMap F ⁻¹' (collapseMap F '' V) = V := by
  ext x
  constructor
  · rintro ⟨y, hyV, hyx⟩
    rcases collapseMap_eq_iff.mp hyx with rfl | ⟨hyF, hxF⟩
    · exact hyV
    · rcases hsat with hsub | hdisj
      · exact hsub hxF
      · exact False.elim (Set.disjoint_left.mp hdisj hyF hyV)
  · intro hxV
    exact ⟨x, hxV, rfl⟩

private lemma isOpen_image_of_saturated {X : Type} [TopologicalSpace X] {F V : Set X}
    (hV : IsOpen V) (hsat : F ⊆ V ∨ Disjoint F V) :
    IsOpen (collapseMap F '' V) := by
  change IsOpen (collapseMap F ⁻¹' (collapseMap F '' V))
  rw [preimage_image_of_saturated hsat]
  exact hV

private lemma disjoint_image_of_saturated {X : Type} {F V₁ V₂ : Set X}
    (hdisj : Disjoint V₁ V₂) (hsat₁ : F ⊆ V₁ ∨ Disjoint F V₁) :
    Disjoint (collapseMap F '' V₁) (collapseMap F '' V₂) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨x, hx₁, rfl⟩ ⟨y, hy₂, hyx⟩
  have hx₂ : y ∈ collapseMap F ⁻¹' (collapseMap F '' V₁) := ⟨x, hx₁, hyx.symm⟩
  rw [preimage_image_of_saturated hsat₁] at hx₂
  exact Set.disjoint_left.mp hdisj hx₂ hy₂

private lemma collapseMap_isClosed_iff {X : Type} [TopologicalSpace X] {F : Set X}
    {s : Set (CollapseQuot F)} :
    IsClosed s ↔ IsClosed (collapseMap F ⁻¹' s) := by
  rw [← isOpen_compl_iff, ← isOpen_compl_iff, ← preimage_compl]
  rfl

private lemma collapseQuot_t1 {X : Type} [TopologicalSpace X] [T1Space X]
    {F : Set X} (hF : IsClosed F) :
    T1Space (CollapseQuot F) := by
  refine ⟨fun z => ?_⟩
  rcases collapseMap_surjective F z with ⟨x, rfl⟩
  rw [collapseMap_isClosed_iff]
  by_cases hxF : x ∈ F
  · have hpre : collapseMap F ⁻¹' {collapseMap F x} = F := by
      ext y
      simp only [mem_preimage, mem_singleton_iff, collapseMap_eq_iff]
      constructor
      · rintro (rfl | ⟨hyF, _⟩)
        · exact hxF
        · exact hyF
      · intro hyF
        exact Or.inr ⟨hyF, hxF⟩
    rw [hpre]
    exact hF
  · have hpre : collapseMap F ⁻¹' {collapseMap F x} = {x} := by
      ext y
      simp only [mem_preimage, mem_singleton_iff, collapseMap_eq_iff]
      constructor
      · rintro (rfl | ⟨_, hxF'⟩)
        · rfl
        · exact False.elim (hxF hxF')
      · rintro rfl
        exact Or.inl rfl
    rw [hpre]
    exact isClosed_singleton

private lemma preimage_subset_or_disjoint {X : Type} {F : Set X} (A : Set (CollapseQuot F)) :
    F ⊆ collapseMap F ⁻¹' A ∨ Disjoint F (collapseMap F ⁻¹' A) := by
  by_cases hne : ∃ x ∈ F, collapseMap F x ∈ A
  · rcases hne with ⟨x, hxF, hxA⟩
    left
    intro y hyF
    have heq : collapseMap F y = collapseMap F x := collapseMap_eq_iff.mpr (Or.inr ⟨hyF, hxF⟩)
    simpa [mem_preimage, heq] using hxA
  · right
    refine Set.disjoint_left.mpr ?_
    intro x hxF hxA
    exact hne ⟨x, hxF, hxA⟩

private lemma collapseQuot_normal {X : Type} [TopologicalSpace X] [NormalSpace X]
    {F : Set X} (hF : IsClosed F) :
    NormalSpace (CollapseQuot F) := by
  refine ⟨fun A B hA hB hAB => ?_⟩
  have hA' : IsClosed (collapseMap F ⁻¹' A) := collapseMap_isClosed_iff.mp hA
  have hB' : IsClosed (collapseMap F ⁻¹' B) := collapseMap_isClosed_iff.mp hB
  have hAB' : Disjoint (collapseMap F ⁻¹' A) (collapseMap F ⁻¹' B) :=
    hAB.preimage (collapseMap F)
  obtain ⟨W₁, W₂, hW₁, hW₂, hAW₁, hBW₂, hW₁W₂⟩ := normal_separation hA' hB' hAB'
  have finish : ∀ (V₁ V₂ : Set X), IsOpen V₁ → IsOpen V₂ →
      collapseMap F ⁻¹' A ⊆ V₁ → collapseMap F ⁻¹' B ⊆ V₂ →
      Disjoint V₁ V₂ →
      (F ⊆ V₁ ∨ Disjoint F V₁) → (F ⊆ V₂ ∨ Disjoint F V₂) →
      SeparatedNhds A B := by
    intro V₁ V₂ hV₁ hV₂ hAV₁ hBV₂ hV₁₂ hsat₁ hsat₂
    refine ⟨collapseMap F '' V₁, collapseMap F '' V₂,
      isOpen_image_of_saturated hV₁ hsat₁,
      isOpen_image_of_saturated hV₂ hsat₂, ?_, ?_,
      disjoint_image_of_saturated hV₁₂ hsat₁⟩
    · intro z hzA
      rcases collapseMap_surjective F z with ⟨x, rfl⟩
      exact ⟨x, hAV₁ hzA, rfl⟩
    · intro z hzB
      rcases collapseMap_surjective F z with ⟨x, rfl⟩
      exact ⟨x, hBV₂ hzB, rfl⟩
  rcases preimage_subset_or_disjoint (F := F) A with hFA | hFA_disj
  · have hFB_disj : Disjoint F (collapseMap F ⁻¹' B) := hAB'.mono_left hFA
    refine finish W₁ (W₂ \ F) hW₁ (hW₂.sdiff hF) hAW₁ ?_
      (hW₁W₂.mono_right sdiff_subset) (Or.inl (hFA.trans hAW₁))
      (Or.inr disjoint_sdiff_self_right)
    intro x hxB
    exact ⟨hBW₂ hxB, fun hxF => Set.disjoint_left.mp hFB_disj hxF hxB⟩
  · rcases preimage_subset_or_disjoint (F := F) B with hFB | hFB_disj
    · refine finish (W₁ \ F) W₂ (hW₁.sdiff hF) hW₂ ?_ hBW₂
        (hW₁W₂.mono_left sdiff_subset) (Or.inr disjoint_sdiff_self_right)
        (Or.inl (hFB.trans hBW₂))
      intro x hxA
      exact ⟨hAW₁ hxA, fun hxF => Set.disjoint_left.mp hFA_disj hxF hxA⟩
    · refine finish (W₁ \ F) (W₂ \ F) (hW₁.sdiff hF) (hW₂.sdiff hF) ?_ ?_
        (hW₁W₂.mono sdiff_subset sdiff_subset)
        (Or.inr disjoint_sdiff_self_right) (Or.inr disjoint_sdiff_self_right)
      · intro x hxA
        exact ⟨hAW₁ hxA, fun hxF => Set.disjoint_left.mp hFA_disj hxF hxA⟩
      · intro x hxB
        exact ⟨hBW₂ hxB, fun hxF => Set.disjoint_left.mp hFB_disj hxF hxB⟩

private lemma collapseQuot_t4 {X : Type} [TopologicalSpace X] [T4Space X]
    {F : Set X} (hF : IsClosed F) :
    T4Space (CollapseQuot F) := by
  have : T1Space (CollapseQuot F) := collapseQuot_t1 hF
  have : NormalSpace (CollapseQuot F) := collapseQuot_normal hF
  exact {}

end OMA.P_mo_54348

theorem OMA.solution : type_of% @OMA.S_mo_54348.main := by
  intro X _ _ hnc
  rw [isCompact_iff_finite_subcover] at hnc
  have hcov : ∃ (I : Type) (U : I → Set X),
      (∀ i, IsOpen (U i)) ∧ (univ ⊆ ⋃ i, U i) ∧ ∀ t : Finset I, ¬ univ ⊆ ⋃ i ∈ t, U i := by
    by_contra h
    apply hnc
    intro I U hU_open hU_cov
    by_contra hno
    exact h ⟨I, U, hU_open, hU_cov, fun t ht => hno ⟨t, ht⟩⟩
  rcases hcov with ⟨I, U, hU_open, hU_cov, hU_no_fin⟩
  let F : I → Set X := fun i => (U i)ᶜ
  have hF_closed : ∀ i, IsClosed (F i) := fun i => (hU_open i).isClosed_compl
  refine ⟨I, fun i => OMA.P_mo_54348.CollapseQuot (F i),
    fun i => inferInstance,
    fun i => OMA.P_mo_54348.collapseQuot_t4 (hF_closed i),
    fun i => OMA.P_mo_54348.collapseMap (F i),
    fun i => OMA.P_mo_54348.collapseMap_isQuotientMap (F i),
    ?_, ?_, ?_⟩
  · intro x y hxy
    have hx_cov : x ∈ ⋃ i, U i := hU_cov (mem_univ x)
    rcases mem_iUnion.mp hx_cov with ⟨i, hxi⟩
    have hi : OMA.P_mo_54348.collapseMap (F i) x = OMA.P_mo_54348.collapseMap (F i) y :=
      congrFun hxy i
    rcases OMA.P_mo_54348.collapseMap_eq_iff.mp hi with rfl | ⟨hxF, _⟩
    · rfl
    · exact False.elim (hxF hxi)
  · intro x
    have hx_cov : x ∈ ⋃ i, U i := hU_cov (mem_univ x)
    rcases mem_iUnion.mp hx_cov with ⟨i, hxi⟩
    refine ⟨i, U i, hU_open i, hxi, ?_⟩
    intro a ha b hb hab
    rcases OMA.P_mo_54348.collapseMap_eq_iff.mp hab with rfl | ⟨haF, _⟩
    · rfl
    · exact False.elim (haF ha)
  · intro s hinj
    have htwo : ∃ a b : X, a ≠ b ∧ (∀ i ∈ s, a ∈ F i) ∧ (∀ i ∈ s, b ∈ F i) := by
      have hne1 : ∃ a : X, ∀ i ∈ s, a ∈ F i := by
        by_contra h1
        apply hU_no_fin s
        intro x _
        by_contra hx
        apply h1
        refine ⟨x, fun i hi => ?_⟩
        intro hxi
        exact hx (mem_iUnion₂.mpr ⟨i, hi, hxi⟩)
      rcases hne1 with ⟨a, ha⟩
      have ha_cov : a ∈ ⋃ i, U i := hU_cov (mem_univ a)
      rcases mem_iUnion.mp ha_cov with ⟨j, haj⟩
      have hne2 : ∃ b : X, ∀ i ∈ insert j s, b ∈ F i := by
        by_contra h2
        apply hU_no_fin (insert j s)
        intro x _
        by_contra hx
        apply h2
        refine ⟨x, fun i hi => ?_⟩
        intro hxi
        exact hx (mem_iUnion₂.mpr ⟨i, hi, hxi⟩)
      rcases hne2 with ⟨b, hb⟩
      have hab : a ≠ b := by
        rintro rfl
        exact hb j (Finset.mem_insert_self j s) haj
      exact ⟨a, b, hab, ha, fun i hi => hb i (Finset.mem_insert_of_mem hi)⟩
    rcases htwo with ⟨a, b, hab, ha, hb⟩
    have heq : (fun x (i : s) => OMA.P_mo_54348.collapseMap (F i.val) x) a =
        (fun x (i : s) => OMA.P_mo_54348.collapseMap (F i.val) x) b := by
      funext ⟨i, hi⟩
      exact OMA.P_mo_54348.collapseMap_eq_iff.mpr (Or.inr ⟨ha i hi, hb i hi⟩)
    exact hab (hinj heq)
