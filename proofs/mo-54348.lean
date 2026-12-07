import OMAStatements.S_mo_54348

open Set Topology

namespace OMA.S_mo_54348_Proof

/-- Equivalence relation collapsing a closed set `F` to a single point. -/
private def collapseSetoid {X : Type} (F : Set X) : Setoid X where
  r x y := x = y ∨ (x ∈ F ∧ y ∈ F)
  iseqv := {
    refl := fun _ => Or.inl rfl
    symm := fun h => h.elim (fun h => Or.inl h.symm) (fun ⟨hx, hy⟩ => Or.inr ⟨hy, hx⟩)
    trans := fun h1 h2 => by
      rcases h1 with rfl | ⟨hx, hy⟩
      · exact h2
      · rcases h2 with rfl | ⟨_, hz⟩
        · exact Or.inr ⟨hx, hy⟩
        · exact Or.inr ⟨hx, hz⟩
  }

/-- The quotient space collapsing `F` to a point. -/
private abbrev Collapse {X : Type} (F : Set X) : Type :=
  Quotient (collapseSetoid F)

private instance instTopCollapse {X : Type} [TopologicalSpace X] (F : Set X) :
    TopologicalSpace (Collapse F) :=
  instTopologicalSpaceQuotient

private def collapseMk {X : Type} (F : Set X) : X → Collapse F :=
  Quotient.mk (collapseSetoid F)

private lemma isQuotientMap_collapseMk {X : Type} [TopologicalSpace X] (F : Set X) :
    IsQuotientMap (collapseMk F) :=
  isQuotientMap_quotient_mk'

private lemma collapseMk_eq_iff {X : Type} {F : Set X} {x y : X} :
    collapseMk F x = collapseMk F y ↔ x = y ∨ (x ∈ F ∧ y ∈ F) :=
  Quotient.eq (r := collapseSetoid F)

private lemma collapse_t1 {X : Type} [TopologicalSpace X] [T1Space X]
    {F : Set X} (hF : IsClosed F) : T1Space (Collapse F) := by
  refine ⟨fun q => ?_⟩
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  rw [← (isQuotientMap_collapseMk F).isClosed_preimage]
  by_cases hx : x ∈ F
  · have hpre : collapseMk F ⁻¹' {collapseMk F x} = F := by
      ext y
      simp only [mem_preimage, mem_singleton_iff, collapseMk_eq_iff]
      exact ⟨fun h => h.elim (fun h => h ▸ hx) (fun ⟨hy, _⟩ => hy), fun hy => Or.inr ⟨hy, hx⟩⟩
    change IsClosed (collapseMk F ⁻¹' {collapseMk F x})
    rw [hpre]
    exact hF
  · have hpre : collapseMk F ⁻¹' {collapseMk F x} = {x} := by
      ext y
      simp only [mem_preimage, mem_singleton_iff, collapseMk_eq_iff]
      exact ⟨fun h => h.elim id (fun ⟨_, hx'⟩ => (hx hx').elim), fun h => Or.inl h⟩
    change IsClosed (collapseMk F ⁻¹' {collapseMk F x})
    rw [hpre]
    exact isClosed_singleton

private lemma isOpen_image_of_saturated {X : Type} [TopologicalSpace X]
    {F W : Set X} (hW : IsOpen W)
    (hsat : F ⊆ W ∨ Disjoint F W) :
    IsOpen (collapseMk F '' W) := by
  rw [← (isQuotientMap_collapseMk F).isOpen_preimage]
  have hpre : collapseMk F ⁻¹' (collapseMk F '' W) = W := by
    ext x
    simp only [mem_preimage, mem_image, collapseMk_eq_iff]
    constructor
    · rintro ⟨y, hyW, rfl | ⟨hyF, hxF⟩⟩
      · exact hyW
      · rcases hsat with hsub | hdisj
        · exact hsub hxF
        · exact (Set.disjoint_left.mp hdisj hyF hyW).elim
    · intro hxW
      exact ⟨x, hxW, Or.inl rfl⟩
  rw [hpre]
  exact hW

private lemma collapse_normal {X : Type} [TopologicalSpace X] [T4Space X]
    {F : Set X} (hF : IsClosed F) : NormalSpace (Collapse F) := by
  refine ⟨fun s t hs ht hst => ?_⟩
  have hs' : IsClosed (collapseMk F ⁻¹' s) := hs.preimage (isQuotientMap_collapseMk F).continuous
  have ht' : IsClosed (collapseMk F ⁻¹' t) := ht.preimage (isQuotientMap_collapseMk F).continuous
  have hdisj : Disjoint (collapseMk F ⁻¹' s) (collapseMk F ⁻¹' t) := hst.preimage (collapseMk F)
  obtain ⟨U, V, hU, hV, hsU, htV, hUV⟩ := normal_separation hs' ht' hdisj
  by_cases hFs : (F ∩ collapseMk F ⁻¹' s).Nonempty
  · obtain ⟨x₀, hx₀F, hx₀s⟩ := hFs
    have hF_sub_s : F ⊆ collapseMk F ⁻¹' s := by
      intro y hyF
      have heq : collapseMk F y = collapseMk F x₀ := collapseMk_eq_iff.mpr (Or.inr ⟨hyF, hx₀F⟩)
      show collapseMk F y ∈ s
      rw [heq]
      exact hx₀s
    have hF_sub_U : F ⊆ U := hF_sub_s.trans hsU
    have hF_disj_V : Disjoint F V := hUV.mono_left hF_sub_U
    refine ⟨collapseMk F '' U, collapseMk F '' V,
      isOpen_image_of_saturated hU (Or.inl hF_sub_U),
      isOpen_image_of_saturated hV (Or.inr hF_disj_V),
      ?_, ?_, ?_⟩
    · intro q hq
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q
      exact ⟨x, hsU hq, rfl⟩
    · intro q hq
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q
      exact ⟨x, htV hq, rfl⟩
    · rw [Set.disjoint_left]
      rintro q ⟨x, hxU, rfl⟩ ⟨y, hyV, hyq⟩
      rcases collapseMk_eq_iff.mp hyq with rfl | ⟨hyF, _⟩
      · exact Set.disjoint_left.mp hUV hxU hyV
      · exact Set.disjoint_left.mp hF_disj_V hyF hyV
  · by_cases hFt : (F ∩ collapseMk F ⁻¹' t).Nonempty
    · obtain ⟨x₀, hx₀F, hx₀t⟩ := hFt
      have hF_sub_t : F ⊆ collapseMk F ⁻¹' t := by
        intro y hyF
        have heq : collapseMk F y = collapseMk F x₀ := collapseMk_eq_iff.mpr (Or.inr ⟨hyF, hx₀F⟩)
        show collapseMk F y ∈ t
        rw [heq]
        exact hx₀t
      have hF_sub_V : F ⊆ V := hF_sub_t.trans htV
      have hF_disj_U : Disjoint F U := hUV.symm.mono_left hF_sub_V
      refine ⟨collapseMk F '' U, collapseMk F '' V,
        isOpen_image_of_saturated hU (Or.inr hF_disj_U),
        isOpen_image_of_saturated hV (Or.inl hF_sub_V),
        ?_, ?_, ?_⟩
      · intro q hq
        obtain ⟨x, rfl⟩ := Quotient.exists_rep q
        exact ⟨x, hsU hq, rfl⟩
      · intro q hq
        obtain ⟨x, rfl⟩ := Quotient.exists_rep q
        exact ⟨x, htV hq, rfl⟩
      · rw [Set.disjoint_left]
        rintro q ⟨x, hxU, rfl⟩ ⟨y, hyV, hyq⟩
        rcases collapseMk_eq_iff.mp hyq with rfl | ⟨_, hxF⟩
        · exact Set.disjoint_left.mp hUV hxU hyV
        · exact Set.disjoint_left.mp hF_disj_U hxF hxU
    · have hF_disj_s : Disjoint F (collapseMk F ⁻¹' s) := Set.not_nonempty_iff_eq_empty.mp hFs |>
        fun h => Set.disjoint_iff_inter_eq_empty.mpr h
      have hF_disj_t : Disjoint F (collapseMk F ⁻¹' t) := Set.not_nonempty_iff_eq_empty.mp hFt |>
        fun h => Set.disjoint_iff_inter_eq_empty.mpr h
      let U' := U \ F
      let V' := V \ F
      have hU' : IsOpen U' := hU.sdiff hF
      have hV' : IsOpen V' := hV.sdiff hF
      have hF_disj_U' : Disjoint F U' := disjoint_sdiff_self_right
      have hF_disj_V' : Disjoint F V' := disjoint_sdiff_self_right
      refine ⟨collapseMk F '' U', collapseMk F '' V',
        isOpen_image_of_saturated hU' (Or.inr hF_disj_U'),
        isOpen_image_of_saturated hV' (Or.inr hF_disj_V'),
        ?_, ?_, ?_⟩
      · intro q hq
        obtain ⟨x, rfl⟩ := Quotient.exists_rep q
        exact ⟨x, ⟨hsU hq, fun hxF => Set.disjoint_left.mp hF_disj_s hxF hq⟩, rfl⟩
      · intro q hq
        obtain ⟨x, rfl⟩ := Quotient.exists_rep q
        exact ⟨x, ⟨htV hq, fun hxF => Set.disjoint_left.mp hF_disj_t hxF hq⟩, rfl⟩
      · rw [Set.disjoint_left]
        rintro q ⟨x, hxU', rfl⟩ ⟨y, hyV', hyq⟩
        rcases collapseMk_eq_iff.mp hyq with rfl | ⟨hyF, _⟩
        · exact Set.disjoint_left.mp hUV hxU'.1 hyV'.1
        · exact hyV'.2 hyF

private lemma collapse_t4 {X : Type} [TopologicalSpace X] [T4Space X]
    {F : Set X} (hF : IsClosed F) : T4Space (Collapse F) :=
  let _ := collapse_t1 hF
  let _ := collapse_normal hF
  {}

private theorem main_proof :
    ∀ (X : Type) [TopologicalSpace X] [T4Space X], ¬ IsCompact (univ : Set X) →
      ∃ (I : Type) (Q : I → Type) (top : ∀ i, TopologicalSpace (Q i))
        (_ : ∀ i, @T4Space (Q i) (top i)) (q : ∀ i, X → Q i),
        (∀ i, IsQuotientMap (q i)) ∧
        Function.Injective (fun x i => q i x) ∧
        (∀ x, ∃ (i : I) (V : Set X), IsOpen V ∧ x ∈ V ∧ InjOn (q i) V) ∧
        ∀ s : Finset I, ¬ Function.Injective (fun x (i : s) => q i x) := by
  intro X _ _ hnc
  rw [isCompact_iff_finite_subcover] at hnc
  push Not at hnc
  obtain ⟨ι, U, hU_open, hU_cov, hU_nofin⟩ := hnc
  -- Restrict to the Type-level index `I := {S : Set X // ∃ i : ι, U i = S}`
  let I : Type := {S : Set X // ∃ i : ι, U i = S}
  let V : I → Set X := fun i => i.1
  have hV_open : ∀ i : I, IsOpen (V i) := by
    rintro ⟨S, i, rfl⟩
    exact hU_open i
  have hV_cov : ∀ x : X, ∃ i : I, x ∈ V i := by
    intro x
    have hx : x ∈ ⋃ i, U i := hU_cov (mem_univ x)
    rcases mem_iUnion.mp hx with ⟨i, hi⟩
    exact ⟨⟨U i, i, rfl⟩, hi⟩
  have hV_nofin : ∀ s : Finset I, ¬ (univ ⊆ ⋃ i ∈ s, V i) := by
    classical
    intro s hs
    let t : Finset ι := s.image (fun i => Classical.choose i.2)
    apply hU_nofin t
    intro x hx
    have hx' := hs hx
    rcases mem_iUnion₂.mp hx' with ⟨i, his, hxi⟩
    refine mem_iUnion₂.mpr ⟨Classical.choose i.2, Finset.mem_image_of_mem _ his, ?_⟩
    rw [Classical.choose_spec i.2]
    exact hxi
  refine ⟨I, fun i => Collapse (V i)ᶜ, fun i => instTopCollapse (V i)ᶜ,
    fun i => collapse_t4 (hV_open i).isClosed_compl,
    fun i => collapseMk (V i)ᶜ,
    fun i => isQuotientMap_collapseMk (V i)ᶜ,
    ?_, ?_, ?_⟩
  · -- Function.Injective (fun x i => collapseMk (V i)ᶜ x)
    intro x y hxy
    obtain ⟨i, hxi⟩ := hV_cov x
    have hi : collapseMk (V i)ᶜ x = collapseMk (V i)ᶜ y := congrFun hxy i
    rcases collapseMk_eq_iff.mp hi with rfl | ⟨hxF, _⟩
    · rfl
    · exact (hxF hxi).elim
  · -- Local injectivity on open neighborhoods
    intro x
    obtain ⟨i, hxi⟩ := hV_cov x
    refine ⟨i, V i, hV_open i, hxi, ?_⟩
    intro y hy z hz hyz
    rcases collapseMk_eq_iff.mp hyz with rfl | ⟨hyF, _⟩
    · rfl
    · exact (hyF hy).elim
  · -- No finite subfamily is injective
    classical
    intro s hinj
    -- The uncovered set `R = (⋃ i ∈ s, V i)ᶜ` must have at least 2 points
    let R : Set X := (⋃ i ∈ s, V i)ᶜ
    have hR_nonempty : R.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      apply hV_nofin s
      intro x _
      by_contra hnot
      have : x ∈ R := hnot
      rw [hempty] at this
      exact this
    obtain ⟨x₀, hx₀R⟩ := hR_nonempty
    obtain ⟨i₀, hx₀i₀⟩ := hV_cov x₀
    let s' : Finset I := insert i₀ s
    have hR'_nonempty : (⋃ i ∈ s', V i)ᶜ.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      apply hV_nofin s'
      intro x _
      by_contra hnot
      have : x ∈ (⋃ i ∈ s', V i)ᶜ := hnot
      rw [hempty] at this
      exact this
    obtain ⟨x₁, hx₁R'⟩ := hR'_nonempty
    have hx₁R : x₁ ∈ R := by
      intro hmem
      apply hx₁R'
      rcases mem_iUnion₂.mp hmem with ⟨i, his, hxi⟩
      exact mem_iUnion₂.mpr ⟨i, Finset.mem_insert_of_mem his, hxi⟩
    have hne : x₀ ≠ x₁ := by
      intro heq
      apply hx₁R'
      rw [← heq]
      exact mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self i₀ s, hx₀i₀⟩
    have heq_fn : (fun i : s => collapseMk (V i.1)ᶜ x₀) = (fun i : s => collapseMk (V i.1)ᶜ x₁) := by
      funext ⟨i, his⟩
      rw [collapseMk_eq_iff]
      refine Or.inr ⟨?_, ?_⟩
      · intro hmem
        exact hx₀R (mem_iUnion₂.mpr ⟨i, his, hmem⟩)
      · intro hmem
        exact hx₁R (mem_iUnion₂.mpr ⟨i, his, hmem⟩)
    exact hne (hinj heq_fn)

end OMA.S_mo_54348_Proof

theorem OMA.solution : type_of% @OMA.S_mo_54348.main :=
  OMA.S_mo_54348_Proof.main_proof
