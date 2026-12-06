import OMAStatements.S_mo_54348

open Set Topology

private def collapse {X : Type} (V : Set X) : Setoid X where
  r x y := x = y ∨ x ∉ V ∧ y ∉ V
  iseqv := ⟨fun _ => Or.inl rfl, by
    rintro x y (h | ⟨hx, hy⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨hy, hx⟩, by
    rintro x y z (rfl | ⟨hx, hy⟩) (rfl | ⟨hy', hz⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨hy', hz⟩
    · exact Or.inr ⟨hx, hy⟩
    · exact Or.inr ⟨hx, hz⟩⟩

private def quotientMap {X : Type} (V : Set X) : X → Quotient (collapse V) := @Quotient.mk' X (collapse V)

private lemma quotientMap_eq {X : Type} {V : Set X} {x y : X} :
    quotientMap V x = quotientMap V y ↔ x = y ∨ x ∉ V ∧ y ∉ V := Quotient.eq''

private lemma collapse_t4 {X : Type} [TopologicalSpace X] [T4Space X]
    {V : Set X} (hV : IsOpen V) : T4Space (Quotient (collapse V)) := by
  let q := quotientMap V
  have hq : IsQuotientMap q := isQuotientMap_quotient_mk'
  have hT1 : T1Space (Quotient (collapse V)) := by
    constructor
    intro x
    obtain ⟨x, rfl⟩ := hq.surjective x
    apply hq.isClosed_preimage.mp
    by_cases hx : x ∈ V
    · have he : q ⁻¹' {q x} = {x} := by
        ext y
        simp [q, quotientMap_eq, hx]
      rw [he]
      exact isClosed_singleton
    · have he : q ⁻¹' {q x} = Vᶜ := by
        ext y
        change q y = q x ↔ y ∉ V
        rw [quotientMap_eq]
        exact ⟨fun h => h.elim (fun e => e.symm ▸ hx) And.left, fun h => Or.inr ⟨h, hx⟩⟩
      rw [he]
      exact hV.isClosed_compl
  refine { toT1Space := hT1, toNormalSpace := ⟨?_⟩ }
  intro C D hC hD hCD
  let c := q ⁻¹' C
  let d := q ⁻¹' D
  have hdis : Disjoint c d := hCD.preimage q
  obtain ⟨U, W, hU, hW, hc, hd, hUW⟩ :=
    normal_separation (hC.preimage hq.continuous) (hD.preimage hq.continuous) hdis
  have separate (E : Set (Quotient (collapse V))) {P : Set X}
      (hP : IsOpen P) (hEP : q ⁻¹' E ⊆ P) :
      ∃ S : Set X, IsOpen S ∧ q ⁻¹' E ⊆ S ∧ S ⊆ P ∧ q ⁻¹' (q '' S) = S := by
    by_cases hw : Vᶜ ⊆ q ⁻¹' E
    · refine ⟨P, hP, hEP, Subset.rfl, ?_⟩
      refine Subset.antisymm ?_ (subset_preimage_image q P)
      rintro x ⟨y, hy, hxy⟩
      rcases quotientMap_eq.mp hxy with rfl | ⟨_, hx⟩
      · exact hy
      · exact hEP (hw hx)
    · refine ⟨P ∩ V, hP.inter hV, ?_, inter_subset_left, ?_⟩
      · intro x hx
        refine ⟨hEP hx, ?_⟩
        by_contra hn
        apply hw
        intro y hy
        have hxy : q y = q x := quotientMap_eq.mpr (Or.inr ⟨hy, hn⟩)
        change q y ∈ E
        rw [hxy]
        exact hx
      · refine Subset.antisymm ?_ (subset_preimage_image q _)
        rintro x ⟨y, hy, hxy⟩
        exact (quotientMap_eq.mp hxy).elim (fun h => h ▸ hy) (fun h => (h.1 hy.2).elim)
  obtain ⟨U', hU', hCU', hU's, hU'sat⟩ := separate C hU hc
  obtain ⟨W', hW', hDW', hW's, hW'sat⟩ := separate D hW hd
  refine ⟨q '' U', q '' W', ?_, ?_, ?_, ?_, ?_⟩
  · apply hq.isOpen_preimage.mp
    rw [hU'sat]
    exact hU'
  · apply hq.isOpen_preimage.mp
    rw [hW'sat]
    exact hW'
  · intro x hx
    obtain ⟨y, rfl⟩ := hq.surjective x
    exact ⟨y, hCU' hx, rfl⟩
  · intro x hx
    obtain ⟨y, rfl⟩ := hq.surjective x
    exact ⟨y, hDW' hx, rfl⟩
  · apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨y, rfl⟩ := hq.surjective x
    have hu : y ∈ U' := by
      rw [← hU'sat]
      exact hx
    have hw : y ∈ W' := by
      rw [← hW'sat]
      exact hy
    exact disjoint_left.mp hUW (hU's hu) (hW's hw)

theorem OMA.solution : type_of% @OMA.S_mo_54348.main := by
  classical
  intro X _ _ hX
  rw [isCompact_iff_finite_subcover] at hX
  push Not at hX
  obtain ⟨I, V, ho, hcover, hfin⟩ := hX
  refine ⟨I, fun i => Quotient (collapse (V i)), fun _ => inferInstance,
    fun i => collapse_t4 (ho i), fun i => quotientMap (V i),
    fun _ => isQuotientMap_quotient_mk', ?_, ?_, ?_⟩
  · intro x y h
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover (mem_univ x))
    exact (quotientMap_eq.mp (congrFun h i)).elim id fun hx => (hx.1 hi).elim
  · intro x
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover (mem_univ x))
    exact ⟨i, V i, ho i, hi, fun _ hx _ _ h => (quotientMap_eq.mp h).elim id
      fun h => (h.1 hx).elim⟩
  · intro s hinj
    have hnot : ∀ t : Finset I, ∃ x : X, ∀ i ∈ t, x ∉ V i := by
      intro t
      by_contra! ht
      apply hfin t
      intro x _
      obtain ⟨i, hi, hx⟩ := ht x
      exact mem_iUnion₂.mpr ⟨i, hi, hx⟩
    obtain ⟨x, hx⟩ := hnot s
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover (mem_univ x))
    obtain ⟨y, hy⟩ := hnot (insert i s)
    have hxy : x = y := hinj (funext fun j =>
      quotientMap_eq.mpr (Or.inr ⟨hx j.1 j.2, hy j.1 (Finset.mem_insert_of_mem j.2)⟩))
    exact hy i (Finset.mem_insert_self i s) (hxy ▸ hi)
