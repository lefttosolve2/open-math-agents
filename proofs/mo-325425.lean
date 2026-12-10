import OMAStatements.S_mo_325425

open Set

namespace OMA.S_mo_325425

private theorem borel_open_approximation {B : Set ℝ} (hB : MeasurableSet B) :
    ∃ U : Set ℝ, IsOpen U ∧ IsMeagre (B \ U) ∧ IsMeagre (U \ B) := by
  obtain ⟨U, hU, heq⟩ := hB.baireMeasurableSet.residualEq_isOpen
  refine ⟨U, hU, ?_, ?_⟩
  · unfold IsMeagre
    filter_upwards [heq] with x hx
    intro h
    exact h.2 (Eq.mp hx h.1)
  · unfold IsMeagre
    filter_upwards [heq] with x hx
    intro h
    exact h.2 (Eq.mpr hx h.1)

private theorem rational_range_meagre :
    IsMeagre (range (fun q : ℚ => (q : ℝ))) := by
  rw [← iUnion_singleton_eq_range]
  apply isMeagre_iUnion
  intro q
  apply IsNowhereDense.isMeagre
  exact (isClosed_singleton.isNowhereDense_iff).2 (interior_singleton _)

private theorem rational_range_ne_univ :
    range (fun q : ℚ => (q : ℝ)) ≠ univ := by
  intro h
  exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty (h ▸ rational_range_meagre)

private theorem rational_point_in_open {U : Set ℝ} (hU : IsOpen U) (hne : U.Nonempty) :
    (U ∩ range (fun q : ℚ => (q : ℝ))).Nonempty :=
  Rat.denseRange_cast.inter_open_nonempty U hU hne

end OMA.S_mo_325425

open OMA.S_mo_325425

theorem OMA.solution : type_of% @OMA.S_mo_325425.main := by
  rintro ⟨T, hT, _, _, hfine, hborel, hclosed, hnowhere⟩
  let Q : Set ℝ := range (fun q : ℚ => (q : ℝ))
  have hQmeagre : @IsMeagre ℝ usualTopology Q := rational_range_meagre
  have hQne : Q ≠ univ := rational_range_ne_univ
  obtain ⟨x, hxQ⟩ := nonempty_compl.mpr hQne
  let : TopologicalSpace ℝ := T
  let : T35Space ℝ := hT
  have hQclosed : IsClosed Q := hclosed Q ((hnowhere Q).2 hQmeagre)
  have no_open_meagre (A : Set ℝ) (hA : IsOpen A)
      (hm : @IsMeagre ℝ usualTopology A) : A = ∅ := by
    have hd : interior (closure A) = ∅ := (hnowhere A).2 hm
    exact eq_empty_of_subset_empty (hd ▸ hA.subset_interior_closure)
  obtain ⟨C, hC, hCclosed, hCQ⟩ :=
    exists_mem_nhds_isClosed_subset (hQclosed.isOpen_compl.mem_nhds hxQ)
  let B := interior (closure (interior C))
  have hBx : x ∈ B :=
    isOpen_interior.subset_interior_closure (mem_interior_iff_mem_nhds.mpr hC)
  have hBQ : B ⊆ Qᶜ :=
    interior_subset.trans ((closure_minimal interior_subset hCclosed).trans hCQ)
  have hBreg : interior (closure B) = B := interior_closure_idem
  obtain ⟨U, hU, hBU, hUB⟩ := borel_open_approximation (hborel B hBreg)
  have hUne : U.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sdiff_empty] at hBU
    have hempty := no_open_meagre B isOpen_interior hBU
    exact (hempty ▸ hBx : x ∈ (∅ : Set ℝ))
  have hUopen : IsOpen U := hfine U hU
  have hdiff_sub : U \ closure B ⊆ U \ B := by
    intro y hy
    exact ⟨hy.1, fun hyB => hy.2 (subset_closure hyB)⟩
  have hdiff : U \ closure B = ∅ :=
    no_open_meagre _ (hUopen.sdiff isClosed_closure)
      (@IsMeagre.mono ℝ usualTopology _ _ hdiff_sub hUB)
  have hUsub : U ⊆ B :=
    hBreg ▸ interior_maximal (sdiff_eq_empty.mp hdiff) hUopen
  obtain ⟨y, hyU, hyQ⟩ := rational_point_in_open hU hUne
  exact hBQ (hUsub hyU) hyQ
