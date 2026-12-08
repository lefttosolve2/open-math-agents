import OMAStatements.S_mo_107341

open OMA.S_mo_107341

namespace OMA.P_mo_107341

theorem mem_map_sublists {α : Type*} [DecidableEq α] (l : List α) (S : Finset α)
    (h : ∀ x ∈ S, x ∈ l) : S ∈ l.sublists.map List.toFinset := by
  refine List.mem_map.2 ⟨l.filter (fun x => decide (x ∈ S)),
    List.mem_sublists.2 List.filter_sublist, ?_⟩
  ext x
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h1 => h1.2, fun h1 => ⟨h x h1, h1⟩⟩

end OMA.P_mo_107341

theorem OMA.solution : type_of% @OMA.S_mo_107341.main := by
  intro L R A _ _ _ _ _ _ adj _ cL cR
  have key : ∀ F : Finset (Biclique L R), F ∈
      (((((Finset.univ : Finset L).sort (· ≤ ·)).sublists.map List.toFinset).flatMap
        fun l => (((Finset.univ : Finset R).sort (· ≤ ·)).sublists.map List.toFinset).map
          fun r => ((l, r) : Biclique L R)).sublists.map List.toFinset) := by
    intro F
    apply OMA.P_mo_107341.mem_map_sublists
    rintro ⟨l, r⟩ _
    refine List.mem_flatMap.2 ⟨l, ?_, List.mem_map.2 ⟨r, ?_, rfl⟩⟩
    · exact OMA.P_mo_107341.mem_map_sublists _ _ (fun x _ => by simp)
    · exact OMA.P_mo_107341.mem_map_sublists _ _ (fun x _ => by simp)
  have hmem : ∀ G, Covers adj G → G ∈ (((((Finset.univ : Finset L).sort (· ≤ ·)).sublists.map
      List.toFinset).flatMap
        fun l => (((Finset.univ : Finset R).sort (· ≤ ·)).sublists.map List.toFinset).map
          fun r => ((l, r) : Biclique L R)).sublists.map List.toFinset).filter
        (fun F => decide (Covers adj F)) := by
    intro G hG
    exact List.mem_filter.2 ⟨key G, decide_eq_true hG⟩
  refine ⟨?_, ?_⟩
  · unfold Solve
    simp only []
    rw [List.argmin_eq_none]
    constructor
    · rintro h ⟨G, hG⟩
      have := hmem G hG
      rw [h] at this
      simp at this
    · intro h
      rw [List.eq_nil_iff_forall_not_mem]
      intro G hG
      exact h ⟨G, by simpa using (List.mem_filter.1 hG).2⟩
  · intro F hF
    unfold Solve at hF
    simp only [] at hF
    have hm := List.argmin_mem hF
    refine ⟨by simpa using (List.mem_filter.1 hm).2, fun G hG => ?_⟩
    exact List.le_of_mem_argmin (hmem G hG) hF
