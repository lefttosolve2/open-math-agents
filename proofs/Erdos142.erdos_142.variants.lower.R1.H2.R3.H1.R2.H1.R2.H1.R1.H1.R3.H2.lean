import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R1_H1_R3

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R1_H1_R3.H2 := by
  intro p _q _ g hfree s
  let E := Finset.univ.filter (fun x : ZMod p => g x = s)
  change E.card < p
  have hle : E.card ≤ p := by simpa [ZMod.card] using Finset.card_le_univ E
  by_contra hge
  have heq : E = Finset.univ := Finset.eq_univ_of_card E (by rw [ZMod.card]; omega)
  apply hfree
  refine ⟨0, 1, one_ne_zero, ?_⟩
  intro i _
  have hmem : ∀ x : ZMod p, g x = s := by
    intro x
    have hx : x ∈ E := by rw [heq]; exact Finset.mem_univ x
    exact (Finset.mem_filter.mp hx).2
  rw [hmem, hmem]
