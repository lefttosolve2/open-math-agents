import OMAStatements.S_mo_306207

set_option maxRecDepth 100000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_306207.main) := by
  intro h
  have hreg : (⊤ : SimpleGraph (Fin 3)).IsRegularOfDegree 2 := by
    simpa using (SimpleGraph.IsRegularOfDegree.top : (⊤ : SimpleGraph (Fin 3)).IsRegularOfDegree _)
  have h4 := h 3 2 (⊤ : SimpleGraph (Fin 3)) hreg 4 (by decide)
  have hzero : OMA.S_mo_306207.cycleCount (⊤ : SimpleGraph (Fin 3)) 4 = 0 := by
    unfold OMA.S_mo_306207.cycleCount
    apply Finset.sum_eq_zero
    intro v _
    have : {w : (⊤ : SimpleGraph (Fin 3)).Walk v v | w.IsCycle ∧ w.length = 4} = ∅ := by
      ext w
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hc hl
      have h1 := hc.support_nodup.length_le_card
      rw [List.length_tail, SimpleGraph.Walk.length_support, hl, Fintype.card_fin] at h1
      omega
    rw [this, Set.ncard_empty]
  rw [hzero] at h4
  revert h4
  decide
