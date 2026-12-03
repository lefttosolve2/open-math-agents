import OMAStatements.S_mo_306207
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_306207.main) := by
  intro h
  have hreg : (⊤ : SimpleGraph (Fin 2)).IsRegularOfDegree 1 := by
    simpa using (SimpleGraph.IsRegularOfDegree.top (V := Fin 2))
  have h1 := h 2 1 ⊤ hreg 4 (by norm_num)
  have hc : OMA.S_mo_306207.cycleCount (⊤ : SimpleGraph (Fin 2)) 4 = 0 := by
    unfold OMA.S_mo_306207.cycleCount
    apply Finset.sum_eq_zero
    intro v _
    have : {w : (⊤ : SimpleGraph (Fin 2)).Walk v v | w.IsCycle ∧ w.length = 4} = ∅ := by
      ext w
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hw, hl⟩
      have h2 := hw.support_nodup.length_le_card
      rw [List.length_tail, SimpleGraph.Walk.length_support, hl] at h2
      simp at h2
    rw [this, Set.ncard_empty]
  have ht : Matrix.trace ((⊤ : SimpleGraph (Fin 2)).adjMatrix ℤ ^ 4) = 2 := by decide
  rw [hc, ht] at h1
  norm_num at h1
