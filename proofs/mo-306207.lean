import OMAStatements.S_mo_306207
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_306207.main) := by
  intro h
  have key := h 2 (Fintype.card (Fin 2) - 1) ⊤ SimpleGraph.IsRegularOfDegree.top 4 (by norm_num)
  have h0 : OMA.S_mo_306207.cycleCount (⊤ : SimpleGraph (Fin 2)) 4 = 0 := by
    unfold OMA.S_mo_306207.cycleCount
    apply Finset.sum_eq_zero
    intro v _
    have : {w : (⊤ : SimpleGraph (Fin 2)).Walk v v | w.IsCycle ∧ w.length = 4} = ∅ := by
      ext w
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hc hl
      have hlen := hc.support_nodup.length_le_card
      rw [List.length_tail, SimpleGraph.Walk.length_support, hl] at hlen
      simp at hlen
    rw [this, Set.ncard_empty]
  rw [h0] at key
  have hA : (SimpleGraph.adjMatrix ℤ (⊤ : SimpleGraph (Fin 2))) = !![0, 1; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [SimpleGraph.adjMatrix_apply]
  rw [hA] at key
  norm_num [pow_succ, Matrix.mul_fin_two, Matrix.trace_fin_two] at key
