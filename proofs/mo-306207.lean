import OMAStatements.S_mo_306207
import Mathlib

/-- On two vertices there is no cycle of length four. -/
lemma OMA.mo306207_cycleCount :
    OMA.S_mo_306207.cycleCount (⊤ : SimpleGraph (Fin 2)) 4 = 0 := by
  unfold OMA.S_mo_306207.cycleCount
  apply Finset.sum_eq_zero
  intro v _
  have hempty : {w : (⊤ : SimpleGraph (Fin 2)).Walk v v | w.IsCycle ∧ w.length = 4} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro w ⟨hc, hl⟩
    have h1 := hc.support_nodup.length_le_card
    have h2 := w.length_support
    rw [List.length_tail, Fintype.card_fin] at h1
    omega
  rw [hempty, Set.ncard_empty]

/-- The trace of the fourth power of the adjacency matrix of a single edge is two. -/
lemma OMA.mo306207_trace (inst : DecidableRel (⊤ : SimpleGraph (Fin 2)).Adj) :
    Matrix.trace ((⊤ : SimpleGraph (Fin 2)).adjMatrix ℤ ^ 4) = 2 := by
  have hA : (⊤ : SimpleGraph (Fin 2)).adjMatrix ℤ = !![0, 1; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [SimpleGraph.adjMatrix_apply]
  rw [hA]
  simp [pow_succ, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_306207.main) := by
  intro h
  have h4 := h 2 1 ⊤ (by intro v; fin_cases v <;> decide) 4 (by norm_num)
  rw [OMA.mo306207_cycleCount, OMA.mo306207_trace] at h4
  norm_num at h4
