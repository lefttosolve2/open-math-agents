import OMAStatements.S_mo_352931
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_352931.main := by
  intro V _ hV
  classical
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  refine ⟨SimpleGraph.connected_top, ?_⟩
  intro u v huv
  have hw : ∃ w : V, w ≠ u ∧ w ≠ v := by
    by_contra hcon
    push_neg at hcon
    have hsub : (Finset.univ : Finset V) ⊆ {u, v} := by
      intro w _
      by_cases hwu : w = u
      · simp [hwu]
      · simp [hcon w hwu]
    have h1 := Finset.card_le_card hsub
    have h2 : ({u, v} : Finset V).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_univ] at h1
    omega
  obtain ⟨w, hwu, hwv⟩ := hw
  exact ⟨w, (SimpleGraph.top_adj u w).mpr (Ne.symm hwu), (SimpleGraph.top_adj v w).mpr (Ne.symm hwv)⟩
