import OMAStatements.S_mo_352521
import Mathlib

/-! A walk from the isolated vertex v to another vertex w starts with an edge at v, so v has a neighbour. -/

theorem OMA.solution : type_of% @OMA.S_mo_352521.main := by
  intro V _ _ G _ hV hex hconn
  obtain ⟨v, hv⟩ := hex
  obtain ⟨w, hw⟩ : ∃ w, w ≠ v := by
    by_contra h
    push_neg at h
    have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr (fun a b => (h a).trans (h b).symm)
    omega
  obtain ⟨p⟩ := hconn.preconnected v w
  have hnil : ¬ p.Nil := fun h => hw h.eq.symm
  have hadj := p.adj_snd hnil
  have hmem : p.snd ∈ G.neighborFinset v := (G.mem_neighborFinset v _).mpr hadj
  rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_zero] at hv
  rw [hv] at hmem
  exact Finset.notMem_empty _ hmem
