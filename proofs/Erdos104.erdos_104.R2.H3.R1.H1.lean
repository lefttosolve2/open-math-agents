import OMAReductions.R_Erdos104_erdos_104_R2_H3_R1
-- Step Erdos104.erdos_104.R2.H3.R1.H1: hypothesis H1 of reduction Erdos104.erdos_104.R2.H3.R1
-- Credit: @ehsanmok

open Finset in
theorem OMA.solution : OMA.R_Erdos104_erdos_104_R2_H3_R1.H1 := by
  classical
  intro P D K hpair hrich p hp
  have key := Finset.card_mul_le_card_mul (fun c q => dist q c = 1)
    (s := D.filter (fun c => dist p c = 1)) (t := P.erase p) (m := K) (n := 2)
    (by
      intro c hc
      rw [Finset.mem_filter] at hc
      rw [Finset.bipartiteAbove, Finset.filter_erase,
        Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, hc.2⟩)]
      have := hrich c hc.1
      omega)
    (by
      intro q hq
      rw [Finset.bipartiteBelow, Finset.filter_filter]
      have hqp := Finset.ne_of_mem_erase hq
      exact hpair p hp q (Finset.mem_of_mem_erase hq) (Ne.symm hqp))
  calc (D.filter (fun c => dist p c = 1)).card * K ≤ (P.erase p).card * 2 := key
    _ ≤ P.card * 2 := Nat.mul_le_mul_right _ (Finset.card_erase_le)
