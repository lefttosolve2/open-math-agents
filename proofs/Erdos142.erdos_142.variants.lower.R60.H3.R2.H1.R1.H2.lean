import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H3_R2_H1_R1
/- References:
None beyond Mathlib.
-/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R2_H1_R1.H2 := by
  classical
  intro s q U hs hcover
  let piece (i : Fin q) := s.filter (fun x => x ∈ U i)
  obtain ⟨x, hx⟩ := hs
  obtain ⟨i, _⟩ := hcover x hx
  obtain ⟨j, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun k => (piece k).card)
    ⟨i, Finset.mem_univ i⟩
  refine ⟨j, piece j, Finset.filter_subset _ _, fun y hy => (Finset.mem_filter.mp hy).2, ?_⟩
  have hsub : s ⊆ Finset.univ.biUnion piece := by
    intro y hy
    obtain ⟨k, hk⟩ := hcover y hy
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_filter.mpr ⟨hy, hk⟩⟩
  calc
    s.card ≤ (Finset.univ.biUnion piece).card := Finset.card_le_card hsub
    _ ≤ ∑ k, (piece k).card := Finset.card_biUnion_le
    _ ≤ ∑ _k : Fin q, (piece j).card := Finset.sum_le_sum hmax
    _ = q * (piece j).card := by simp
