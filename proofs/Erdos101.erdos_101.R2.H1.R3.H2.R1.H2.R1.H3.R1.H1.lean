import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R1_H3_R1

-- Step Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R1.H3.R1.H1
-- Credit: @dogaozden
-- Take a maximum matching M of bad sets inside U; its union W has at most 3|M| <= |U|/2 points,
-- and U \ W contains no bad set (it would extend M).

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R1_H3_R1.H1 := by
  classical
  intro V U bad hbad hM
  let good : Finset (Finset (Finset V)) := U.powerset.powerset.filter
    (fun M => (M : Set (Finset V)).Pairwise Disjoint ∧ ∀ E ∈ M, E ⊆ U ∧ bad E)
  have hne : good.Nonempty := ⟨∅, by simp [good]⟩
  obtain ⟨M, hMg, hmax⟩ := Finset.exists_max_image good Finset.card hne
  have hMg' := (Finset.mem_filter.mp hMg).2
  have hWU : M.biUnion id ⊆ U := Finset.biUnion_subset.mpr (fun E hE => (hMg'.2 E hE).1)
  refine ⟨U \ M.biUnion id, Finset.sdiff_subset, ?_, ?_⟩
  · have h1 : (M.biUnion id).card ≤ 3 * M.card := by
      calc (M.biUnion id).card ≤ ∑ E ∈ M, (id E).card := Finset.card_biUnion_le
        _ ≤ ∑ E ∈ M, 3 := Finset.sum_le_sum (fun E hE => (hbad E (hMg'.2 E hE).2).2)
        _ = 3 * M.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have h2 := hM M hMg'.1 hMg'.2
    have h3 := Finset.card_sdiff_add_card_eq_card hWU
    omega
  · intro E hE hb
    obtain ⟨hEne, _⟩ := hbad E hb
    have hEU : E ⊆ U := hE.trans Finset.sdiff_subset
    have hdisjW : ∀ F ∈ M, Disjoint E F := by
      intro F hF
      rw [Finset.disjoint_left]
      intro x hxE hxF
      have hx := hE hxE
      rw [Finset.mem_sdiff] at hx
      exact hx.2 (Finset.mem_biUnion.mpr ⟨F, hF, hxF⟩)
    have hEM : E ∉ M := by
      intro hEM'
      obtain ⟨x, hx⟩ := hEne
      exact Finset.disjoint_left.mp (hdisjW E hEM') hx hx
    have hgood : insert E M ∈ good := by
      refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
      · rw [Finset.mem_powerset]
        intro F hF
        rw [Finset.mem_powerset]
        rcases Finset.mem_insert.mp hF with rfl | hF
        · exact hEU
        · exact (hMg'.2 F hF).1
      · rw [Finset.coe_insert]
        exact hMg'.1.insert (fun F hF _ => ⟨hdisjW F hF, (hdisjW F hF).symm⟩)
      · intro F hF
        rcases Finset.mem_insert.mp hF with rfl | hF
        · exact ⟨hEU, hb⟩
        · exact hMg'.2 F hF
    have hc := hmax _ hgood
    rw [Finset.card_insert_of_notMem hEM] at hc
    omega
