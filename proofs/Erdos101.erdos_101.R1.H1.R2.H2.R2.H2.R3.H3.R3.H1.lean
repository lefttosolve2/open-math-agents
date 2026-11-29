import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R3_H3_R3

open scoped Classical

-- Step Erdos101.erdos_101.R1.H1.R2.H2.R2.H2.R3.H3.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R2.H2.R2.H2.R3.H3.R3
-- Credit: @SeeingBlue
-- H1 := ∀ S : Finset (EuclideanSpace ℝ (Fin 2)), NonCollinearFor 5 (S : Set (EuclideanSpace ℝ (Fin 2))) → ∀ A : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))), (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2)))) → ∀ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card + 1 ≤ S.card

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R3_H3_R3.H1 := by
  intro S _hNC A hA p hpS
  have hspan : ∀ L ∈ A, ∃ a b : (EuclideanSpace ℝ (Fin 2)), L = line[ℝ, a, b] := by
    intro L hL
    obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hA L hL
    exact ⟨a, b, rfl⟩
  have hcard4 : ∀ L ∈ A, (S.filter (fun q => q ∈ L)).card = 4 := by
    intro L hL
    obtain ⟨_, hcard⟩ := hA L hL
    have hset : ((S.filter (fun q => q ∈ L) : Finset _) : Set _) =
        (L : Set (EuclideanSpace ℝ (Fin 2))) ∩ (S : Set (EuclideanSpace ℝ (Fin 2))) := by
      ext q
      simp only [Finset.mem_coe, SetLike.mem_coe, Set.mem_inter_iff, Finset.mem_filter]
      exact and_comm
    have h1 : (S.filter (fun q => q ∈ L)).card = ((L : Set (EuclideanSpace ℝ (Fin 2))) ∩ (S : Set (EuclideanSpace ℝ (Fin 2)))).ncard := by
      rw [← hset, Set.ncard_coe_finset]
    rw [h1]
    exact hcard
  have line_eq : ∀ L ∈ A, p ∈ L → ∀ q ∈ L, q ≠ p → line[ℝ, p, q] = L := by
    intro L hL hpL q hqL hqp
    obtain ⟨a, b, rfl⟩ := hspan L hL
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne hpL hqL hqp.symm
  let pencil := A.filter (fun L => p ∈ L)
  let others := fun L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) => (S.filter (fun q => q ∈ L)).erase p
  have hdisj : (pencil : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))).PairwiseDisjoint others := by
    intro L hL M hM hne
    obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
    obtain ⟨hMA, hpM⟩ := Finset.mem_filter.mp hM
    apply Finset.disjoint_left.mpr
    intro q hqL hqM
    obtain ⟨hqp, hqL'⟩ := Finset.mem_erase.mp hqL
    have hqM' := (Finset.mem_erase.mp hqM).2
    exact hne ((line_eq L hLA hpL q (Finset.mem_filter.mp hqL').2 hqp).symm.trans
      (line_eq M hMA hpM q (Finset.mem_filter.mp hqM').2 hqp))
  have hcard : ∀ L ∈ pencil, 3 ≤ (others L).card := by
    intro L hL
    obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
    have h4 : (S.filter (fun q => q ∈ L)).card = 4 := hcard4 L hLA
    have hmem : p ∈ S.filter (fun q => q ∈ L) := Finset.mem_filter.mpr ⟨hpS, hpL⟩
    change 3 ≤ ((S.filter (fun q => q ∈ L)).erase p).card
    rw [Finset.card_erase_of_mem hmem, h4]
  have hsub : pencil.biUnion others ⊆ S.erase p := by
    intro q hq
    obtain ⟨L, _, hq⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hq
    exact Finset.mem_erase.mpr ⟨hne, (Finset.mem_filter.mp hmem).1⟩
  have hle : 3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1 := by
    calc
      3 * pencil.card = ∑ _L ∈ pencil, 3 := by simp [mul_comm]
      _ ≤ ∑ L ∈ pencil, (others L).card := Finset.sum_le_sum hcard
      _ = (pencil.biUnion others).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (S.erase p).card := Finset.card_le_card hsub
      _ = S.card - 1 := Finset.card_erase_of_mem hpS
  have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨p, hpS⟩
  omega
