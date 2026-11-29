import OMAReductions.R_Erdos101_erdos_101_R3_H2_R8_H2_R2

-- Step Erdos101.erdos_101.R3.H2.R8.H2.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R8.H2.R2
-- Credit: @tarnhold

open EuclideanGeometry
open scoped Classical

private lemma card_filter_line_le_four {T : Finset ℝ²} (hnc : NonCollinearFor 5 (T : Set ℝ²))
    {a b : ℝ²} : (T.filter (fun x => x ∈ line[ℝ, a, b])).card ≤ 4 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (show 5 ≤ (T.filter (fun x => x ∈ line[ℝ, a, b])).card by omega)
  have hST : (S : Set ℝ²) ⊆ (T : Set ℝ²) := by
    intro x hx
    exact (Finset.mem_filter.mp (hSsub hx)).1
  have hScol' : Collinear ℝ (S : Set ℝ²) := by
    have hsub : (S : Set ℝ²) ⊆ (line[ℝ, a, b] : Set ℝ²) := fun x hx =>
      (Finset.mem_filter.mp (hSsub hx)).2
    have hline_col : Collinear ℝ (line[ℝ, a, b] : Set ℝ²) := by
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨a, b -ᵥ a, ?_⟩
      intro x hx
      obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
      exact ⟨r, by rw [← hr, AffineMap.lineMap_apply]⟩
    exact hline_col.subset hsub
  exact hnc (S : Set ℝ²) hST S.finite_toSet (by rw [Set.ncard_coe_finset, hScard]) hScol'

private lemma line_eq_of_two_mem {a b x y : ℝ²} (hx : x ∈ line[ℝ, a, b]) (hy : y ∈ line[ℝ, a, b])
    (hxy : x ≠ y) : line[ℝ, x, y] = line[ℝ, a, b] :=
  affineSpan_pair_eq_of_mem_of_mem_of_ne hx hy hxy

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R8_H2_R2.H1 := by
  classical
  intro T B L p w hnc hBT hL hBnotL hpinj hp hw hgen
  let K : Finset ℝ² :=
    (Finset.univ.image p) ∪ (Finset.univ.biUnion (fun i : Fin 4 => Finset.univ.image (w i)))
  let L0 : Fin 4 → AffineSubspace ℝ ℝ² := fun i => line[ℝ, w i 0, w i 1]
  let L1 : Fin 4 → AffineSubspace ℝ ℝ² := fun i => line[ℝ, w i 2, w i 3]
  let E0 : Fin 4 → Finset ℝ² := fun i => (T.filter (fun x => x ∈ L0 i)) \ {p i, w i 0, w i 1}
  let E1 : Fin 4 → Finset ℝ² := fun i => (T.filter (fun x => x ∈ L1 i)) \ {p i, w i 2, w i 3}
  let D : Finset ℝ² := (Finset.univ.biUnion E0) ∪ (Finset.univ.biUnion E1)
  have hKT : K ⊆ T := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx1
      exact (Finset.mem_sdiff.mp (hp i).1).1
    · obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx2
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxi
      exact hBT ((hw i).1 j)
  have hDT : D ⊆ T := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx1
      exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hxi).1).1
    · obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx2
      exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hxi).1).1
  have hKcard : K.card ≤ 20 := by
    have h1 : (Finset.univ.image p).card ≤ 4 := by
      exact Finset.card_image_le.trans (by simp)
    have h2 : (Finset.univ.biUnion (fun i : Fin 4 => Finset.univ.image (w i))).card ≤ 16 := by
      calc
        (Finset.univ.biUnion (fun i : Fin 4 => Finset.univ.image (w i))).card
            ≤ ∑ i : Fin 4, (Finset.univ.image (w i)).card := Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin 4, 4 := Finset.sum_le_sum fun i _ => Finset.card_image_le.trans (by simp)
        _ = 16 := by simp
    exact (Finset.card_union_le _ _).trans (by omega)
  have hp_ne_w : ∀ i k j, p i ≠ w k j := by
    intro i k j heq
    have hpnotB : p i ∉ B := (Finset.mem_sdiff.mp (hp i).1).2
    exact hpnotB (heq ▸ (hw k).1 j)
  have hE0card : ∀ i : Fin 4, (E0 i).card ≤ 1 := by
    intro i
    have hsub : ({p i, w i 0, w i 1} : Finset ℝ²) ⊆ T.filter (fun x => x ∈ L0 i) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hp i).1).1, (hw i).2.2.2.2.1⟩
      · exact Finset.mem_filter.mpr ⟨hBT ((hw i).1 0), left_mem_affineSpan_pair ℝ _ _⟩
      · exact Finset.mem_filter.mpr ⟨hBT ((hw i).1 1), right_mem_affineSpan_pair ℝ _ _⟩
    have h3 : ({p i, w i 0, w i 1} : Finset ℝ²).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair (hw i).2.1]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hp_ne_w i i 0, hp_ne_w i i 1⟩
    have h4 : (T.filter (fun x => x ∈ L0 i)).card ≤ 4 := card_filter_line_le_four hnc
    have hdiff := Finset.card_sdiff_add_card_eq_card hsub
    change (E0 i).card + ({p i, w i 0, w i 1} : Finset ℝ²).card =
      (T.filter (fun x => x ∈ L0 i)).card at hdiff
    omega
  have hE1card : ∀ i : Fin 4, (E1 i).card ≤ 1 := by
    intro i
    have hsub : ({p i, w i 2, w i 3} : Finset ℝ²) ⊆ T.filter (fun x => x ∈ L1 i) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hp i).1).1, (hw i).2.2.2.2.2⟩
      · exact Finset.mem_filter.mpr ⟨hBT ((hw i).1 2), left_mem_affineSpan_pair ℝ _ _⟩
      · exact Finset.mem_filter.mpr ⟨hBT ((hw i).1 3), right_mem_affineSpan_pair ℝ _ _⟩
    have h3 : ({p i, w i 2, w i 3} : Finset ℝ²).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair (hw i).2.2.1]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hp_ne_w i i 2, hp_ne_w i i 3⟩
    have h4 : (T.filter (fun x => x ∈ L1 i)).card ≤ 4 := card_filter_line_le_four hnc
    have hdiff := Finset.card_sdiff_add_card_eq_card hsub
    change (E1 i).card + ({p i, w i 2, w i 3} : Finset ℝ²).card =
      (T.filter (fun x => x ∈ L1 i)).card at hdiff
    omega
  have hDcard : D.card ≤ 8 := by
    have h1 : (Finset.univ.biUnion E0).card ≤ 4 := by
      calc
        (Finset.univ.biUnion E0).card ≤ ∑ i : Fin 4, (E0 i).card := Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin 4, 1 := Finset.sum_le_sum fun i _ => hE0card i
        _ = 4 := by simp
    have h2 : (Finset.univ.biUnion E1).card ≤ 4 := by
      calc
        (Finset.univ.biUnion E1).card ≤ ∑ i : Fin 4, (E1 i).card := Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin 4, 1 := Finset.sum_le_sum fun i _ => hE1card i
        _ = 4 := by simp
    exact (Finset.card_union_le _ _).trans (by omega)
  have hL_eq : ∀ {x y : ℝ²}, x ∈ L → y ∈ L → x ≠ y → line[ℝ, x, y] = L := by
    intro x y hx hy hxy
    obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
    exact line_eq_of_two_mem hx hy hxy
  have hdisj : Disjoint K D := by
    rw [Finset.disjoint_left]
    intro x hxK hxD
    rcases Finset.mem_union.mp hxD with hx0 | hx1
    · obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx0
      obtain ⟨hxL0, hxnot3⟩ := Finset.mem_sdiff.mp hxi
      have hx_on_L0 : x ∈ L0 i := (Finset.mem_filter.mp hxL0).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxnot3
      rcases Finset.mem_union.mp hxK with hxP | hxW
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hxP
        have hki : p k ≠ p i := hxnot3.1
        have h1 : line[ℝ, p k, p i] = L := hL_eq (hp k).2 (hp i).2 hki
        have h2 : line[ℝ, p k, p i] = L0 i := line_eq_of_two_mem hx_on_L0 (hw i).2.2.2.2.1 hki
        have hw0L : w i 0 ∈ L := by
          rw [← h1, h2]
          exact left_mem_affineSpan_pair ℝ _ _
        exact hBnotL (w i 0) ((hw i).1 0) hw0L
      · obtain ⟨k, _, hxk⟩ := Finset.mem_biUnion.mp hxW
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxk
        by_cases hki : k = i
        · subst hki
          have hj23 : j = 2 ∨ j = 3 := by
            fin_cases j
            · exact (hxnot3.2.1 rfl).elim
            · exact (hxnot3.2.2 rfl).elim
            · exact Or.inl rfl
            · exact Or.inr rfl
          have hmemL1 : w k j ∈ L1 k := by
            rcases hj23 with rfl | rfl
            · exact left_mem_affineSpan_pair ℝ _ _
            · exact right_mem_affineSpan_pair ℝ _ _
          have hne : p k ≠ w k j := hp_ne_w k k j
          have h1 : line[ℝ, p k, w k j] = L0 k := line_eq_of_two_mem (hw k).2.2.2.2.1 hx_on_L0 hne
          have h2 : line[ℝ, p k, w k j] = L1 k := line_eq_of_two_mem (hw k).2.2.2.2.2 hmemL1 hne
          exact (hw k).2.2.2.1 (h1.symm.trans h2)
        · exact hgen i k (Ne.symm hki) 0 1 j (hw i).2.1 hx_on_L0
    · obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx1
      obtain ⟨hxL1, hxnot3⟩ := Finset.mem_sdiff.mp hxi
      have hx_on_L1 : x ∈ L1 i := (Finset.mem_filter.mp hxL1).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxnot3
      rcases Finset.mem_union.mp hxK with hxP | hxW
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hxP
        have hki : p k ≠ p i := hxnot3.1
        have h1 : line[ℝ, p k, p i] = L := hL_eq (hp k).2 (hp i).2 hki
        have h2 : line[ℝ, p k, p i] = L1 i := line_eq_of_two_mem hx_on_L1 (hw i).2.2.2.2.2 hki
        have hw2L : w i 2 ∈ L := by
          rw [← h1, h2]
          exact left_mem_affineSpan_pair ℝ _ _
        exact hBnotL (w i 2) ((hw i).1 2) hw2L
      · obtain ⟨k, _, hxk⟩ := Finset.mem_biUnion.mp hxW
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxk
        by_cases hki : k = i
        · subst hki
          have hj01 : j = 0 ∨ j = 1 := by
            fin_cases j
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact (hxnot3.2.1 rfl).elim
            · exact (hxnot3.2.2 rfl).elim
          have hmemL0 : w k j ∈ L0 k := by
            rcases hj01 with rfl | rfl
            · exact left_mem_affineSpan_pair ℝ _ _
            · exact right_mem_affineSpan_pair ℝ _ _
          have hne : p k ≠ w k j := hp_ne_w k k j
          have h1 : line[ℝ, p k, w k j] = L0 k := line_eq_of_two_mem (hw k).2.2.2.2.1 hmemL0 hne
          have h2 : line[ℝ, p k, w k j] = L1 k := line_eq_of_two_mem (hw k).2.2.2.2.2 hx_on_L1 hne
          exact (hw k).2.2.2.1 (h1.symm.trans h2)
        · exact hgen i k (Ne.symm hki) 2 3 j (hw i).2.2.1 hx_on_L1
  refine ⟨K, hKT, D, hDT, hdisj, hKcard, hDcard, ?_⟩
  intro X hKX hXTD i
  have hpiX : p i ∈ X := hKX (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
  have hwijX : ∀ j, w i j ∈ X := fun j =>
    hKX (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩))
  refine ⟨hpiX, hwijX, ?_, ?_⟩
  · ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hxX, hxL0⟩
      obtain ⟨hxT, hxnotD⟩ := Finset.mem_sdiff.mp (hXTD hxX)
      by_contra hnot3
      have hxE0 : x ∈ E0 i := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hxT, hxL0⟩, by
        simp only [Finset.mem_insert, Finset.mem_singleton]; exact hnot3⟩
      exact hxnotD (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hxE0⟩))
    · rintro (rfl | rfl | rfl)
      · exact ⟨hpiX, (hw i).2.2.2.2.1⟩
      · exact ⟨hwijX 0, left_mem_affineSpan_pair ℝ _ _⟩
      · exact ⟨hwijX 1, right_mem_affineSpan_pair ℝ _ _⟩
  · ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hxX, hxL1⟩
      obtain ⟨hxT, hxnotD⟩ := Finset.mem_sdiff.mp (hXTD hxX)
      by_contra hnot3
      have hxE1 : x ∈ E1 i := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hxT, hxL1⟩, by
        simp only [Finset.mem_insert, Finset.mem_singleton]; exact hnot3⟩
      exact hxnotD (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hxE1⟩))
    · rintro (rfl | rfl | rfl)
      · exact ⟨hpiX, (hw i).2.2.2.2.2⟩
      · exact ⟨hwijX 2, left_mem_affineSpan_pair ℝ _ _⟩
      · exact ⟨hwijX 3, right_mem_affineSpan_pair ℝ _ _⟩
