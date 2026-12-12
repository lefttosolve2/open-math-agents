import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H1_R1_H1_R1
open Finset
-- Credit: @Oceanswave

/-!
The four-point lines in the pencil `P` through `q` intersect only at `q`, so their triples
`f L = (S ∩ L) \ {q}` are pairwise disjoint of size `3` and their union is the disjoint union
`X ∪ W`, giving `|X| + |W| = 3 |P|`. Partitioning `W` across `P` gives `|W| = ∑ L ∈ P, |W ∩ L|`
with `|W ∩ L| ≤ 3`, so either every `|W ∩ L| ≤ 2` (yielding `|W| ≤ 2 |P|`) or some `|W ∩ L| = 3`.
-/

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H1_R1_H1_R1.H1 := by
  classical
  intro S W q hWS hqS hqW hW
  dsimp only
  let P := W.image (fun p => line[ℝ, q, p])
  let X := (S \ W).filter (fun s => s ≠ q ∧ line[ℝ, q, s] ∈ P)
  let f : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) → Finset (EuclideanSpace ℝ (Fin 2)) :=
    fun L => (S.filter (fun s => s ∈ L)).erase q
  have hP_four : ∀ L ∈ P, L ∈ EuclideanGeometry.linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro L hL
    obtain ⟨p, hpW, rfl⟩ := mem_image.mp hL
    exact hW p hpW
  have hfour : ∀ L ∈ P, (S.filter (fun s => s ∈ L)).card = 4 := by
    intro L hL
    have he : ((S.filter (fun s => s ∈ L) : Finset (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2))) =
        (L : Set (EuclideanSpace ℝ (Fin 2))) ∩ (S : Set (EuclideanSpace ℝ (Fin 2))) := by
      ext s
      simp only [mem_filter, Set.mem_inter_iff, SetLike.mem_coe, and_comm]
    rw [← Set.ncard_coe_finset, he]
    exact (hP_four L hL).2
  have hq_mem : ∀ L ∈ P, q ∈ L := by
    intro L hL
    obtain ⟨p, _, rfl⟩ := mem_image.mp hL
    exact left_mem_affineSpan_pair ℝ q p
  have hline : ∀ L ∈ P, ∀ {s : EuclideanSpace ℝ (Fin 2)}, s ∈ L → s ≠ q → line[ℝ, q, s] = L := by
    intro L hL s hs hsq
    obtain ⟨p, _, rfl⟩ := mem_image.mp hL
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ q p) hs hsq.symm
  have hf_card : ∀ L ∈ P, (f L).card = 3 := by
    intro L hL
    dsimp only [f]
    rw [card_erase_of_mem (mem_filter.mpr ⟨hqS, hq_mem L hL⟩), hfour L hL]
  have hdisj : (P : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))).PairwiseDisjoint f := by
    intro L hL M hM hne
    refine disjoint_left.mpr fun s hsL hsM => hne ?_
    obtain ⟨hsq, hsL'⟩ := mem_erase.mp hsL
    have hsM' := (mem_erase.mp hsM).2
    exact (hline L (mem_coe.mp hL) (mem_filter.mp hsL').2 hsq).symm.trans
      (hline M (mem_coe.mp hM) (mem_filter.mp hsM').2 hsq)
  have hXW_eq : X ∪ W = P.biUnion f := by
    ext s
    constructor
    · intro hs
      rcases mem_union.mp hs with hsX | hsW
      · obtain ⟨hsSW, hsq, hsP⟩ := mem_filter.mp hsX
        exact mem_biUnion.mpr ⟨line[ℝ, q, s], hsP,
          mem_erase.mpr ⟨hsq, mem_filter.mpr
            ⟨(mem_sdiff.mp hsSW).1, right_mem_affineSpan_pair ℝ q s⟩⟩⟩
      · have hsq : s ≠ q := by intro h; rw [h] at hsW; exact hqW hsW
        exact mem_biUnion.mpr ⟨line[ℝ, q, s], mem_image_of_mem _ hsW,
          mem_erase.mpr ⟨hsq, mem_filter.mpr
            ⟨hWS hsW, right_mem_affineSpan_pair ℝ q s⟩⟩⟩
    · intro hs
      obtain ⟨L, hLP, hsL⟩ := mem_biUnion.mp hs
      obtain ⟨hsq, hsSL⟩ := mem_erase.mp hsL
      obtain ⟨hsS, hsL'⟩ := mem_filter.mp hsSL
      by_cases hsW : s ∈ W
      · exact mem_union_right X hsW
      · refine mem_union_left W (mem_filter.mpr
          ⟨mem_sdiff.mpr ⟨hsS, hsW⟩, hsq, ?_⟩)
        rw [hline L hLP hsL' hsq]
        exact hLP
  have hXW_disj : Disjoint X W :=
    disjoint_left.mpr fun s hsX hsW =>
      (mem_sdiff.mp (mem_filter.mp hsX).1).2 hsW
  have hid : X.card + W.card = 3 * P.card := by
    calc X.card + W.card
        = (X ∪ W).card := (card_union_of_disjoint hXW_disj).symm
      _ = (P.biUnion f).card := congrArg card hXW_eq
      _ = ∑ L ∈ P, (f L).card := card_biUnion hdisj
      _ = ∑ _L ∈ P, 3 := sum_congr rfl fun L hL => hf_card L hL
      _ = 3 * P.card := by rw [sum_const, smul_eq_mul, mul_comm]
  refine ⟨hid, ?_⟩
  let g : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) → Finset (EuclideanSpace ℝ (Fin 2)) :=
    fun L => W.filter (fun p => p ∈ L)
  have hg_sub : ∀ L ∈ P, g L ⊆ f L := by
    intro L _ p hp
    obtain ⟨hpW, hpL⟩ := mem_filter.mp hp
    have hpq : p ≠ q := by intro h; rw [h] at hpW; exact hqW hpW
    exact mem_erase.mpr ⟨hpq, mem_filter.mpr ⟨hWS hpW, hpL⟩⟩
  have hg_disj : (P : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))).PairwiseDisjoint g := by
    intro L hL M hM hne
    refine disjoint_left.mpr fun p hpL hpM =>
      disjoint_left.mp (hdisj hL hM hne)
        (hg_sub L (mem_coe.mp hL) hpL) (hg_sub M (mem_coe.mp hM) hpM)
  have hW_eq : W = P.biUnion g := by
    ext p
    constructor
    · intro hpW
      exact mem_biUnion.mpr ⟨line[ℝ, q, p], mem_image_of_mem _ hpW,
        mem_filter.mpr ⟨hpW, right_mem_affineSpan_pair ℝ q p⟩⟩
    · intro hp
      obtain ⟨_, _, hpL⟩ := mem_biUnion.mp hp
      exact (mem_filter.mp hpL).1
  have hW_sum : W.card = ∑ L ∈ P, (g L).card := by
    calc W.card
        = (P.biUnion g).card := congrArg card hW_eq
      _ = ∑ L ∈ P, (g L).card := card_biUnion hg_disj
  by_cases hle2 : ∀ L ∈ P, (g L).card ≤ 2
  · left
    calc W.card
        = ∑ L ∈ P, (g L).card := hW_sum
      _ ≤ ∑ _L ∈ P, 2 := sum_le_sum hle2
      _ = 2 * P.card := by rw [sum_const, smul_eq_mul, mul_comm]
  · have hex : ∃ L ∈ P, 3 ≤ (g L).card := by
      by_contra hnone
      apply hle2
      intro L hL
      have h3 : ¬ 3 ≤ (g L).card := fun h => hnone ⟨L, hL, h⟩
      omega
    obtain ⟨L, hLP, h3⟩ := hex
    have hle3 : (g L).card ≤ 3 := by
      rw [← hf_card L hLP]
      exact card_le_card (hg_sub L hLP)
    have hg3 : (g L).card = 3 := by omega
    exact Or.inr ⟨L, hLP, hg3⟩
