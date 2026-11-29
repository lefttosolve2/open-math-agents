import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R2
import Mathlib

/-!
# Three-point lines through a triple of subsets

Every line in `B` contains three distinct points of `S`, so it contributes at least six ordered
pairs, and distinct lines share none of those pairs. A point of `S` likewise meets each incident
line in at least two further points of `S`, and those points are private to the line.
-/

open EuclideanGeometry Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R2.H1 := by
  intro S X Y Z hX hY hZ B hB
  have htriple : ∀ L ∈ B, ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S,
      x ≠ y ∧ z ≠ x ∧ z ≠ y ∧ line[ℝ, x, y] = L ∧ z ∈ L := by
    intro L hL
    obtain ⟨x, hx, y, hy, z, hz, hxy, hzx, hzy, hline, hzL⟩ := hB L hL
    exact ⟨x, hX hx, y, hY hy, z, hZ hz, hxy, hzx, hzy, hline, hzL⟩
  have hxmem : ∀ {x y : ℝ²}, x ∈ line[ℝ, x, y] := fun {x y} =>
    (subset_affineSpan ℝ ({x, y} : Set ℝ²)) (Set.mem_insert x _)
  have hymem : ∀ {x y : ℝ²}, y ∈ line[ℝ, x, y] := fun {x y} =>
    (subset_affineSpan ℝ ({x, y} : Set ℝ²)) (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hthree : ∀ L ∈ B, 3 ≤ (S.filter (fun p => p ∈ L)).card := by
    intro L hL
    obtain ⟨x, hx, y, hy, z, hz, hxy, hzx, hzy, hline, hzL⟩ := htriple L hL
    let T3 : Finset ℝ² := insert x (insert y {z})
    have hsub : T3 ⊆ S.filter (fun p => p ∈ L) := by
      intro p hp
      simp only [T3, mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact mem_filter.mpr ⟨hx, hline ▸ hxmem⟩
      · exact mem_filter.mpr ⟨hy, hline ▸ hymem⟩
      · exact mem_filter.mpr ⟨hz, hzL⟩
    have hcard : T3.card = 3 := by
      have hyz : y ∉ ({z} : Finset ℝ²) := by simpa using hzy.symm
      have hxz : x ∉ insert y ({z} : Finset ℝ²) := by
        intro hxmem'
        simp only [mem_insert, mem_singleton] at hxmem'
        rcases hxmem' with rfl | rfl
        · exact hxy rfl
        · exact hzx rfl
      rw [card_insert_of_notMem hxz, card_insert_of_notMem hyz, card_singleton]
    have := card_le_card hsub
    omega
  refine ⟨?_, ?_⟩
  · intro p hp
    let Bp := B.filter (fun L => p ∈ L)
    let E : AffineSubspace ℝ ℝ² → Finset ℝ² :=
      fun L => (S.filter (fun q => q ∈ L)).erase p
    have hE : ∀ L ∈ Bp, 2 ≤ (E L).card := by
      intro L hL
      have hLmem := (mem_filter.mp hL).1
      have hpL : p ∈ L := (mem_filter.mp hL).2
      have hpF : p ∈ S.filter (fun q => q ∈ L) := mem_filter.mpr ⟨hp, hpL⟩
      have hcard : (E L).card = (S.filter (fun q => q ∈ L)).card - 1 :=
        card_erase_of_mem hpF
      have h3 := hthree L hLmem
      omega
    have hdisj : (Bp : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint E := by
      intro L1 hL1 L2 hL2 hne
      dsimp only [Function.onFun]
      rw [disjoint_left]
      intro q hq1 hq2
      have hq1e := mem_erase.mp hq1
      have hq2e := mem_erase.mp hq2
      have hL1f := mem_filter.mp (mem_coe.mp hL1)
      have hL2f := mem_filter.mp (mem_coe.mp hL2)
      obtain ⟨x1, -, y1, -, -, -, hxy1, -, -, hline1, -⟩ := htriple L1 hL1f.1
      obtain ⟨x2, -, y2, -, -, -, hxy2, -, -, hline2, -⟩ := htriple L2 hL2f.1
      have hq1L : q ∈ L1 := (mem_filter.mp hq1e.2).2
      have hq2L : q ∈ L2 := (mem_filter.mp hq2e.2).2
      have e1 : line[ℝ, p, q] = L1 := by
        have hpL : p ∈ line[ℝ, x1, y1] := hline1 ▸ hL1f.2
        have hqL : q ∈ line[ℝ, x1, y1] := hline1 ▸ hq1L
        rw [← hline1]
        exact affineSpan_pair_eq_of_mem_of_mem_of_ne hpL hqL hq1e.1.symm
      have e2 : line[ℝ, p, q] = L2 := by
        have hpL : p ∈ line[ℝ, x2, y2] := hline2 ▸ hL2f.2
        have hqL : q ∈ line[ℝ, x2, y2] := hline2 ▸ hq2L
        rw [← hline2]
        exact affineSpan_pair_eq_of_mem_of_mem_of_ne hpL hqL hq2e.1.symm
      exact hne (e1.symm.trans e2)
    have hsubE : Bp.biUnion E ⊆ S.erase p := by
      intro q hq
      obtain ⟨_, _, hqE⟩ := mem_biUnion.mp hq
      exact mem_erase.mpr ⟨(mem_erase.mp hqE).1, (mem_filter.mp (mem_erase.mp hqE).2).1⟩
    have hsum : ∑ L ∈ Bp, (E L).card = (Bp.biUnion E).card := (card_biUnion hdisj).symm
    have hge : Bp.card * 2 ≤ ∑ L ∈ Bp, (E L).card := by
      have : ∑ L ∈ Bp, (2 : ℕ) ≤ ∑ L ∈ Bp, (E L).card :=
        sum_le_sum fun L hL => hE L hL
      simpa [sum_const, smul_eq_mul, mul_comm] using this
    have hcard : (S.erase p).card = S.card - 1 := card_erase_of_mem hp
    calc
      2 * Bp.card = Bp.card * 2 := mul_comm _ _
      _ ≤ ∑ L ∈ Bp, (E L).card := hge
      _ = (Bp.biUnion E).card := hsum
      _ ≤ (S.erase p).card := card_le_card hsubE
      _ = S.card - 1 := hcard
  · let F : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) :=
      fun L => (S.filter (fun p => p ∈ L)).offDiag
    have hF : ∀ L ∈ B, 6 ≤ (F L).card := by
      intro L hL
      set c := (S.filter (fun p => p ∈ L)).card
      have hc : 3 ≤ c := hthree L hL
      have hcard : (F L).card = c * c - c := offDiag_card _
      have hmul : c * c - c = c * (c - 1) := by
        simpa [Nat.mul_one] using (Nat.mul_sub_left_distrib c c 1).symm
      have h6 : 6 ≤ c * (c - 1) := by
        have h2 : 2 ≤ c - 1 := by omega
        have h3 : 3 ≤ c := hc
        calc
          6 = 3 * 2 := by norm_num
          _ ≤ c * (c - 1) := Nat.mul_le_mul h3 h2
      omega
    have hdisj : (B : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint F := by
      intro L1 hL1 L2 hL2 hne
      dsimp only [Function.onFun]
      rw [disjoint_left]
      intro pq hpq1 hpq2
      obtain ⟨hp1, hq1, hpq⟩ := mem_offDiag.mp hpq1
      obtain ⟨hp2, hq2, _⟩ := mem_offDiag.mp hpq2
      obtain ⟨x1, -, y1, -, -, -, hxy1, -, -, hline1, -⟩ := htriple L1 (mem_coe.mp hL1)
      obtain ⟨x2, -, y2, -, -, -, hxy2, -, -, hline2, -⟩ := htriple L2 (mem_coe.mp hL2)
      have e1 : line[ℝ, pq.1, pq.2] = L1 := by
        have hpL : pq.1 ∈ line[ℝ, x1, y1] := hline1 ▸ (mem_filter.mp hp1).2
        have hqL : pq.2 ∈ line[ℝ, x1, y1] := hline1 ▸ (mem_filter.mp hq1).2
        rw [← hline1]
        exact affineSpan_pair_eq_of_mem_of_mem_of_ne hpL hqL hpq
      have e2 : line[ℝ, pq.1, pq.2] = L2 := by
        have hpL : pq.1 ∈ line[ℝ, x2, y2] := hline2 ▸ (mem_filter.mp hp2).2
        have hqL : pq.2 ∈ line[ℝ, x2, y2] := hline2 ▸ (mem_filter.mp hq2).2
        rw [← hline2]
        exact affineSpan_pair_eq_of_mem_of_mem_of_ne hpL hqL hpq
      exact hne (e1.symm.trans e2)
    have hsub : B.biUnion F ⊆ S.offDiag := by
      intro pq hpq
      obtain ⟨_, _, hm⟩ := mem_biUnion.mp hpq
      obtain ⟨hp, hq, hne⟩ := mem_offDiag.mp hm
      exact mem_offDiag.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hq).1, hne⟩
    have hbi : (B.biUnion F).card = ∑ L ∈ B, (F L).card := card_biUnion hdisj
    have hge : 6 * B.card ≤ ∑ L ∈ B, (F L).card := by
      have : ∑ L ∈ B, (6 : ℕ) ≤ ∑ L ∈ B, (F L).card :=
        sum_le_sum fun L hL => hF L hL
      simpa [sum_const, smul_eq_mul, mul_comm] using this
    calc
      6 * B.card ≤ ∑ L ∈ B, (F L).card := hge
      _ = (B.biUnion F).card := hbi.symm
      _ ≤ S.offDiag.card := card_le_card hsub
      _ = S.card * S.card - S.card := offDiag_card S
      _ = S.card * (S.card - 1) := by
        simpa [Nat.mul_one] using (Nat.mul_sub_left_distrib S.card S.card 1).symm
