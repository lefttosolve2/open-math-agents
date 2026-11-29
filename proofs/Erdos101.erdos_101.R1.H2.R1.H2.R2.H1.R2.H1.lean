import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H1_R2

-- Step Erdos101.erdos_101.R1.H2.R1.H2.R2.H1.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H2.R1.H2.R2.H1.R2
-- Credit: @dogaozden

namespace ODStep_Erdos101_erdos_101_R1_H2_R1_H2_R2_H1_R2_H1

open EuclideanGeometry
open scoped BigOperators Classical

private lemma od_span_eq {L1 L2 : AffineSubspace ℝ ℝ²} {x1 y1 x2 y2 p q : ℝ²}
    (h1 : line[ℝ, x1, y1] = L1) (h2 : line[ℝ, x2, y2] = L2) (hpq : p ≠ q)
    (hp1 : p ∈ L1) (hq1 : q ∈ L1) (hp2 : p ∈ L2) (hq2 : q ∈ L2) : L1 = L2 := by
  subst h1
  subst h2
  exact (affineSpan_pair_eq_of_mem_of_mem_of_ne hp1 hq1 hpq).symm.trans
    (affineSpan_pair_eq_of_mem_of_mem_of_ne hp2 hq2 hpq)

theorem leaf : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H1_R2.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H1_R2.H1
  intro S X Y Z hX hY hZ B hB
  have h3 : ∀ L ∈ B, 3 ≤ (S.filter (fun q => q ∈ L)).card := by
    intro L hL
    obtain ⟨x, hx, y, hy, z, hz, hxy, hzx, hzy, hLxy, hzL⟩ := hB L hL
    have hxL : x ∈ L := hLxy ▸ left_mem_affineSpan_pair ℝ x y
    have hyL : y ∈ L := hLxy ▸ right_mem_affineSpan_pair ℝ x y
    have hsub : ({x, y, z} : Finset ℝ²) ⊆ S.filter (fun q => q ∈ L) := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with h | h | h
      · rw [h]; exact Finset.mem_filter.mpr ⟨hX hx, hxL⟩
      · rw [h]; exact Finset.mem_filter.mpr ⟨hY hy, hyL⟩
      · rw [h]; exact Finset.mem_filter.mpr ⟨hZ hz, hzL⟩
    have hxn : x ∉ ({y, z} : Finset ℝ²) := by simp [hxy, Ne.symm hzx]
    have hc : ({x, y, z} : Finset ℝ²).card = 3 := by
      rw [Finset.card_insert_of_notMem hxn, Finset.card_pair_eq_two_iff.mpr (Ne.symm hzy)]
    calc 3 = ({x, y, z} : Finset ℝ²).card := hc.symm
      _ ≤ _ := Finset.card_le_card hsub
  have hsh : ∀ L1 ∈ B, ∀ L2 ∈ B, ∀ p q : ℝ², p ≠ q → p ∈ L1 → q ∈ L1 → p ∈ L2 → q ∈ L2 →
      L1 = L2 := by
    intro L1 h1 L2 h2 p q hpq hp1 hq1 hp2 hq2
    obtain ⟨x1, -, y1, -, -, -, -, -, -, e1, -⟩ := hB L1 h1
    obtain ⟨x2, -, y2, -, -, -, -, -, -, e2, -⟩ := hB L2 h2
    exact od_span_eq e1 e2 hpq hp1 hq1 hp2 hq2
  constructor
  · intro p hp
    have hdisj : ((B.filter (fun L => p ∈ L) : Finset (AffineSubspace ℝ ℝ²)) :
        Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint
        (fun L => (S.filter (fun q => q ∈ L)).erase p) := by
      intro L1 h1 L2 h2 hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      obtain ⟨hqp, hq1'⟩ := Finset.mem_erase.mp hq1
      obtain ⟨_, hq2'⟩ := Finset.mem_erase.mp hq2
      have m1 := Finset.mem_filter.mp (Finset.mem_coe.mp h1)
      have m2 := Finset.mem_filter.mp (Finset.mem_coe.mp h2)
      exact hne (hsh L1 m1.1 L2 m2.1 p q (Ne.symm hqp) m1.2 (Finset.mem_filter.mp hq1').2
        m2.2 (Finset.mem_filter.mp hq2').2)
    have hsub : (B.filter (fun L => p ∈ L)).biUnion
        (fun L => (S.filter (fun q => q ∈ L)).erase p) ⊆ S.erase p := by
      intro q hq
      obtain ⟨L, _, hm⟩ := Finset.mem_biUnion.mp hq
      obtain ⟨hqp, hq'⟩ := Finset.mem_erase.mp hm
      exact Finset.mem_erase.mpr ⟨hqp, (Finset.mem_filter.mp hq').1⟩
    have hcard := Finset.card_biUnion hdisj
    have hge : ∑ _L ∈ B.filter (fun L => p ∈ L), 2 ≤
        ∑ L ∈ B.filter (fun L => p ∈ L), ((S.filter (fun q => q ∈ L)).erase p).card := by
      apply Finset.sum_le_sum
      intro L hL
      obtain ⟨hLB, hpL⟩ := Finset.mem_filter.mp hL
      have h := h3 L hLB
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, hpL⟩)]
      show 2 ≤ (S.filter (fun q => q ∈ L)).card - 1
      omega
    rw [Finset.sum_const, smul_eq_mul] at hge
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hp] at h1
    omega
  · have hdisj : (B : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint
        (fun L => (S.filter (fun q => q ∈ L)).offDiag) := by
      intro L1 h1 L2 h2 hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro pq hpq1 hpq2
      obtain ⟨hp1, hq1, hne'⟩ := Finset.mem_offDiag.mp hpq1
      obtain ⟨hp2, hq2, _⟩ := Finset.mem_offDiag.mp hpq2
      exact hne (hsh L1 h1 L2 h2 pq.1 pq.2 hne' (Finset.mem_filter.mp hp1).2
        (Finset.mem_filter.mp hq1).2 (Finset.mem_filter.mp hp2).2 (Finset.mem_filter.mp hq2).2)
    have hsub : B.biUnion (fun L => (S.filter (fun q => q ∈ L)).offDiag) ⊆ S.offDiag := by
      intro pq hpq
      obtain ⟨L, _, hm⟩ := Finset.mem_biUnion.mp hpq
      obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hm
      exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hq).1, hne⟩
    have hcard := Finset.card_biUnion hdisj
    have hge : ∑ _L ∈ B, 6 ≤ ∑ L ∈ B, ((S.filter (fun q => q ∈ L)).offDiag).card := by
      apply Finset.sum_le_sum
      intro L hL
      rw [Finset.offDiag_card]
      have h := h3 L hL
      have h' : 3 * (S.filter (fun q => q ∈ L)).card ≤
          (S.filter (fun q => q ∈ L)).card * (S.filter (fun q => q ∈ L)).card :=
        Nat.mul_le_mul_right _ h
      omega
    rw [Finset.sum_const, smul_eq_mul] at hge
    have h1 := Finset.card_le_card hsub
    rw [Finset.offDiag_card] at h1
    rw [Nat.mul_sub_one]
    omega

end ODStep_Erdos101_erdos_101_R1_H2_R1_H2_R2_H1_R2_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H1_R2.H1 := ODStep_Erdos101_erdos_101_R1_H2_R1_H2_R2_H1_R2_H1.leaf
