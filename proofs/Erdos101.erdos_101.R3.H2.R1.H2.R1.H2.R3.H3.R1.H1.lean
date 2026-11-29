import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R3_H3_R1
import Mathlib

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R3_H3_R1.H1 := by
  classical
  intro S D hD
  let pts (L : AffineSubspace ℝ ℝ²) := S.filter (fun p => p ∈ L)
  have h4 : ∀ L ∈ D, (pts L).card = 4 := by
    intro L hL
    obtain ⟨-, hncard⟩ := hD L hL
    have hinter : ((pts L : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
      ext p
      simp [pts, and_comm]
    rw [← Set.ncard_coe_finset, hinter]
    exact hncard
  have huniq : ∀ L1 ∈ D, ∀ L2 ∈ D, ∀ p q : ℝ², p ≠ q → p ∈ pts L1 → q ∈ pts L1 →
      p ∈ pts L2 → q ∈ pts L2 → L1 = L2 := by
    intro L1 hL1 L2 hL2 p q hpq hp1 hq1 hp2 hq2
    obtain ⟨⟨a, -, b, -, -, hEq1⟩, -⟩ := hD L1 hL1
    obtain ⟨⟨c, -, d, -, -, hEq2⟩, -⟩ := hD L2 hL2
    have hpL1 : p ∈ line[ℝ, a, b] := by simpa [pts, hEq1] using hp1
    have hqL1 : q ∈ line[ℝ, a, b] := by simpa [pts, hEq1] using hq1
    have hpL2 : p ∈ line[ℝ, c, d] := by simpa [pts, hEq2] using hp2
    have hqL2 : q ∈ line[ℝ, c, d] := by simpa [pts, hEq2] using hq2
    have hL1eq : L1 = line[ℝ, p, q] := by
      rw [hEq1, (affineSpan_pair_eq_of_mem_of_mem_of_ne hpL1 hqL1 hpq).symm]
    have hL2eq : L2 = line[ℝ, p, q] := by
      rw [hEq2, (affineSpan_pair_eq_of_mem_of_mem_of_ne hpL2 hqL2 hpq).symm]
    rw [hL1eq, hL2eq]
  have hpw : (D : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint (fun L => (pts L).offDiag) := by
    intro L1 hL1 L2 hL2 hne
    refine Finset.disjoint_left.mpr ?_
    intro pq hpq hpq2
    apply hne
    have h1 := Finset.mem_offDiag.mp hpq
    have h2 := Finset.mem_offDiag.mp hpq2
    exact huniq L1 hL1 L2 hL2 pq.1 pq.2 h1.2.2 h1.1 h1.2.1 h2.1 h2.2.1
  have hsum : ∑ L ∈ D, (pts L).offDiag.card = 12 * D.card := by
    have h12 : ∀ L ∈ D, (pts L).offDiag.card = 12 := by
      intro L hL
      rw [Finset.offDiag_card, h4 L hL]
      decide
    rw [Finset.sum_congr rfl h12, Finset.sum_const, Nat.smul_eq_mul, Nat.mul_comm]
  have hcard : (D.biUnion fun L => (pts L).offDiag).card = ∑ L ∈ D, (pts L).offDiag.card :=
    Finset.card_biUnion hpw
  have hsub : D.biUnion (fun L => (pts L).offDiag) ⊆ S.offDiag := by
    intro pq hpq
    obtain ⟨L, -, hpq⟩ := Finset.mem_biUnion.mp hpq
    have hm := Finset.mem_offDiag.mp hpq
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp hm.1).1, (Finset.mem_filter.mp hm.2.1).1, hm.2.2⟩
  have hle : 12 * D.card ≤ (S.offDiag).card := by
    rw [← hsum, ← hcard]
    exact Finset.card_le_card hsub
  rw [Finset.offDiag_card] at hle
  rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  exact hle
