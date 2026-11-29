import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R4_H2_R4
import Mathlib
namespace OMAProof89316H1
open EuclideanGeometry
open scoped Classical
theorem main : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R4_H2_R4.H1 := by
  intro B U h1 h2
  set P := B.offDiag with hP
  have key : ∀ p ∈ U, 4 ≤ (P.filter (fun e => p ∈ line[ℝ, e.1, e.2])).card := by
    intro p hp
    obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, hne, hpab, hpcd⟩ := h2 p hp
    have sba : line[ℝ, b, a] = line[ℝ, a, b] := by rw [Set.pair_comm]
    have sdc : line[ℝ, d, c] = line[ℝ, c, d] := by rw [Set.pair_comm]
    have hsub : ({(a, b), (b, a), (c, d), (d, c)} : Finset (ℝ² × ℝ²)) ⊆
        P.filter (fun e => p ∈ line[ℝ, e.1, e.2]) := by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩, hpab⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hb, ha, Ne.symm hab⟩,
          by simp only; rw [sba]; exact hpab⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hc, hd, hcd⟩, hpcd⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hd, hc, Ne.symm hcd⟩,
          by simp only; rw [sdc]; exact hpcd⟩
    have n1 : (a, b) ≠ (b, a) := fun h => hab (Prod.mk.inj h).1
    have n2 : (a, b) ≠ (c, d) := fun h => by
      obtain ⟨e1, e2⟩ := Prod.mk.inj h; subst e1 e2; first | exact hne rfl | exact hne (by rw [Set.pair_comm])
    have n3 : (a, b) ≠ (d, c) := fun h => by
      obtain ⟨e1, e2⟩ := Prod.mk.inj h; subst e1 e2; first | first | exact hne rfl | exact hne (by rw [Set.pair_comm]) | exact hne (by rw [Set.pair_comm])
    have n4 : (b, a) ≠ (c, d) := fun h => by
      obtain ⟨e1, e2⟩ := Prod.mk.inj h; subst e1 e2; first | first | exact hne rfl | exact hne (by rw [Set.pair_comm]) | exact hne (by rw [Set.pair_comm])
    have n5 : (b, a) ≠ (d, c) := fun h => by
      obtain ⟨e1, e2⟩ := Prod.mk.inj h; subst e1 e2; first | first | exact hne rfl | exact hne (by rw [Set.pair_comm]) | exact hne (by rw [Set.pair_comm])
    have n6 : (c, d) ≠ (d, c) := fun h => hcd (Prod.mk.inj h).1
    have hcard : ({(a, b), (b, a), (c, d), (d, c)} : Finset (ℝ² × ℝ²)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [n1, n2, n3]),
        Finset.card_insert_of_notMem (by simp [n4, n5]), Finset.card_pair n6]
    rw [← hcard]
    exact Finset.card_le_card hsub
  have hswap : ∑ p ∈ U, (P.filter (fun e => p ∈ line[ℝ, e.1, e.2])).card =
      ∑ e ∈ P, (U.filter (fun p => p ∈ line[ℝ, e.1, e.2])).card := by
    simp only [Finset.card_filter]; exact Finset.sum_comm
  have hA : U.card * 4 ≤ ∑ p ∈ U, (P.filter (fun e => p ∈ line[ℝ, e.1, e.2])).card := by
    rw [← smul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum key
  have hB : ∑ e ∈ P, (U.filter (fun p => p ∈ line[ℝ, e.1, e.2])).card ≤ P.card * 2 := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum (fun e he => ?_)
    obtain ⟨he1, he2, hne⟩ := Finset.mem_offDiag.mp he
    exact h1 e.1 he1 e.2 he2 hne
  have hPc : P.card = B.card * B.card - B.card := Finset.offDiag_card B
  rw [Nat.mul_sub_one]
  omega

end OMAProof89316H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R4_H2_R4.H1 := OMAProof89316H1.main
