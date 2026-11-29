import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H1_R2
import Mathlib

/-!
# Lines through a set meet it in disjoint bundles

A four-point line of `T` that passes through a point `b` uses at least one point of `T`
other than `b`. Distinct lines through the same `b` share no other point, so each such
line consumes a private point of `T`. Summing over `b ∈ B` bounds the lines that meet `B`.
-/

open EuclideanGeometry Finset
open scoped Classical

namespace Scratch101HitBound

private lemma line_eq_of_two_pts {S : Finset ℝ²} {L1 L2 : AffineSubspace ℝ ℝ²}
    (h1 : L1 ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (h2 : L2 ∈ linesWithPointsFor 4 (S : Set ℝ²))
    {p q : ℝ²} (hpq : p ≠ q)
    (hp1 : p ∈ L1) (hq1 : q ∈ L1) (hp2 : p ∈ L2) (hq2 : q ∈ L2) :
    L1 = L2 := by
  rcases h1.1 with ⟨x1, _, y1, _, _, rfl⟩
  rcases h2.1 with ⟨x2, _, y2, _, _, rfl⟩
  have e1 : line[ℝ, p, q] = line[ℝ, x1, y1] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hp1 hq1 hpq
  have e2 : line[ℝ, p, q] = line[ℝ, x2, y2] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hp2 hq2 hpq
  exact e1.symm.trans e2

private lemma card_inter_eq_four {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hfour : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have hncard := hfour.2
  have hset : ((L : Set ℝ²) ∩ (S : Set ℝ²)) =
      ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) := by
    ext p
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Finset.mem_filter, and_comm]
  rw [hset, Set.ncard_coe_finset] at hncard
  exact hncard

end Scratch101HitBound

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H1_R2.H2 := by
  intro T B L4 hL4
  let hit : ℝ² → Finset (AffineSubspace ℝ ℝ²) := fun b => L4.filter (fun L => b ∈ L)
  have hsub : L4.filter (fun L => ∃ b ∈ B, b ∈ L) ⊆ B.biUnion hit := by
    intro L hL
    obtain ⟨hLmem, hb⟩ := mem_filter.mp hL
    obtain ⟨b, hbB, hbL⟩ := hb
    exact mem_biUnion.mpr ⟨b, hbB, mem_filter.mpr ⟨hLmem, hbL⟩⟩
  have hline : ∀ b, (hit b).card ≤ T.card := by
    intro b
    let F := hit b
    let E : AffineSubspace ℝ ℝ² → Finset ℝ² :=
      fun L => (T.filter (fun p => p ∈ L)).erase b
    have hEpos : ∀ L ∈ F, 1 ≤ (E L).card := by
      intro L hL
      have hfour := hL4 L (mem_filter.mp hL).1
      have h4 := Scratch101HitBound.card_inter_eq_four hfour
      have hbL : b ∈ L := (mem_filter.mp hL).2
      by_cases hbT : b ∈ T
      · have hbF : b ∈ T.filter (fun p => p ∈ L) := mem_filter.mpr ⟨hbT, hbL⟩
        have hcard : (E L).card = 3 := by
          rw [card_erase_of_mem hbF, h4]
        omega
      · have hbnot : b ∉ T.filter (fun p => p ∈ L) := by
          intro hbF
          exact hbT (mem_filter.mp hbF).1
        change 1 ≤ ((T.filter (fun p => p ∈ L)).erase b).card
        rw [erase_eq_of_notMem hbnot, h4]
        omega
    have hdisj : (F : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint E := by
      intro L1 hL1 L2 hL2 hne
      dsimp only [Function.onFun]
      rw [disjoint_left]
      intro p hp1 hp2
      have hp1e := mem_erase.mp hp1
      have hp2e := mem_erase.mp hp2
      have hL1f := mem_filter.mp (mem_coe.mp hL1)
      have hL2f := mem_filter.mp (mem_coe.mp hL2)
      exact hne (Scratch101HitBound.line_eq_of_two_pts (hL4 L1 hL1f.1) (hL4 L2 hL2f.1)
        hp1e.1 (mem_filter.mp hp1e.2).2 hL1f.2 (mem_filter.mp hp2e.2).2 hL2f.2)
    have hsubT : F.biUnion E ⊆ T := by
      intro p hp
      obtain ⟨_, _, hpE⟩ := mem_biUnion.mp hp
      exact (mem_filter.mp (mem_erase.mp hpE).2).1
    have hone : F.card ≤ ∑ L ∈ F, (E L).card := by
      have : ∑ L ∈ F, (1 : ℕ) ≤ ∑ L ∈ F, (E L).card :=
        sum_le_sum fun L hL => hEpos L hL
      simpa [sum_const, smul_eq_mul] using this
    calc
      F.card ≤ ∑ L ∈ F, (E L).card := hone
      _ = (F.biUnion E).card := (card_biUnion hdisj).symm
      _ ≤ T.card := card_le_card hsubT
  calc
    (L4.filter (fun L => ∃ b ∈ B, b ∈ L)).card ≤ (B.biUnion hit).card := card_le_card hsub
    _ ≤ ∑ b ∈ B, (hit b).card := card_biUnion_le
    _ ≤ ∑ b ∈ B, T.card := sum_le_sum fun b _ => hline b
    _ = B.card * T.card := by simp [sum_const, smul_eq_mul]
