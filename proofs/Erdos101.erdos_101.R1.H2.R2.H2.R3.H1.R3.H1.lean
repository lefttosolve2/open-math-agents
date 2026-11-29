import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H1_R3

-- Step Erdos101.erdos_101.R1.H2.R2.H2.R3.H1.R3.H1: hypothesis H2 of reduction Erdos101.erdos_101.R1.H2.R2.H2.R3.H1.R3
-- Credit: @dogaozden

open EuclideanGeometry
open scoped Classical
open Finset

namespace OMAProofC101

lemma line_eq_of_mem {a b p q : ℝ²} (hab : a ≠ b) (hpq : p ≠ q)
    (hp : p ∈ line[ℝ, a, b]) (hq : q ∈ line[ℝ, a, b]) : line[ℝ, p, q] = line[ℝ, a, b] := by
  have hle : line[ℝ, p, q] ≤ line[ℝ, a, b] := affineSpan_pair_le_of_mem_of_mem hp hq
  refine AffineSubspace.eq_of_direction_eq_of_nonempty_of_le ?_ ⟨p, left_mem_affineSpan_pair ℝ p q⟩ hle
  have hd := AffineSubspace.direction_le hle
  rw [direction_affineSpan, direction_affineSpan, vectorSpan_pair, vectorSpan_pair] at hd ⊢
  apply Submodule.eq_of_le_of_finrank_eq hd
  rw [finrank_span_singleton (vsub_ne_zero.mpr hpq), finrank_span_singleton (vsub_ne_zero.mpr hab)]

lemma card_filter_four {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) : (S.filter (fun x => x ∈ L)).card = 4 := by
  simp only [linesWithPointsFor, Set.mem_setOf_eq] at h
  have e : ((S.filter (fun x => x ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
    ext x; simp [and_comm]
  rw [← Set.ncard_coe_finset, e]
  exact h.2

lemma eq_of_two {S : Finset ℝ²} {L L' : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) (hL' : L' ∈ linesWithPointsFor 4 (S : Set ℝ²))
    {p q : ℝ²} (hpq : p ≠ q) (hp : p ∈ L) (hq : q ∈ L) (hp' : p ∈ L') (hq' : q ∈ L') :
    L = L' := by
  simp only [linesWithPointsFor, Set.mem_setOf_eq] at hL hL'
  obtain ⟨⟨a, -, b, -, hab, rfl⟩, -⟩ := hL
  obtain ⟨⟨c, -, d, -, hcd, rfl⟩, -⟩ := hL'
  rw [← line_eq_of_mem hab hpq hp hq, line_eq_of_mem hcd hpq hp' hq']

end OMAProofC101

open OMAProofC101

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H1_R3.H1 := by
  intro S A hA
  refine ⟨?_, ?_⟩
  · have e : ∑ p ∈ S, (A.filter (fun L => p ∈ L)).card
        = ∑ L ∈ A, (S.filter (fun p => p ∈ L)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [e, Finset.sum_congr rfl (fun L hL => card_filter_four (hA L hL)), Finset.sum_const,
      smul_eq_mul, mul_comm]
  · intro p hp
    let t : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => (S.filter (fun x => x ∈ L)).erase p
    have ht : ∀ L ∈ A.filter (fun L => p ∈ L), (t L).card = 3 := by
      intro L hL
      have hL' := Finset.mem_filter.mp hL
      have hpL : p ∈ S.filter (fun x => x ∈ L) := Finset.mem_filter.mpr ⟨hp, hL'.2⟩
      simp only [t]
      rw [Finset.card_erase_of_mem hpL, card_filter_four (hA L hL'.1)]
    have hdisj : ((A.filter (fun L => p ∈ L) : Finset _) : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint t := by
      intro L hL L' hL' hne
      show Disjoint (t L) (t L')
      rw [Finset.disjoint_left]
      intro q hq hq'
      simp only [t, Finset.mem_erase, Finset.mem_filter] at hq hq'
      have hL1 := Finset.mem_filter.mp (Finset.mem_coe.mp hL)
      have hL2 := Finset.mem_filter.mp (Finset.mem_coe.mp hL')
      exact hne (eq_of_two (hA L hL1.1) (hA L' hL2.1) (Ne.symm hq.1) hL1.2 hq.2.2 hL2.2 hq'.2.2)
    have hsub : (A.filter (fun L => p ∈ L)).biUnion t ⊆ S.erase p := by
      intro q hq
      simp only [Finset.mem_biUnion, t, Finset.mem_erase, Finset.mem_filter] at hq
      obtain ⟨L, _, hne, hqS, _⟩ := hq
      exact Finset.mem_erase.mpr ⟨hne, hqS⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl ht, Finset.sum_const, smul_eq_mul,
      Finset.card_erase_of_mem hp] at h1
    omega
