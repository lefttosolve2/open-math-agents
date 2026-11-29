import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R2_H2_R1

-- Step Erdos101.erdos_101.R1.H1.R1.H1.R2.H2.R2.H2.R1.H1
-- Credit: @dogaozden
-- Double counting incidences; the lines of A through p meet only at p, each carrying three other points of S.

open EuclideanGeometry
open scoped Classical

theorem cC55558_card4 {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) : (S.filter (fun p => p ∈ L)).card = 4 := by
  unfold linesWithPointsFor at h
  have h4 := h.2
  rw [← Set.ncard_coe_finset, ← h4]
  congr 1
  ext p
  simp only [Finset.coe_filter, Set.mem_setOf_eq, Set.mem_inter_iff, Finset.mem_coe, SetLike.mem_coe]
  tauto

theorem cC55558_line {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²} (hp : p ∈ L) (hq : q ∈ L) (hpq : p ≠ q) :
    line[ℝ, p, q] = L := by
  unfold linesWithPointsFor at h
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := h
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hpq

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R2_H2_R1.H1 := by
  intro S A hA hsum
  refine ⟨?_, ?_⟩
  · rw [← hsum]
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  · intro p hp
    have hcard : ∀ L ∈ A.filter (fun L => p ∈ L), ((S.filter (fun x => x ∈ L)).erase p).card = 3 := by
      intro L hL
      have hL' := Finset.mem_filter.mp hL
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, hL'.2⟩), cC55558_card4 (hA L hL'.1)]
    have hdisj : ((A.filter (fun L => p ∈ L) : Finset _) : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint
        (fun L => (S.filter (fun x => x ∈ L)).erase p) := by
      intro L hL M hM hLM
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro q hqL hqM
      have hL' := Finset.mem_filter.mp (Finset.mem_coe.mp hL)
      have hM' := Finset.mem_filter.mp (Finset.mem_coe.mp hM)
      obtain ⟨hqp, hq⟩ := Finset.mem_erase.mp hqL
      obtain ⟨_, hq'⟩ := Finset.mem_erase.mp hqM
      apply hLM
      rw [← cC55558_line (hA L hL'.1) hL'.2 (Finset.mem_filter.mp hq).2 (Ne.symm hqp),
        ← cC55558_line (hA M hM'.1) hM'.2 (Finset.mem_filter.mp hq').2 (Ne.symm hqp)]
    have hsub : (A.filter (fun L => p ∈ L)).biUnion (fun L => (S.filter (fun x => x ∈ L)).erase p)
        ⊆ S.erase p := by
      intro x hx
      obtain ⟨L, _, hx⟩ := Finset.mem_biUnion.mp hx
      exact Finset.erase_subset_erase p (Finset.filter_subset _ _) hx
    have hle := Finset.card_le_card hsub
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul,
      Finset.card_erase_of_mem hp] at hle
    omega
