import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R2_H2_R2

-- Credit: @BerndAureliusBelmont
-- Each line of A meets S in exactly four points. Double counting point-line incidences gives
-- the sum identity. For a fixed p, the lines of A through p carry three further points of S each,
-- and two of these lines share only p, because two distinct points span the line through them.
-- So 3 * (number of lines through p) ≤ |S| - 1.

open EuclideanGeometry

namespace OMAHelp101b

/-- Two distinct points of a line spanned by two distinct points span that same line. -/
theorem pair_line_eq {a b p q : ℝ²} (hpq : p ≠ q) {L : AffineSubspace ℝ ℝ²}
    (hL : affineSpan ℝ {p, q} = L) (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) :
    affineSpan ℝ {a, b} = L := by
  apply (AffineSubspace.eq_iff_direction_eq_of_mem (left_mem_affineSpan_pair ℝ a b) ha).mpr
  apply Submodule.eq_of_le_of_finrank_eq
  · exact AffineSubspace.direction_le (affineSpan_pair_le_of_mem_of_mem ha hb)
  · rw [← hL, direction_affineSpan, vectorSpan_pair, direction_affineSpan, vectorSpan_pair,
      finrank_span_singleton (vsub_ne_zero.mpr hab), finrank_span_singleton (vsub_ne_zero.mpr hpq)]

end OMAHelp101b

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R2_H2_R2.H2 := by
  classical
  intro S A hA
  have hmem : ∀ L ∈ A, (∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ affineSpan ℝ {p, q} = L) ∧
      (S.filter (· ∈ L)).card = 4 := by
    intro L hL
    have h := hA L hL
    simp only [linesWithPointsFor, Set.mem_setOf_eq] at h
    obtain ⟨⟨p, hp, q, hq, hpq, hspan⟩, h4⟩ := h
    refine ⟨⟨p, hp, q, hq, hpq, hspan⟩, ?_⟩
    have hset : ((L : Set ℝ²) ∩ (S : Set ℝ²)) = ((S.filter (· ∈ L) : Finset ℝ²) : Set ℝ²) := by
      ext x
      simp [and_comm]
    rw [hset, Set.ncard_coe_finset] at h4
    exact h4
  refine ⟨?_, ?_⟩
  · have hswap := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := S) (t := A) (r := fun p L => p ∈ L)
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at hswap
    rw [hswap, Finset.sum_congr rfl (fun L hL => (hmem L hL).2), Finset.sum_const, smul_eq_mul,
      mul_comm]
  · intro p hp
    let T : Finset (AffineSubspace ℝ ℝ²) := A.filter (fun L => p ∈ L)
    let Q : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => (S.filter (· ∈ L)).erase p
    have hcard : ∀ L ∈ T, (Q L).card = 3 := by
      intro L hL
      simp only [T, Finset.mem_filter] at hL
      have hpL : p ∈ S.filter (· ∈ L) := Finset.mem_filter.mpr ⟨hp, hL.2⟩
      simp only [Q, Finset.card_erase_of_mem hpL, (hmem L hL.1).2]
    have hdisj : (T : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint Q := by
      intro L hL L' hL' hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x h1 h2
      simp only [T, Finset.coe_filter, Set.mem_setOf_eq] at hL hL'
      simp only [Q, Finset.mem_erase, Finset.mem_filter] at h1 h2
      obtain ⟨a, -, b, -, hab, hspan⟩ := (hmem L hL.1).1
      obtain ⟨a', -, b', -, hab', hspan'⟩ := (hmem L' hL'.1).1
      apply hne
      rw [← OMAHelp101b.pair_line_eq hab hspan hL.2 h1.2.2 (Ne.symm h1.1),
        OMAHelp101b.pair_line_eq hab' hspan' hL'.2 h2.2.2 (Ne.symm h2.1)]
    have hsub : T.biUnion Q ⊆ S.erase p := by
      intro x hx
      simp only [Q, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_filter] at hx ⊢
      obtain ⟨L, -, h⟩ := hx
      exact ⟨h.1, h.2.1⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul,
      Finset.card_erase_of_mem hp] at hle
    simpa [T, mul_comm] using hle
