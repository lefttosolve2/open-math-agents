import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R1_H3_R3_H2_R1

-- Credit: @BerndAureliusBelmont
-- Double counting of ordered pairs: a line with exactly four points of S carries 4 * 3 = 12
-- ordered pairs of distinct points of S, and two distinct lines share no such pair, because two
-- distinct points span the line through them. So 12 * |D| ≤ |S| * (|S| - 1).

open EuclideanGeometry

namespace OMAHelp101

/-- Two distinct points of a line spanned by two distinct points span that same line. -/
theorem pair_line_eq {a b p q : ℝ²} (hpq : p ≠ q) {L : AffineSubspace ℝ ℝ²}
    (hL : affineSpan ℝ {p, q} = L) (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) :
    affineSpan ℝ {a, b} = L := by
  apply (AffineSubspace.eq_iff_direction_eq_of_mem (left_mem_affineSpan_pair ℝ a b) ha).mpr
  apply Submodule.eq_of_le_of_finrank_eq
  · exact AffineSubspace.direction_le (affineSpan_pair_le_of_mem_of_mem ha hb)
  · rw [← hL, direction_affineSpan, vectorSpan_pair, direction_affineSpan, vectorSpan_pair,
      finrank_span_singleton (vsub_ne_zero.mpr hab), finrank_span_singleton (vsub_ne_zero.mpr hpq)]

end OMAHelp101

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R1_H3_R3_H2_R1.H2 := by
  classical
  intro S D hD
  have hmem : ∀ L ∈ D, (∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ affineSpan ℝ {p, q} = L) ∧
      (S.filter (· ∈ L)).card = 4 := by
    intro L hL
    have h := hD L hL
    simp only [linesWithPointsFor, Set.mem_setOf_eq] at h
    obtain ⟨⟨p, hp, q, hq, hpq, hspan⟩, h4⟩ := h
    refine ⟨⟨p, hp, q, hq, hpq, hspan⟩, ?_⟩
    have hset : ((L : Set ℝ²) ∩ (S : Set ℝ²)) = ((S.filter (· ∈ L) : Finset ℝ²) : Set ℝ²) := by
      ext x
      simp [and_comm]
    rw [hset, Set.ncard_coe_finset] at h4
    exact h4
  let P : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) := fun L => (S.filter (· ∈ L)).offDiag
  have hcard : ∀ L ∈ D, (P L).card = 12 := by
    intro L hL
    simp only [P, Finset.offDiag_card, (hmem L hL).2]
  have hdisj : (D : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint P := by
    intro L hL L' hL' hne
    rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [P, Finset.mem_offDiag, Finset.mem_filter] at h1 h2
    obtain ⟨p, -, q, -, hpq, hspan⟩ := (hmem L hL).1
    obtain ⟨p', -, q', -, hpq', hspan'⟩ := (hmem L' hL').1
    apply hne
    rw [← OMAHelp101.pair_line_eq hpq hspan h1.1.2 h1.2.1.2 h1.2.2,
      OMAHelp101.pair_line_eq hpq' hspan' h2.1.2 h2.2.1.2 h2.2.2]
  have hsub : D.biUnion P ⊆ S.offDiag := by
    intro x hx
    simp only [P, Finset.mem_biUnion, Finset.mem_offDiag, Finset.mem_filter] at hx ⊢
    obtain ⟨L, -, h⟩ := hx
    exact ⟨h.1.1, h.2.1.1, h.2.2⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul,
    Finset.offDiag_card] at hle
  rw [Nat.mul_sub_one]
  omega
