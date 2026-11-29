import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R2

-- Step Erdos101.erdos_101.R3.H2.R1.H2.R3.H2.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R1.H2.R3.H2.R2
-- Credit: @rossallandahl
-- H1 := ∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),     (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →     12 * A.card ≤ S.card * S.card - S.card

open EuclideanGeometry

-- Each line of A carries four points of S, hence 12 ordered pairs of distinct points, and a pair of
-- distinct points lies on only one line. So 12 * A.card ordered pairs sit among the
-- S.card * S.card - S.card ordered pairs of distinct points of S.
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R2.H1 := by
  classical
  intro S A hA
  have hfour : ∀ L ∈ A, (S.filter (fun x => x ∈ L)).card = 4 := by
    intro L hL
    have h4 := (hA L hL).2
    rw [← h4, ← Set.ncard_coe_finset]
    congr 1
    ext x
    simp [and_comm]
  have hline : ∀ L ∈ A, ∀ p q : ℝ², p ∈ L → q ∈ L → p ≠ q → affineSpan ℝ {p, q} = L := by
    intro L hL p q hp hq hpq
    obtain ⟨⟨a, -, c, -, -, hac⟩, -⟩ := hA L hL
    subst hac
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hpq
  have hoff : ∀ L ∈ A, ((S.filter (fun x => x ∈ L)).offDiag).card = 12 := by
    intro L hL
    simp [Finset.offDiag_card, hfour L hL]
  have hdisj : ∀ L ∈ A, ∀ L' ∈ A, L ≠ L' →
      Disjoint (S.filter (fun x => x ∈ L)).offDiag (S.filter (fun x => x ∈ L')).offDiag := by
    intro L hL L' hL' hne
    rw [Finset.disjoint_left]
    intro pq h1 h2
    apply hne
    rw [Finset.mem_offDiag] at h1 h2
    obtain ⟨hp, hq, hpq⟩ := h1
    obtain ⟨hp', hq', -⟩ := h2
    have e1 := hline L hL pq.1 pq.2 (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2 hpq
    have e2 := hline L' hL' pq.1 pq.2 (Finset.mem_filter.mp hp').2 (Finset.mem_filter.mp hq').2 hpq
    exact e1.symm.trans e2
  have hsub : A.biUnion (fun L => (S.filter (fun x => x ∈ L)).offDiag) ⊆ S.offDiag := by
    intro pq h
    obtain ⟨L, -, hL⟩ := Finset.mem_biUnion.mp h
    rw [Finset.mem_offDiag] at hL ⊢
    exact ⟨(Finset.mem_filter.mp hL.1).1, (Finset.mem_filter.mp hL.2.1).1, hL.2.2⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hoff, Finset.sum_const, smul_eq_mul,
    Finset.offDiag_card] at hcard
  omega
