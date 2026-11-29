import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R2_H2_R1

-- Step Erdos101.erdos_101.R1.H1.R1.H1.R2.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R1.H1.R2.H2.R2.H2.R1
-- Credit: @rossallandahl
-- H1 := ∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),     (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →     (∑ L ∈ A, (S.filter (fun p => p ∈ L)).card) = 4 * A.card →     (∑ p ∈ S, (A.filter (fun L => p ∈ L)).card = 4 * A.card) ∧     (∀ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1)

open EuclideanGeometry

-- Double counting gives the sum. For a point p, the lines of A through p each carry three further
-- points of S, and two such lines share no point other than p, so 3 * (lines through p) fits in
-- S.card - 1.
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R2_H2_R1.H1 := by
  classical
  intro S A hA _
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
  refine ⟨?_, ?_⟩
  · calc ∑ p ∈ S, (A.filter (fun L => p ∈ L)).card
        = ∑ L ∈ A, (S.filter (fun p => p ∈ L)).card := by
          simp only [Finset.card_filter]
          exact Finset.sum_comm
      _ = ∑ L ∈ A, 4 := Finset.sum_congr rfl hfour
      _ = 4 * A.card := by simp [mul_comm]
  · intro p hp
    have h3 : ∀ L ∈ A.filter (fun L => p ∈ L),
        ((S.filter (fun x => x ∈ L)).erase p).card = 3 := by
      intro L hL
      obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
      have h := Finset.card_erase_of_mem
        (Finset.mem_filter.mpr ⟨hp, hpL⟩ : p ∈ S.filter (fun x => x ∈ L))
      have h4 := hfour L hLA
      omega
    have hdisj : ∀ L ∈ A.filter (fun L => p ∈ L), ∀ L' ∈ A.filter (fun L => p ∈ L), L ≠ L' →
        Disjoint ((S.filter (fun x => x ∈ L)).erase p)
          ((S.filter (fun x => x ∈ L')).erase p) := by
      intro L hL L' hL' hne
      obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
      obtain ⟨hLA', hpL'⟩ := Finset.mem_filter.mp hL'
      rw [Finset.disjoint_left]
      intro x hx hx'
      apply hne
      obtain ⟨hxp, hxS⟩ := Finset.mem_erase.mp hx
      obtain ⟨-, hxS'⟩ := Finset.mem_erase.mp hx'
      exact (hline L hLA x p (Finset.mem_filter.mp hxS).2 hpL hxp).symm.trans
        (hline L' hLA' x p (Finset.mem_filter.mp hxS').2 hpL' hxp)
    have hsub : (A.filter (fun L => p ∈ L)).biUnion
        (fun L => (S.filter (fun x => x ∈ L)).erase p) ⊆ S.erase p := by
      intro x hx
      obtain ⟨L, -, hxL⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨hxp, hxS⟩ := Finset.mem_erase.mp hxL
      exact Finset.mem_erase.mpr ⟨hxp, (Finset.mem_filter.mp hxS).1⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul,
      Finset.card_erase_of_mem hp] at hcard
    omega
