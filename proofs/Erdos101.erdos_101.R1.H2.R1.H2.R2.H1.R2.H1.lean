import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H1_R2

-- Step Erdos101.erdos_101.R1.H2.R1.H2.R2.H1.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H2.R1.H2.R2.H1.R2
-- Credit: @rossallandahl
-- H1 := ∀ S X Y Z : Finset ℝ², X ⊆ S → Y ⊆ S → Z ⊆ S →     ∀ B : Finset (AffineSubspace ℝ ℝ²),       (∀ L ∈ B, ∃ x ∈ X, ∃ y ∈ Y, ∃ z ∈ Z,         x ≠ y ∧ z ≠ x ∧ z ≠ y ∧ line[ℝ, x, y] = L ∧ z ∈ L) →       (∀ p ∈ S, 2 * (B.filter (fun L => p ∈ L)).card ≤ S.card - 1) ∧       6 * B.card ≤ S.card * (S.card - 1)

open EuclideanGeometry

-- Each line of B carries at least three points of S (its x, y and z) and two distinct points lie on
-- only one line. So through a point p the lines of B use up disjoint pairs of other points, and
-- overall they use up disjoint sets of at least six ordered pairs of distinct points.
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H1_R2.H1 := by
  classical
  intro S X Y Z hX hY hZ B hB
  have hline : ∀ L ∈ B, ∀ p q : ℝ², p ∈ L → q ∈ L → p ≠ q → affineSpan ℝ {p, q} = L := by
    intro L hL p q hp hq hpq
    obtain ⟨x, -, y, -, z, -, -, -, -, hxy, -⟩ := hB L hL
    subst hxy
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hpq
  have hthree : ∀ L ∈ B, 3 ≤ (S.filter (fun w => w ∈ L)).card := by
    intro L hL
    obtain ⟨x, hx, y, hy, z, hz, hxy, hzx, hzy, hL', hzL⟩ := hB L hL
    subst hL'
    have hsub : ({x, y, z} : Finset ℝ²) ⊆ S.filter (fun w => w ∈ affineSpan ℝ {x, y}) := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hX hx, left_mem_affineSpan_pair ℝ _ _⟩
      · exact Finset.mem_filter.mpr ⟨hY hy, right_mem_affineSpan_pair ℝ _ _⟩
      · exact Finset.mem_filter.mpr ⟨hZ hz, hzL⟩
    have h3 : ({x, y, z} : Finset ℝ²).card = 3 :=
      Finset.card_eq_three.mpr ⟨x, y, z, hxy, hzx.symm, hzy.symm, rfl⟩
    have h := Finset.card_le_card hsub
    omega
  refine ⟨?_, ?_⟩
  · intro p hp
    have h2 : ∀ L ∈ B.filter (fun L => p ∈ L),
        2 ≤ ((S.filter (fun w => w ∈ L)).erase p).card := by
      intro L hL
      obtain ⟨hLB, hpL⟩ := Finset.mem_filter.mp hL
      have h := Finset.card_erase_of_mem
        (Finset.mem_filter.mpr ⟨hp, hpL⟩ : p ∈ S.filter (fun w => w ∈ L))
      have h3 := hthree L hLB
      omega
    have hdisj : ∀ L ∈ B.filter (fun L => p ∈ L), ∀ L' ∈ B.filter (fun L => p ∈ L), L ≠ L' →
        Disjoint ((S.filter (fun w => w ∈ L)).erase p)
          ((S.filter (fun w => w ∈ L')).erase p) := by
      intro L hL L' hL' hne
      obtain ⟨hLB, hpL⟩ := Finset.mem_filter.mp hL
      obtain ⟨hLB', hpL'⟩ := Finset.mem_filter.mp hL'
      rw [Finset.disjoint_left]
      intro w hw hw'
      apply hne
      obtain ⟨hwp, hwS⟩ := Finset.mem_erase.mp hw
      obtain ⟨-, hwS'⟩ := Finset.mem_erase.mp hw'
      exact (hline L hLB w p (Finset.mem_filter.mp hwS).2 hpL hwp).symm.trans
        (hline L' hLB' w p (Finset.mem_filter.mp hwS').2 hpL' hwp)
    have hsub : (B.filter (fun L => p ∈ L)).biUnion
        (fun L => (S.filter (fun w => w ∈ L)).erase p) ⊆ S.erase p := by
      intro w hw
      obtain ⟨L, -, hwL⟩ := Finset.mem_biUnion.mp hw
      obtain ⟨hwp, hwS⟩ := Finset.mem_erase.mp hwL
      exact Finset.mem_erase.mpr ⟨hwp, (Finset.mem_filter.mp hwS).1⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_biUnion hdisj, Finset.card_erase_of_mem hp] at hcard
    have hlow := Finset.card_nsmul_le_sum (B.filter (fun L => p ∈ L))
      (fun L => ((S.filter (fun w => w ∈ L)).erase p).card) 2 h2
    rw [smul_eq_mul] at hlow
    omega
  · have hoff : ∀ L ∈ B, 6 ≤ ((S.filter (fun w => w ∈ L)).offDiag).card := by
      intro L hL
      have h3 := hthree L hL
      have hm := Nat.mul_le_mul_right (S.filter (fun w => w ∈ L)).card h3
      rw [Finset.offDiag_card]
      omega
    have hdisj : ∀ L ∈ B, ∀ L' ∈ B, L ≠ L' →
        Disjoint (S.filter (fun w => w ∈ L)).offDiag (S.filter (fun w => w ∈ L')).offDiag := by
      intro L hL L' hL' hne
      rw [Finset.disjoint_left]
      intro pq h1 h2
      apply hne
      rw [Finset.mem_offDiag] at h1 h2
      obtain ⟨hp, hq, hpq⟩ := h1
      obtain ⟨hp', hq', -⟩ := h2
      exact (hline L hL pq.1 pq.2 (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2
        hpq).symm.trans (hline L' hL' pq.1 pq.2 (Finset.mem_filter.mp hp').2
        (Finset.mem_filter.mp hq').2 hpq)
    have hsub : B.biUnion (fun L => (S.filter (fun w => w ∈ L)).offDiag) ⊆ S.offDiag := by
      intro pq h
      obtain ⟨L, -, hL⟩ := Finset.mem_biUnion.mp h
      rw [Finset.mem_offDiag] at hL ⊢
      exact ⟨(Finset.mem_filter.mp hL.1).1, (Finset.mem_filter.mp hL.2.1).1, hL.2.2⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_biUnion hdisj, Finset.offDiag_card] at hcard
    have hlow := Finset.card_nsmul_le_sum B
      (fun L => ((S.filter (fun w => w ∈ L)).offDiag).card) 6 hoff
    rw [smul_eq_mul] at hlow
    rw [Nat.mul_sub_one]
    omega
