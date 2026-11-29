import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R3

-- Step Erdos101.erdos_101.R1.H1.R2.H2.R3.H2: hypothesis H2 of reduction Erdos101.erdos_101.R1.H1.R2.H2.R3
-- Credit: @heftystepon123-bit

open scoped Classical BigOperators in
open EuclideanGeometry Finset in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3.H2 := by
  intro η hη S W0 W1 W3 hS1 _ _ hW3 d03 d13 B hB hL
  have hsum_nat : ∑ r ∈ W3, (B.filter (r ∈ ·)).card = B.card := by
    calc ∑ r ∈ W3, (B.filter (r ∈ ·)).card
        = ∑ L ∈ B, (W3.filter (· ∈ L)).card := by simp only [card_filter]; exact sum_comm
      _ = ∑ _ ∈ B, 1 := sum_congr rfl fun L hL' => (hL L hL').2.2.2
      _ = B.card := by simp
  have hsum : ∑ r ∈ W3, ((B.filter (r ∈ ·)).card : ℝ) = (B.card : ℝ) := by exact_mod_cast hsum_nat
  have hSpos : (0 : ℝ) < S.card := by exact_mod_cast (by omega : 0 < S.card)
  have hW3ne : W3.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at hsum
    nlinarith [mul_pos hη (pow_pos hSpos 2)]
  have hW3le : (W3.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast card_le_card hW3
  have havg : ∑ _ ∈ W3, (η * (S.card : ℝ)) ≤ ∑ r ∈ W3, ((B.filter (r ∈ ·)).card : ℝ) := by
    rw [sum_const, nsmul_eq_mul, hsum]
    nlinarith [mul_le_mul_of_nonneg_left hW3le (mul_nonneg hη.le hSpos.le)]
  obtain ⟨r₀, hr₀, hdeg⟩ := exists_le_of_sum_le hW3ne havg
  have hbij : ∀ W : Finset ℝ², Disjoint W W3 → (∀ L ∈ B, (W.filter (· ∈ L)).card = 1) →
      (W.filter (fun p => ∃ L ∈ B, r₀ ∈ L ∧ p ∈ L)).card = (B.filter (r₀ ∈ ·)).card := by
    intro W hdisj hW1
    have hpick : ∀ L ∈ B, ∃ p ∈ W, p ∈ L := fun L hL' => by
      obtain ⟨p, hp⟩ := card_pos.mp (by rw [hW1 L hL']; decide)
      exact ⟨p, (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩
    refine (card_bij (fun L hL' => Classical.choose (hpick L (mem_filter.mp hL').1)) ?_ ?_ ?_).symm
    · intro L hL'
      obtain ⟨hLB, hr₀L⟩ := mem_filter.mp hL'
      obtain ⟨hpW, hpL⟩ := Classical.choose_spec (hpick L hLB)
      exact mem_filter.mpr ⟨hpW, L, hLB, hr₀L, hpL⟩
    · intro L₁ hL₁ L₂ hL₂ heq
      obtain ⟨hL₁B, hr₁⟩ := mem_filter.mp hL₁; obtain ⟨hL₂B, hr₂⟩ := mem_filter.mp hL₂
      obtain ⟨hp₁W, hp₁L⟩ := Classical.choose_spec (hpick L₁ hL₁B)
      obtain ⟨_, hp₂L⟩ := Classical.choose_spec (hpick L₂ hL₂B)
      rw [← heq] at hp₂L
      have hne : r₀ ≠ Classical.choose (hpick L₁ hL₁B) := fun h =>
        disjoint_left.mp hdisj hp₁W (h ▸ hr₀)
      obtain ⟨a₁, _, b₁, _, _, e₁⟩ := (hL L₁ hL₁B).1.1
      obtain ⟨a₂, _, b₂, _, _, e₂⟩ := (hL L₂ hL₂B).1.1
      subst e₁; subst e₂
      exact (affineSpan_pair_eq_of_mem_of_mem_of_ne hr₁ hp₁L hne).symm.trans
        (affineSpan_pair_eq_of_mem_of_mem_of_ne hr₂ hp₂L hne)
    · intro p hp
      obtain ⟨hpW, L, hLB, hr₀L, hpL⟩ := mem_filter.mp hp
      refine ⟨L, mem_filter.mpr ⟨hLB, hr₀L⟩, ?_⟩
      obtain ⟨qW, qL⟩ := Classical.choose_spec (hpick L hLB)
      exact card_le_one.mp (hW1 L hLB).le _ (mem_filter.mpr ⟨qW, qL⟩) _ (mem_filter.mpr ⟨hpW, hpL⟩)
  exact ⟨r₀, hr₀, hdeg,
    hbij W0 d03 fun L hL' => (hL L hL').2.1,
    hbij W1 d13 fun L hL' => (hL L hL').2.2.1⟩
