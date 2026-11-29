import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R5

-- Step Erdos101.erdos_101.R1.H1.R2.H2.R1.H2.R5.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R2.H2.R1.H2.R5
-- Credit: @joffewilliam
-- Keep the points of W0 on at least (eta / 2) |S| lines: the discarded ones carry at most
-- (eta / 2) |S|^2 lines, and no point lies on more than |S| four-point lines.

open EuclideanGeometry Finset
open scoped Classical Affine

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R5.H1 := by
  intro η hη S W0 W1 W2 W3 h0 _ _ _ _ _ _ _ _ _ B hB hL
  have hmax : ∀ p : ℝ², (B.filter (fun L => p ∈ L)).card ≤ S.card := by
    intro p
    have hsub : B.filter (fun L => p ∈ L) ⊆ S.image (fun q => line[ℝ, p, q]) := by
      intro L hLp
      obtain ⟨hLB, hpL⟩ := Finset.mem_filter.1 hLp
      have h4 := (hL L hLB).1
      dsimp only [linesWithPointsFor] at h4
      obtain ⟨⟨a, _, b, _, _, hab⟩, hn⟩ := h4
      have e : ((L : Set ℝ²) ∩ (S : Set ℝ²)) = ((S.filter fun r => r ∈ L : Finset ℝ²) : Set ℝ²) := by
        ext r
        simp [and_comm]
      rw [e, Set.ncard_coe_finset] at hn
      obtain ⟨q, hq, hqp⟩ := Finset.exists_mem_ne
        (show 1 < (S.filter fun r => r ∈ L).card by omega) p
      obtain ⟨hqS, hqL⟩ := Finset.mem_filter.1 hq
      refine Finset.mem_image.2 ⟨q, hqS, ?_⟩
      refine Eq.trans ?_ hab
      exact affineSpan_pair_eq_of_mem_of_mem_of_ne (by rw [hab]; exact hpL)
        (by rw [hab]; exact hqL) hqp.symm
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  set U := W0.filter (fun p => (η / 2) * (S.card : ℝ) ≤ ((B.filter (fun L => p ∈ L)).card : ℝ))
    with hU
  set D := B.filter (fun L => ∃ p ∈ U, p ∈ L) with hD
  have hlost : ((B.filter (fun L => ¬ ∃ p ∈ U, p ∈ L)).card : ℝ)
      ≤ (η / 2) * (S.card : ℝ) ^ 2 := by
    have hsub : B.filter (fun L => ¬ ∃ p ∈ U, p ∈ L)
        ⊆ (W0 \ U).biUnion (fun p => B.filter (fun L => p ∈ L)) := by
      intro L hLl
      obtain ⟨hLB, hno⟩ := Finset.mem_filter.1 hLl
      have h1 := (hL L hLB).2.1
      obtain ⟨p, hp⟩ := Finset.card_pos.1
        (show 0 < (W0.filter (fun p => p ∈ L)).card by omega)
      obtain ⟨hp0, hpL⟩ := Finset.mem_filter.1 hp
      exact Finset.mem_biUnion.2 ⟨p, Finset.mem_sdiff.2 ⟨hp0, fun h => hno ⟨p, h, hpL⟩⟩,
        Finset.mem_filter.2 ⟨hLB, hpL⟩⟩
    have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h2 : ((B.filter (fun L => ¬ ∃ p ∈ U, p ∈ L)).card : ℝ)
        ≤ ∑ p ∈ W0 \ U, ((B.filter (fun L => p ∈ L)).card : ℝ) := by
      exact_mod_cast h1
    have h3 : ∑ p ∈ W0 \ U, ((B.filter (fun L => p ∈ L)).card : ℝ)
        ≤ ∑ _p ∈ W0 \ U, (η / 2) * (S.card : ℝ) := by
      refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨hp0, hpU⟩ := Finset.mem_sdiff.1 hp
      exact le_of_lt (not_le.1 fun h => hpU (Finset.mem_filter.2 ⟨hp0, h⟩))
    rw [Finset.sum_const, nsmul_eq_mul] at h3
    have h4 : ((W0 \ U).card : ℝ) ≤ S.card := by
      exact_mod_cast Finset.card_le_card (Finset.sdiff_subset.trans h0)
    have h5 := mul_le_mul_of_nonneg_right h4
      (show (0 : ℝ) ≤ (η / 2) * (S.card : ℝ) from
        mul_nonneg (by linarith) (Nat.cast_nonneg _))
    nlinarith
  have hDcard : (η / 2) * (S.card : ℝ) ^ 2 ≤ D.card := by
    have h : D.card + (B.filter (fun L => ¬ ∃ p ∈ U, p ∈ L)).card = B.card :=
      Finset.card_filter_add_card_filter_not _
    have hR : (D.card : ℝ) + (B.filter (fun L => ¬ ∃ p ∈ U, p ∈ L)).card = B.card := by
      exact_mod_cast h
    linarith
  refine ⟨U, Finset.filter_subset _ _, D, Finset.filter_subset _ _, ?_, hDcard, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos S.card with h | h
    · rw [h]
      simp
    have hpos : (0 : ℝ) < S.card := by exact_mod_cast h
    have hsub : D ⊆ U.biUnion (fun p => B.filter (fun L => p ∈ L)) := by
      intro L hLD
      obtain ⟨hLB, p, hp, hpL⟩ := Finset.mem_filter.1 hLD
      exact Finset.mem_biUnion.2 ⟨p, hp, Finset.mem_filter.2 ⟨hLB, hpL⟩⟩
    have h1 : D.card ≤ U.card * S.card := by
      refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
      have := Finset.sum_le_card_nsmul U (fun p => (B.filter (fun L => p ∈ L)).card) S.card
        (fun p _ => hmax p)
      simpa using this
    have h2 : (D.card : ℝ) ≤ (U.card : ℝ) * S.card := by exact_mod_cast h1
    refine le_of_mul_le_mul_right ?_ hpos
    nlinarith
  · intro L hLD
    obtain ⟨hLB, p, hp, hpL⟩ := Finset.mem_filter.1 hLD
    have h1 := (hL L hLB).2.1
    have h2 : (U.filter (fun p => p ∈ L)).card ≤ (W0.filter (fun p => p ∈ L)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
    have h3 : 0 < (U.filter (fun p => p ∈ L)).card :=
      Finset.card_pos.2 ⟨p, Finset.mem_filter.2 ⟨hp, hpL⟩⟩
    omega
  · intro p hp
    have e : D.filter (fun L => p ∈ L) = B.filter (fun L => p ∈ L) := by
      ext L
      constructor
      · intro h
        obtain ⟨hLD, hpL⟩ := Finset.mem_filter.1 h
        exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hLD).1, hpL⟩
      · intro h
        obtain ⟨hLB, hpL⟩ := Finset.mem_filter.1 h
        exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hLB, p, hp, hpL⟩, hpL⟩
    rw [e]
    exact (Finset.mem_filter.1 hp).2
