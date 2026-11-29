import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R2_H1_R1

-- Step Erdos101.erdos_101.R1.H1.R2.H2.R3.H4.R2.H1.R1.H2: hypothesis H2 of reduction Erdos101.erdos_101.R1.H1.R2.H2.R3.H4.R2.H1.R1
-- Credit: @joffewilliam
-- The squares of the degrees are large and there are few lines, so the sum over ordered pairs is
-- large. W1 has at most three quarters of the points, so some pair is above the average.

open EuclideanGeometry Finset
open scoped Classical Affine

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R2_H1_R1.H2 := by
  intro η S W0 W1 B hη hηn h0 h1 hdisj hW0 hB hdeg hid
  have hn : (0 : ℝ) < (S.card : ℝ) := by
    rcases Nat.eq_zero_or_pos S.card with h | h
    · rw [h, Nat.cast_zero, mul_zero] at hηn
      linarith
    · exact_mod_cast h
  obtain ⟨c, hc⟩ : ∃ c : ℝ² × ℝ² → ℕ, c = fun pq =>
      (W0.filter (fun x => (∃ L ∈ B, pq.1 ∈ L ∧ x ∈ L) ∧ (∃ L ∈ B, pq.2 ∈ L ∧ x ∈ L))).card :=
    ⟨_, rfl⟩
  have hsum : B.card + ∑ pq ∈ W1.offDiag, c pq
      = ∑ x ∈ W0, (B.filter (fun L => x ∈ L)).card ^ 2 := by
    rw [hc]
    exact hid
  have hsumR : (B.card : ℝ) + ∑ pq ∈ W1.offDiag, (c pq : ℝ)
      = ∑ x ∈ W0, ((B.filter (fun L => x ∈ L)).card : ℝ) ^ 2 := by
    exact_mod_cast hsum
  have hW0R : (S.card : ℝ) ≤ 4 * (W0.card : ℝ) := by exact_mod_cast hW0
  have hBR : 16 * (B.card : ℝ) ≤ (S.card : ℝ) ^ 2 := by exact_mod_cast hB
  have hlow : (W0.card : ℝ) * (η * (S.card : ℝ)) ^ 2
      ≤ ∑ x ∈ W0, ((B.filter (fun L => x ∈ L)).card : ℝ) ^ 2 := by
    rw [← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun x hx => ?_
    exact pow_le_pow_left₀ (mul_nonneg hη.le hn.le) (hdeg x hx) 2
  have hW1 : (W1.card : ℝ) ≤ 3 / 4 * (S.card : ℝ) := by
    have h : W0.card + W1.card ≤ S.card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card (Finset.union_subset h0 h1)
    have h' : (W0.card : ℝ) + (W1.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast h
    linarith
  have hoff : (W1.offDiag.card : ℝ) ≤ 9 / 16 * (S.card : ℝ) ^ 2 := by
    have h : W1.offDiag.card ≤ W1.card * W1.card := by
      rw [Finset.offDiag_card]
      exact Nat.sub_le _ _
    have h' : (W1.offDiag.card : ℝ) ≤ (W1.card : ℝ) * (W1.card : ℝ) := by exact_mod_cast h
    have h'' := mul_le_mul hW1 hW1 (Nat.cast_nonneg _) (by linarith)
    nlinarith [h', h'']
  have hbig : 3 / 16 * η ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ pq ∈ W1.offDiag, (c pq : ℝ) := by
    have a : (S.card : ℝ) / 4 * (η * (S.card : ℝ)) ^ 2
        ≤ (W0.card : ℝ) * (η * (S.card : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have b : (S.card : ℝ) ^ 2 * 1 ≤ (S.card : ℝ) ^ 2 * (η ^ 2 * (S.card : ℝ)) :=
      mul_le_mul_of_nonneg_left hηn (sq_nonneg _)
    have e1 : (S.card : ℝ) / 4 * (η * (S.card : ℝ)) ^ 2
        = η ^ 2 * (S.card : ℝ) ^ 3 / 4 := by ring
    have e2 : (S.card : ℝ) ^ 2 * (η ^ 2 * (S.card : ℝ)) = η ^ 2 * (S.card : ℝ) ^ 3 := by ring
    linarith
  have hex : ∃ pq ∈ W1.offDiag, (1 / 3 : ℝ) * η ^ 2 * (S.card : ℝ) ≤ (c pq : ℝ) := by
    by_contra hcon
    have hpos : (0 : ℝ) < 3 / 16 * η ^ 2 * (S.card : ℝ) ^ 3 :=
      mul_pos (mul_pos (by norm_num) (pow_pos hη 2)) (pow_pos hn 3)
    have hne : W1.offDiag.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      rw [h, Finset.sum_empty] at hbig
      linarith
    have hlt : ∑ pq ∈ W1.offDiag, (c pq : ℝ)
        < ∑ _pq ∈ W1.offDiag, (1 / 3 : ℝ) * η ^ 2 * (S.card : ℝ) :=
      Finset.sum_lt_sum_of_nonempty hne fun pq hpq =>
        not_le.1 fun h => hcon ⟨pq, hpq, h⟩
    rw [Finset.sum_const, nsmul_eq_mul] at hlt
    have hle : (W1.offDiag.card : ℝ) * ((1 / 3 : ℝ) * η ^ 2 * (S.card : ℝ))
        ≤ (9 / 16 * (S.card : ℝ) ^ 2) * ((1 / 3 : ℝ) * η ^ 2 * (S.card : ℝ)) :=
      mul_le_mul_of_nonneg_right hoff
        (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hn.le)
    have e : (9 / 16 * (S.card : ℝ) ^ 2) * ((1 / 3 : ℝ) * η ^ 2 * (S.card : ℝ))
        = 3 / 16 * η ^ 2 * (S.card : ℝ) ^ 3 := by ring
    linarith
  obtain ⟨pq, hpq, h⟩ := hex
  obtain ⟨a, b, hne⟩ := Finset.mem_offDiag.1 hpq
  refine ⟨pq.1, a, pq.2, b, hne, ?_⟩
  rw [hc] at h
  exact h
