import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R3

-- Step Erdos101.erdos_101.R1.H1.R3.H2.R3.H2: hypothesis H2 of reduction Erdos101.erdos_101.R1.H1.R3.H2.R3
-- Credit: @davidtorcivia
-- Double count rich pairs (p, r), discard the three excluded r, and take the best remaining r.

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R3.H2 := by
  classical
  intro η hη S W hW hWS q1 q2 q3 h1 h2 h3 hdeg
  let L4 : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) :=
    EuclideanGeometry.linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2)))
  let G : EuclideanSpace ℝ (Fin 2) → ℕ :=
    fun r => (W.filter (fun p => p ≠ r ∧ line[ℝ, r, p] ∈ L4)).card
  have hswap : ∑ p ∈ W, (S.filter (fun r => r ≠ p ∧ line[ℝ, p, r] ∈ L4)).card = ∑ r ∈ S, G r := by
    show _ = ∑ r ∈ S, (W.filter (fun p => p ≠ r ∧ line[ℝ, r, p] ∈ L4)).card
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun p _ => ?_))
    have e : line[ℝ, p, r] = line[ℝ, r, p] := by rw [Set.pair_comm]
    rw [e]
    by_cases h : r = p
    · subst h
      simp
    · have h' : p ≠ r := fun hh => h hh.symm
      simp [h, h']
  let S' := S.filter (fun r => r ≠ q1 ∧ r ≠ q2 ∧ r ≠ q3)
  have hsplit : ∑ r ∈ S, G r ≤ ∑ r ∈ S', G r + 3 * W.card := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun r => r ≠ q1 ∧ r ≠ q2 ∧ r ≠ q3) G]
    refine Nat.add_le_add_left ?_ _
    have hsub : S.filter (fun r => ¬ (r ≠ q1 ∧ r ≠ q2 ∧ r ≠ q3)) ⊆ ({q1, q2, q3} : Finset _) := by
      intro r hr
      have := (Finset.mem_filter.mp hr).2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hc
      push Not at hc
      exact this ⟨hc.1, hc.2.1, hc.2.2⟩
    have hc3 : (S.filter (fun r => ¬ (r ≠ q1 ∧ r ≠ q2 ∧ r ≠ q3))).card ≤ 3 :=
      (Finset.card_le_card hsub).trans Finset.card_le_three
    have := Finset.sum_le_card_nsmul (S.filter (fun r => ¬ (r ≠ q1 ∧ r ≠ q2 ∧ r ≠ q3))) G W.card
      (fun r _ => Finset.card_filter_le _ _)
    rw [smul_eq_mul] at this
    exact this.trans (Nat.mul_le_mul_right _ hc3)
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hW
  have hne : S'.Nonempty := ⟨w, Finset.mem_filter.mpr ⟨hWS hw,
    fun h => h1 (h ▸ hw), fun h => h2 (h ▸ hw), fun h => h3 (h ▸ hw)⟩⟩
  obtain ⟨q4, hq4, hmax⟩ := Finset.exists_max_image S' G hne
  have hS' : ∑ r ∈ S', G r ≤ G q4 * S.card := by
    have := Finset.sum_le_card_nsmul S' G (G q4) hmax
    rw [smul_eq_mul] at this
    calc ∑ r ∈ S', G r ≤ S'.card * G q4 := this
      _ ≤ S.card * G q4 := Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.filter_subset _ _))
      _ = G q4 * S.card := mul_comm _ _
  have hq4' := Finset.mem_filter.mp hq4
  refine ⟨q4, hq4'.1, hq4'.2.1, hq4'.2.2.1, hq4'.2.2.2, ?_⟩
  have hlow : (W.card : ℝ) * (3 * η * (S.card : ℝ)) ≤
      ∑ p ∈ W, ((S.filter (fun r => r ≠ p ∧ line[ℝ, p, r] ∈ L4)).card : ℝ) := by
    have := Finset.card_nsmul_le_sum W
      (fun p => ((S.filter (fun r => r ≠ p ∧ line[ℝ, p, r] ∈ L4)).card : ℝ)) (3 * η * (S.card : ℝ)) hdeg
    rwa [nsmul_eq_mul] at this
  have hcast : ∑ p ∈ W, ((S.filter (fun r => r ≠ p ∧ line[ℝ, p, r] ∈ L4)).card : ℝ) ≤
      (G q4 : ℝ) * (S.card : ℝ) + 3 * (W.card : ℝ) := by
    have : ∑ p ∈ W, (S.filter (fun r => r ≠ p ∧ line[ℝ, p, r] ∈ L4)).card ≤ G q4 * S.card + 3 * W.card := by
      rw [hswap]
      exact hsplit.trans (Nat.add_le_add_right hS' _)
    exact_mod_cast this
  have hfin : (3 * η * (S.card : ℝ) - 3) * (W.card : ℝ) ≤ (G q4 : ℝ) * (S.card : ℝ) := by
    linarith
  exact hfin
