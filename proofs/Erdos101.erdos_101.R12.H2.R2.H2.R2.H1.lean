import OMAReductions.R_Erdos101_erdos_101_R12_H2_R2_H2_R2

-- Step Erdos101.erdos_101.R12.H2.R2.H2.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R12.H2.R2.H2.R2
-- Credit: @josusanmartin
-- Repeatedly delete a point of degree below the threshold; each deletion loses fewer than threshold quadruples and at most |A| + |B| deletions occur.

open EuclideanGeometry

lemma oma_prune (Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²)) (t c : ℝ) (ht : 0 ≤ t) : ∀ m : ℕ,
    ∀ (A' B' : Finset ℝ²) (Q' : Finset (ℝ² × ℝ² × ℝ² × ℝ²)), A'.card + B'.card ≤ m →
    (∀ q, q ∈ Q' ↔ q ∈ Q ∧ q.1 ∈ A' ∧ q.2.2.2 ∈ A' ∧ q.2.1 ∈ B' ∧ q.2.2.1 ∈ B') →
    c + t * ((A'.card + B'.card : ℕ) : ℝ) ≤ (Q'.card : ℝ) →
    ∃ (A'' B'' : Finset ℝ²) (Q'' : Finset (ℝ² × ℝ² × ℝ² × ℝ²)), A'' ⊆ A' ∧ B'' ⊆ B' ∧
      (∀ q, q ∈ Q'' ↔ q ∈ Q ∧ q.1 ∈ A'' ∧ q.2.2.2 ∈ A'' ∧ q.2.1 ∈ B'' ∧ q.2.2.1 ∈ B'') ∧
      c + t * ((A''.card + B''.card : ℕ) : ℝ) ≤ (Q''.card : ℝ) ∧
      ∀ p ∈ A'' ∪ B'', ∀ D : Finset (ℝ² × ℝ² × ℝ² × ℝ²),
        (∀ q ∈ Q'', (p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2) → q ∈ D) → t ≤ (D.card : ℝ) := by
  classical
  intro m
  induction m with
  | zero =>
    intro A' B' Q' hm hQ hc
    refine ⟨A', B', Q', subset_rfl, subset_rfl, hQ, hc, ?_⟩
    intro p hp
    have hA : A' = ∅ := Finset.card_eq_zero.mp (by omega)
    have hB : B' = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [hA, hB] at hp
  | succ m ih =>
    intro A' B' Q' hm hQ hc
    by_cases h : ∀ p ∈ A' ∪ B', ∀ D : Finset (ℝ² × ℝ² × ℝ² × ℝ²),
        (∀ q ∈ Q', (p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2) → q ∈ D) → t ≤ (D.card : ℝ)
    · exact ⟨A', B', Q', subset_rfl, subset_rfl, hQ, hc, h⟩
    push_neg at h
    obtain ⟨p, hp, D, hD, hDc⟩ := h
    set Q₁ := Q'.filter (fun q => ¬ (q.1 = p ∨ q.2.1 = p ∨ q.2.2.1 = p ∨ q.2.2.2 = p)) with hQ₁
    have hQ1 : ∀ q, q ∈ Q₁ ↔ q ∈ Q ∧ q.1 ∈ A'.erase p ∧ q.2.2.2 ∈ A'.erase p ∧
        q.2.1 ∈ B'.erase p ∧ q.2.2.1 ∈ B'.erase p := by
      intro q
      rw [hQ₁, Finset.mem_filter, hQ q]
      simp only [Finset.mem_erase]
      tauto
    have hsub : Q' ⊆ Q₁ ∪ D := by
      intro q hq
      by_cases hin : q.1 = p ∨ q.2.1 = p ∨ q.2.2.1 = p ∨ q.2.2.2 = p
      · apply Finset.mem_union_right
        apply hD q hq
        rcases hin with h1 | h1 | h1 | h1
        · exact Or.inl h1.symm
        · exact Or.inr (Or.inl h1.symm)
        · exact Or.inr (Or.inr (Or.inl h1.symm))
        · exact Or.inr (Or.inr (Or.inr h1.symm))
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, hin⟩)
    have hcard : (Q'.card : ℝ) ≤ Q₁.card + D.card := by
      have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      exact_mod_cast this
    have hsz : (A'.erase p).card + (B'.erase p).card + 1 ≤ A'.card + B'.card := by
      rcases Finset.mem_union.mp hp with hpA | hpB
      · have := Finset.card_erase_of_mem hpA
        have := Finset.card_erase_le (s := B') (a := p)
        have : 0 < A'.card := Finset.card_pos.mpr ⟨p, hpA⟩
        omega
      · have := Finset.card_erase_of_mem hpB
        have := Finset.card_erase_le (s := A') (a := p)
        have : 0 < B'.card := Finset.card_pos.mpr ⟨p, hpB⟩
        omega
    have hszR : (((A'.erase p).card + (B'.erase p).card : ℕ) : ℝ) + 1 ≤ ((A'.card + B'.card : ℕ) : ℝ) := by
      exact_mod_cast hsz
    obtain ⟨A'', B'', Q'', h1, h2, h3, h4, h5⟩ := ih (A'.erase p) (B'.erase p) Q₁ (by omega) hQ1
      (by nlinarith)
    exact ⟨A'', B'', Q'', h1.trans (Finset.erase_subset _ _), h2.trans (Finset.erase_subset _ _), h3, h4, h5⟩

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R12_H2_R2_H2_R2.H1 := by
  intro η hη _ A B Q _ hQ hQc
  have hn0 : (0 : ℝ) ≤ ((A.card + B.card : ℕ) : ℝ) := Nat.cast_nonneg _
  have ht : (0 : ℝ) ≤ (1 / 32 : ℝ) * η * ((A.card + B.card : ℕ) : ℝ) := by positivity
  obtain ⟨A', B', Q', hA, hB, hQ', hc, hdeg⟩ := oma_prune Q ((1 / 32 : ℝ) * η * ((A.card + B.card : ℕ) : ℝ))
    ((Q.card : ℝ) - (1 / 32 : ℝ) * η * ((A.card + B.card : ℕ) : ℝ) * ((A.card + B.card : ℕ) : ℝ)) ht (A.card + B.card) A B Q le_rfl (fun q => ⟨fun h => ⟨h, hQ q h⟩, fun h => h.1⟩)
    (by nlinarith)
  have hs : ((A'.card + B'.card : ℕ) : ℝ) ≤ ((A.card + B.card : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_le_add (Finset.card_le_card hA) (Finset.card_le_card hB)
  refine ⟨A', B', Q', hA, hB, fun q hq => ((hQ' q).mp hq).1, fun q hq => ((hQ' q).mp hq).2, ?_, ?_⟩
  · nlinarith
  · intro p hp
    apply hdeg p hp
    intro q hq hpq
    exact Finset.mem_filter.mpr ⟨hq, hpq⟩
