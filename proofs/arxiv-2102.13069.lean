import OMAStatements.S_arxiv_2102_13069

open OMA.S_arxiv_2102_13069

private lemma pairCount_eq_sum {m n : ℕ} (κ : ℝ) (A : SignMatrix m n → Prop) [DecidablePred A] :
    (pairCount κ A : ℝ) =
      ∑ G : SignMatrix m n, if A G then (partitionCount κ G : ℝ) else 0 := by
  classical
  have hnat : pairCount κ A =
      ∑ G : SignMatrix m n, if A G then partitionCount κ G else 0 := by
    unfold pairCount partitionCount
    have hcard : (Finset.univ.filter
        (fun p : SignMatrix m n × SignVector n => A p.1 ∧ satisfies κ p.1 p.2)).card =
        ∑ G : SignMatrix m n,
          ((Finset.univ.filter (fun p : SignMatrix m n × SignVector n =>
            A p.1 ∧ satisfies κ p.1 p.2)).filter (fun p => p.1 = G)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext p
        simp
      · intro G₁ _ G₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro p h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    trans ∑ G : SignMatrix m n,
        ((Finset.univ.filter (fun p : SignMatrix m n × SignVector n =>
          A p.1 ∧ satisfies κ p.1 p.2)).filter (fun p => p.1 = G)).card
    · convert hcard using 1
      congr 1
      ext p
      simp
    refine Finset.sum_congr rfl fun G _ => ?_
    by_cases hA : A G
    · rw [if_pos hA]
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        rw [← hp.2]
        exact hp.1.2
      · intro p₁ hp₁ p₂ hp₂ h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        exact Prod.ext (hp₁.2.trans hp₂.2.symm) h2
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact ⟨(G, x), by simp [hA, hx], rfl⟩
    · rw [if_neg hA]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      intro hpG
      exact hA (hpG ▸ hp.1)
  rw [hnat, Nat.cast_sum]
  refine Finset.sum_congr rfl fun G _ => ?_
  split_ifs <;> simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2102_13069.main := by
  intro m n κ A _ _ _ _
  have h1 := pairCount_eq_sum (m := m) (n := n) κ A
  have h2 : (pairCount κ (fun _ : SignMatrix m n => True) : ℝ) =
      ∑ G : SignMatrix m n, (partitionCount κ G : ℝ) := by
    simpa using pairCount_eq_sum (m := m) (n := n) κ (fun _ : SignMatrix m n => True)
  have hcard_ne : (Fintype.card (SignMatrix m n) : ℝ) ≠ 0 := by
    have hpos : 0 < Fintype.card (SignMatrix m n) := Fintype.card_pos
    positivity
  unfold uniformMean
  rw [h1, h2, div_div_div_cancel_right₀ hcard_ne]
