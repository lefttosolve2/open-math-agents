import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H1_R4

open scoped Classical

private lemma prune_core {α β : Type*} (R : α → β → Prop) [∀ p, DecidablePred (R p)]
    (t : ℝ) (ht : 0 ≤ t) :
    ∀ (k : ℕ) (S : Finset α) (A : Finset β), S.card = k →
      ∃ A' ⊆ A,
        (A.card : ℝ) ≤ (A'.card : ℝ) + t * (S.card : ℝ) ∧
        ∀ p ∈ S, (∃ L ∈ A', R p L) → t ≤ ((A'.filter (fun L => R p L)).card : ℝ) := by
  intro k
  induction k with
  | zero =>
    intro S A hS
    have hSe : S = ∅ := Finset.card_eq_zero.mp hS
    subst hSe
    exact ⟨A, Finset.Subset.rfl, by simp, fun p hp => by simp at hp⟩
  | succ k ih =>
    intro S A hS
    by_cases h : ∀ p ∈ S, (∃ L ∈ A, R p L) → t ≤ ((A.filter (fun L => R p L)).card : ℝ)
    · refine ⟨A, Finset.Subset.rfl, ?_, h⟩
      have hnn : 0 ≤ t * (S.card : ℝ) := mul_nonneg ht (Nat.cast_nonneg _)
      linarith
    · simp only [not_forall, not_le] at h
      obtain ⟨p, hpS, _, hlt⟩ := h
      let S₁ : Finset α := S.erase p
      let A₁ : Finset β := A.filter (fun L => ¬ R p L)
      have hS₁ : S₁.card = k := by
        have h1 : S₁.card + 1 = S.card := Finset.card_erase_add_one hpS
        omega
      obtain ⟨A', hA'sub, hA'card, hA'deg⟩ := ih S₁ A₁ hS₁
      refine ⟨A', hA'sub.trans (Finset.filter_subset _ A), ?_, ?_⟩
      · have hdisj : Disjoint (A.filter (fun L => R p L)) A₁ :=
          Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
        have hunion : A.filter (fun L => R p L) ∪ A₁ = A := by
          ext L
          simp only [A₁, Finset.mem_union, Finset.mem_filter]
          tauto
        have hsplit : (A.filter (fun L => R p L)).card + A₁.card = A.card := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion]
        have hsplitR : ((A.filter (fun L => R p L)).card : ℝ) + (A₁.card : ℝ) = (A.card : ℝ) := by
          exact_mod_cast hsplit
        have hScast : (S.card : ℝ) = (S₁.card : ℝ) + 1 := by
          have : S.card = S₁.card + 1 := by omega
          exact_mod_cast this
        rw [hScast]
        linarith
      · intro q hqS ⟨L, hLA', hRqL⟩
        have hqp : q ≠ p := by
          intro heq
          subst heq
          have hLA₁ : L ∈ A₁ := hA'sub hLA'
          exact (Finset.mem_filter.mp hLA₁).2 hRqL
        exact hA'deg q (Finset.mem_erase.mpr ⟨hqp, hqS⟩) ⟨L, hLA', hRqL⟩

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H1_R4.H1 := by
  intro δ hδ n S A
  exact prune_core (fun p L => p ∈ L) (δ * (n : ℝ)) (by positivity) S.card S A rfl
