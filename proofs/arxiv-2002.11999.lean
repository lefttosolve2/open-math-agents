import OMAStatements.S_arxiv_2002_11999

open scoped BigOperators

private lemma sum_linear_eq {a b : ℕ} (hab : a ≤ b) :
    (∑ x ∈ Finset.range (a + 1), (a + b + 1 - 2 * x)) = (a + 1) * (b + 1) := by
  induction a generalizing b with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ]
    have ih1 := ih (b := b + 1) (by omega)
    have heq : (∑ x ∈ Finset.range (a + 1), (a + 1 + b + 1 - 2 * x)) =
        ∑ x ∈ Finset.range (a + 1), (a + (b + 1) + 1 - 2 * x) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      omega
    rw [heq, ih1]
    zify [show 2 * (a + 1) ≤ a + 1 + b + 1 by omega]
    ring

private def critFinset (a b : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.range (min a b + 1)).sigma fun x => Finset.range (a + b + 1 - 2 * x)).map
    ⟨fun p => (p.1, p.2, p.1), fun p₁ p₂ h => by
      rcases p₁ with ⟨x₁, y₁⟩
      rcases p₂ with ⟨x₂, y₂⟩
      simp only [Prod.mk.injEq] at h
      exact Sigma.ext h.1 (heq_of_eq h.2.1)⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_11999.main := by
  intro a b
  have hset : OMA.S_arxiv_2002_11999.criticalPoints a b = (critFinset a b : Set (ℕ × ℕ × ℕ)) := by
    ext ⟨x, y, z⟩
    simp only [OMA.S_arxiv_2002_11999.criticalPoints, Set.mem_ofPred_eq, Finset.mem_coe,
      critFinset, Finset.mem_map, Finset.mem_sigma, Finset.mem_range]
    constructor
    · rintro ⟨hxa, hzb, hsum, rfl⟩
      refine ⟨⟨x, y⟩, ⟨?_, ?_⟩, rfl⟩ <;> dsimp <;> omega
    · rintro ⟨⟨x', y'⟩, ⟨hx', hy'⟩, h⟩
      rcases Prod.mk.inj h with ⟨rfl, h2⟩
      rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      omega
  rw [hset, Set.ncard_coe_finset, critFinset, Finset.card_map, Finset.card_sigma]
  simp only [Finset.card_range]
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab]
    exact sum_linear_eq hab
  · rw [min_eq_right hba]
    have hcomm : (∑ x ∈ Finset.range (b + 1), (a + b + 1 - 2 * x)) =
        ∑ x ∈ Finset.range (b + 1), (b + a + 1 - 2 * x) := by
      refine Finset.sum_congr rfl fun x _ => by omega
    rw [hcomm, sum_linear_eq hba, mul_comm]
