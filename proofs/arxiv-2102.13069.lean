import OMAStatements.S_arxiv_2102_13069

open scoped BigOperators
open OMA.S_arxiv_2102_13069

lemma OMA.perceptronPairCount_eq_sum {m n : ℕ} (κ : ℝ)
    (A : SignMatrix m n → Prop) [DecidablePred A] :
    (pairCount κ A : ℝ) = ∑ G, if A G then (partitionCount κ G : ℝ) else 0 := by
  classical
  unfold pairCount
  rw [Finset.natCast_card_filter, ← Finset.univ_product_univ, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro G _
  by_cases h : A G <;> simp [h, partitionCount]

theorem OMA.solution : type_of% @OMA.S_arxiv_2102_13069.main := by
  intro m n κ A _ _ _ _
  rw [OMA.perceptronPairCount_eq_sum κ A,
    OMA.perceptronPairCount_eq_sum κ (fun _ : SignMatrix m n => True)]
  simp only [if_true, uniformMean]
  have matrixCountPos : 0 < Fintype.card (SignMatrix m n) :=
    Fintype.card_pos_iff.mpr ⟨fun _ _ => false⟩
  have matrixCountNe : (Fintype.card (SignMatrix m n) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt matrixCountPos)
  exact (div_div_div_cancel_right₀ matrixCountNe _ _).symm
