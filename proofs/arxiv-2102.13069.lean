import OMAStatements.S_arxiv_2102_13069

namespace OMA.S_arxiv_2102_13069

private lemma pairCount_eq_sum {m n : ℕ} (κ : ℝ) (A : SignMatrix m n → Prop) [DecidablePred A] :
    (pairCount κ A : ℝ) =
      ∑ G : SignMatrix m n, if A G then (partitionCount κ G : ℝ) else 0 := by
  classical
  have hnat : pairCount κ A =
      ∑ G : SignMatrix m n, if A G then partitionCount κ G else 0 := by
    unfold pairCount partitionCount
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun G _ => ?_
    by_cases hA : A G
    · rw [if_pos hA, Finset.card_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hS : satisfies κ G x <;> simp [hA, hS]
    · rw [if_neg hA]
      refine Finset.sum_eq_zero fun x _ => ?_
      simp [hA]
  rw [hnat, Nat.cast_sum]
  refine Finset.sum_congr rfl fun G _ => ?_
  split_ifs <;> simp

end OMA.S_arxiv_2102_13069

open OMA.S_arxiv_2102_13069 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2102_13069.main := by
  intro m n κ A _ _ _ _
  unfold uniformMean
  have hcard : (Fintype.card (SignMatrix m n) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [div_div_div_cancel_right₀ hcard, pairCount_eq_sum κ A]
  have htrue := pairCount_eq_sum κ (fun _ : SignMatrix m n => True)
  simp only [ite_true] at htrue
  rw [htrue]
