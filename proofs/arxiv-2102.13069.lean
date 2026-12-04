import OMAStatements.S_arxiv_2102_13069
import Mathlib

open OMA.S_arxiv_2102_13069

/-- The number of satisfying pairs whose matrix lies in `A` is the sum over matrices in `A`
of the number of satisfying vectors. -/
theorem OMA.pairCount_eq_sum {m n : ℕ} (κ : ℝ) (A : SignMatrix m n → Prop) [DecidablePred A] :
    (pairCount κ A : ℝ) = ∑ G, if A G then (partitionCount κ G : ℝ) else 0 := by
  classical
  unfold pairCount partitionCount
  rw [Finset.card_filter]
  push_cast
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun G _ => ?_
  by_cases h : A G
  · simp [h]
  · simp [h]

theorem OMA.solution : type_of% @OMA.S_arxiv_2102_13069.main := by
  intro m n κ A _ _ _ _
  have hN : (Fintype.card (SignMatrix m n) : ℝ) ≠ 0 := by
    have h : 0 < Fintype.card (SignMatrix m n) := Fintype.card_pos
    positivity
  rw [OMA.pairCount_eq_sum κ A, OMA.pairCount_eq_sum κ (fun _ : SignMatrix m n => True)]
  unfold uniformMean
  rw [div_div_div_cancel_right₀ hN]
  simp
