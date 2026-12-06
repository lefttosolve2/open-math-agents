import OMAStatements.S_arxiv_2102_13069
import Mathlib

namespace OMA.P_arxiv_2102_13069

open OMA.S_arxiv_2102_13069

theorem pair_eq {m n : ℕ} (κ : ℝ) (A : SignMatrix m n → Prop) [DecidablePred A] :
    (pairCount κ A : ℝ) = ∑ G, if A G then (partitionCount κ G : ℝ) else 0 := by
  classical
  unfold pairCount partitionCount
  rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
  push_cast
  refine Finset.sum_congr rfl (fun G _ => ?_)
  rw [Finset.card_filter]
  push_cast
  by_cases h : A G <;> simp [h]

theorem solution_main : type_of% @OMA.S_arxiv_2102_13069.main := by
  intro m n κ A _ _ _ _
  rw [pair_eq κ A, pair_eq κ (fun _ : SignMatrix m n => True)]
  unfold uniformMean
  have hc : (Fintype.card (SignMatrix m n) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [div_div_div_cancel_right₀ hc]
  simp

end OMA.P_arxiv_2102_13069

theorem OMA.solution : type_of% @OMA.S_arxiv_2102_13069.main :=
  OMA.P_arxiv_2102_13069.solution_main
