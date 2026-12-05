import OMAStatements.S_arxiv_2611_18946
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_18946.main := by
  intro ι charge flow start n h i
  have key : (∑ k ∈ Finset.range n, flow i (start + k + 1)) =
      charge i start - charge i (start + n) := by
    have h1 : ∀ k ∈ Finset.range n, flow i (start + k + 1) =
        charge i (start + k) - charge i (start + (k + 1)) := by
      intro k hk
      have := h i k (Finset.mem_range.mp hk)
      rw [← add_assoc]
      linarith
    rw [Finset.sum_congr rfl h1]
    rw [Finset.sum_range_sub' (fun k => charge i (start + k))]
    simp
  refine ⟨key, fun hc => ?_⟩
  rw [key, hc]
  simp
