import OMAStatements.S_arxiv_2108_05420
import Mathlib

open OMA.S_arxiv_2108_05420 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2108_05420.main := by
  intro E k hk
  have tel : ∑ i ∈ Finset.range k, stepError E i = E k - E 0 := by
    unfold stepError
    exact Finset.sum_range_sub E k
  refine ⟨by linarith, ?_, ?_⟩
  · rw [← tel]
    exact Finset.abs_sum_le_sum_abs _ _
  · have hle : ∀ i ∈ Finset.range k, |stepError E i| ≤ maxStepError E k hk := by
      intro i hi
      unfold maxStepError
      exact Finset.le_max' _ _ (Finset.mem_image_of_mem (fun i ↦ |stepError E i|) hi)
    have := Finset.sum_le_sum hle
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using this
