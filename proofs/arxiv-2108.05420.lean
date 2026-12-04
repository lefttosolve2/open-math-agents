import OMAStatements.S_arxiv_2108_05420
import Mathlib

/-!
The step errors telescope to `E k - E 0`; the triangle inequality bounds the absolute value of
the sum by the sum of absolute values; and each absolute step error is at most the maximum of
the `k` of them.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2108_05420.main := by
  intro E k hk
  have h1 : ∑ i ∈ Finset.range k, OMA.S_arxiv_2108_05420.stepError E i = E k - E 0 :=
    Finset.sum_range_sub E k
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]
    ring
  · rw [← h1]
    exact Finset.abs_sum_le_sum_abs _ _
  · have hle : ∀ i ∈ Finset.range k, |OMA.S_arxiv_2108_05420.stepError E i|
        ≤ OMA.S_arxiv_2108_05420.maxStepError E k hk := by
      intro i hi
      exact Finset.le_max'
        ((Finset.range k).image (fun i ↦ |OMA.S_arxiv_2108_05420.stepError E i|)) _
        (Finset.mem_image_of_mem (fun i ↦ |OMA.S_arxiv_2108_05420.stepError E i|) hi)
    calc ∑ i ∈ Finset.range k, |OMA.S_arxiv_2108_05420.stepError E i|
        ≤ ∑ _i ∈ Finset.range k, OMA.S_arxiv_2108_05420.maxStepError E k hk :=
          Finset.sum_le_sum hle
      _ = (k : ℝ) * OMA.S_arxiv_2108_05420.maxStepError E k hk := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
