import OMAStatements.S_arxiv_2108_05420

open Finset OMA.S_arxiv_2108_05420

theorem OMA.solution : type_of% @OMA.S_arxiv_2108_05420.main := by
  intro E k hk
  have htel (n : ℕ) : E n = E 0 + ∑ i ∈ range n, stepError E i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ← add_assoc, ← ih, stepError]
      ring
  refine ⟨htel k, ?_, ?_⟩
  · have he : E k - E 0 = ∑ i ∈ range k, stepError E i := by linarith [htel k]
    rw [he]
    exact abs_sum_le_sum_abs _ _
  · calc
      _ ≤ ∑ _i ∈ range k, maxStepError E k hk := by
        apply sum_le_sum
        intro i hi
        unfold maxStepError
        exact le_max' _ _ (mem_image_of_mem (fun i => |stepError E i|) hi)
      _ = _ := by simp [nsmul_eq_mul]
