import OMAStatements.S_mo_254912

open OMA.S_mo_254912

private theorem binaryProduct (a b : Fin 2) :
    a.val * b.val = if a = 1 ∧ b = 1 then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> decide

private theorem normal_iff_counts {n : ℕ} (g : Graph n) :
    adjacency g * (adjacency g).transpose = (adjacency g).transpose * adjacency g ↔
      sameNeighborhoodCounts g := by
  rw [← Matrix.ext_iff]
  unfold sameNeighborhoodCounts
  simp only [Matrix.mul_apply, Matrix.transpose_apply, adjacency, Matrix.of_apply,
    binaryProduct, Finset.card_eq_sum_ones, Finset.sum_filter]

theorem OMA.solution : type_of% @OMA.S_mo_254912.main := by
  intro n
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_bij (fun g _ => pack n g)
  · simp
  · intro g _ h _ hgh
    exact (pack n).injective hgh
  · intro k _
    exact ⟨(pack n).symm k, Finset.mem_univ _, (pack n).apply_symm_apply k⟩
  · intro g _
    unfold contribution
    simp only [Equiv.symm_apply_apply, normal_iff_counts]
