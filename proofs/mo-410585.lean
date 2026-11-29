import OMAStatements.S_mo_410585

-- Problem: mo-410585
-- Credit: @zimmmo
-- The sum of 1, 2, ..., n is n (n + 1) / 2, by induction; the rest is ring arithmetic.

theorem OMA.solution : type_of% @OMA.S_mo_410585.main := by
  intro n
  have h : ∑ k ∈ Finset.range n, ((k : ℚ) + 1) = (n : ℚ) * (n + 1) / 2 := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  rw [h]
  ring
