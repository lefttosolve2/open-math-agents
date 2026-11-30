import OMAStatements.S_mo_157988

theorem OMA.solution : type_of% @OMA.S_mo_157988.main := by
  have hsum : ∀ m : ℕ, ∑ i ∈ Finset.range m, ((i : ℝ) + 1 / 2) = (m : ℝ) ^ 2 / 2 := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  intro n hn a b
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hsplit :
      ∑ i ∈ Finset.range n, (a * (((i : ℝ) + 1 / 2) / n) + b) =
        (a / n) * (∑ i ∈ Finset.range n, ((i : ℝ) + 1 / 2)) + (n : ℝ) * b := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    ring
  rw [hsplit, hsum n]
  field_simp [hn_ne]
