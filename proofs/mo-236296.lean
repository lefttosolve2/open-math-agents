import OMAStatements.S_mo_236296

theorem OMA.solution : type_of% @OMA.S_mo_236296.main := by
  intro x y α C h0 hx hr N
  have h : ∀ n : ℕ, x n + 2 * α * (∑ k ∈ Finset.range n, y k) = (n : ℝ) * C := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      have hn := hr n
      nlinarith
  exact ⟨h N, by linarith [hx N, h N]⟩