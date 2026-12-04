import OMAStatements.S_oeis_a363657

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem no_nat_below_one (k : ℕ) (hk : 0 < k) (hk1 : k < 1) : False := by
  omega

theorem refute_at_one (g : ℕ → ℤ)
    (h : ∀ m : ℕ, (0 < m ∧ ∀ k, 0 < k → k < m → g m < g k) →
      ∃ k : ℕ, 0 < k ∧ k < m ∧ |g m| ≤ |g k|) : False := by
  have h1 := h 1 (And.intro Nat.one_pos
    (fun k hk hk1 => False.elim (no_nat_below_one k hk hk1)))
  obtain ⟨k, hk, hk1, _⟩ := h1
  exact no_nat_below_one k hk hk1

theorem OMA.solution : type_of% @OMA.S_oeis_a363657.main := by
  intro h
  exact refute_at_one OMA.S_oeis_a363657.f h
