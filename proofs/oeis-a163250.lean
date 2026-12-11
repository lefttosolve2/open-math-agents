import OMAStatements.S_oeis_a163250

theorem OMA.solution : type_of% @OMA.S_oeis_a163250.main := by
  have h : ∀ n : ℕ, n^2 + 4*n + 8 ≤ Nat.fib (n+6) ∧ (n+1)^2 + 4*(n+1) + 8 ≤ Nat.fib (n+7) := by
    intro n
    induction n with
    | zero => exact ⟨by decide, by decide⟩
    | succ n ih => exact ⟨ih.2, by rw [show n+1+7 = n+6+2 by rfl, Nat.fib_add_two]; nlinarith [ih.1, ih.2]⟩
  rintro (_|_|_|m) hn
  simp only [OMA.S_oeis_a163250.a] at *
  rw [show m+3+6 = m+7+2 by rfl, Nat.fib_add_two]
  have h1 := h m
  have h2 := h (m+1)
  ring_nf at *
  omega