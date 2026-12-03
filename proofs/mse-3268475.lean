import OMAStatements.S_mse_3268475

theorem OMA.solution : type_of% @OMA.S_mse_3268475.main := by
  have key : ∀ (exponents : List ℕ) (n m : ℕ), OMA.S_mse_3268475.follows exponents n m →
      2 ^ exponents.sum * m = 3 ^ exponents.length * n + OMA.S_mse_3268475.correction exponents := by
    intro exponents
    induction exponents with
    | nil =>
      intro n m h
      simp only [OMA.S_mse_3268475.follows] at h
      simp [OMA.S_mse_3268475.correction, h]
    | cons e es ih =>
      intro n m h
      obtain ⟨n', hn', hf⟩ := h
      have := ih n' m hf
      simp only [List.sum_cons, List.length_cons, OMA.S_mse_3268475.correction]
      calc 2 ^ (e + es.sum) * m = 2 ^ e * (2 ^ es.sum * m) := by ring
        _ = 2 ^ e * (3 ^ es.length * n' + OMA.S_mse_3268475.correction es) := by rw [this]
        _ = 3 ^ es.length * (2 ^ e * n') + 2 ^ e * OMA.S_mse_3268475.correction es := by ring
        _ = _ := by rw [hn']; ring
  intro exponents n m h
  have h1 := key exponents n m h
  refine ⟨h1, ?_⟩
  rw [h1]
  simp [Nat.ModEq, Nat.add_mod]
