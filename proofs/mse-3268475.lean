import OMAStatements.S_mse_3268475

theorem OMA.solution : type_of% @OMA.S_mse_3268475.main := by
  intro exponents n m h
  have heq : ∀ (exps : List ℕ) (n : ℕ), OMA.S_mse_3268475.follows exps n m →
      2 ^ exps.sum * m = 3 ^ exps.length * n + OMA.S_mse_3268475.correction exps := by
    intro exps
    induction exps with
    | nil =>
      intro n hn
      simp [OMA.S_mse_3268475.follows, OMA.S_mse_3268475.correction] at hn ⊢
      omega
    | cons e es ih =>
      intro n hn
      rcases hn with ⟨n', hn', hrec⟩
      have hih := ih n' hrec
      simp only [List.sum_cons, List.length_cons, OMA.S_mse_3268475.correction, pow_add, pow_succ]
      calc 2 ^ e * 2 ^ es.sum * m
          = 2 ^ e * (2 ^ es.sum * m) := by ring
        _ = 2 ^ e * (3 ^ es.length * n' + OMA.S_mse_3268475.correction es) := by rw [hih]
        _ = 3 ^ es.length * (2 ^ e * n') + 2 ^ e * OMA.S_mse_3268475.correction es := by ring
        _ = 3 ^ es.length * (3 * n + 1) + 2 ^ e * OMA.S_mse_3268475.correction es := by rw [hn']
        _ = 3 ^ es.length * 3 * n + (3 ^ es.length + 2 ^ e * OMA.S_mse_3268475.correction es) := by ring
  have h1 := heq exponents n h
  refine ⟨h1, ?_⟩
  rw [h1, Nat.ModEq]
  simp [Nat.add_mod]
