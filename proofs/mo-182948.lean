import OMAStatements.S_mo_182948

private lemma const_of_no_change (n : ℕ) (f : ℕ → Bool)
    (h : ∀ k < n, f k = f (k + 1)) : ∀ i ≤ n, f i = f 0 := by
  intro i hi
  induction i with
  | zero => rfl
  | succ m ih =>
    have hm : m < n := by omega
    rw [← h m hm]
    exact ih (by omega)

theorem OMA.solution : type_of% @OMA.S_mo_182948.main := by
  intro n f ht hf
  by_contra h
  push_neg at h
  have hconst := const_of_no_change n f h
  obtain ⟨i, hi, hti⟩ := ht
  obtain ⟨j, hj, hfj⟩ := hf
  rw [hconst i hi] at hti
  rw [hconst j hj] at hfj
  rw [hti] at hfj
  exact Bool.noConfusion hfj
