import OMAStatements.S_oeis_a254074

theorem OMA.solution : type_of% @OMA.S_oeis_a254074.main := by
  intro n h h5
  have hn : n ≠ 0 := by
    rintro rfl
    simpa [Nat.digits_zero] using h.1.1
  have hd : n % 10 ∈ Nat.digits 10 n := by
    rw [Nat.digits_eq_cons_digits_div (by decide) hn]
    simp
  have := (h.1.2.2 _ hd).1
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, n = 5 + 10 * q := ⟨n / 10, by omega⟩
  have hsq : (5 + 10 * q) ^ 2 = 5 + 10 * (2 + 10 * (q ^ 2 + q)) := by ring
  have hm : 2 ∈ Nat.digits 10 ((5 + 10 * q) ^ 2) := by
    rw [hsq, Nat.digits_add 10 (by decide) 5 _ (by decide) (by simp),
      Nat.digits_add 10 (by decide) 2 _ (by decide) (by simp)]
    simp
  have := (h.2.2.2 _ hm).1
  omega
