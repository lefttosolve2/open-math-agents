import OMAStatements.S_oeis_a054272

lemma omaPrimeIntervalCard (a b : ℕ) (h : a ≤ b + 1) :
    ((Finset.Icc a b).filter Nat.Prime).card =
      Nat.primeCounting b - Nat.primeCounting' a := by
  rw [Nat.primeCounting_eq_primeCounting'_succ]
  change _ = Nat.count Nat.Prime (b + 1) - Nat.count Nat.Prime a
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  have hsub : (Finset.range a).filter Nat.Prime ⊆
      (Finset.range (b + 1)).filter Nat.Prime := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
    exact ⟨lt_of_lt_of_le hx.1 h, hx.2⟩
  rw [← Finset.card_sdiff_of_subset hsub]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_sdiff, Finset.mem_range]
  by_cases hp : Nat.Prime x <;> simp [hp] <;> omega

open OMA.S_oeis_a054272

theorem OMA.solution : type_of% @OMA.S_oeis_a054272.main := by
  intro n
  have hp : Nat.Prime (primeAt n) := Nat.prime_nth_prime _
  have hle : primeAt n ≤ primeAt n ^ 2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ hp.pos
  have hn : 0 < (n : ℕ) := n.pos
  have hcount : Nat.primeCounting' (primeAt n) = (n : ℕ) - 1 :=
    Nat.primeCounting'_nth_eq _
  rw [a054272, omaPrimeIntervalCard _ _ (by omega), hcount]
  omega