import OMAStatements.S_oeis_a086845

open OMA.S_oeis_a086845 Finset

lemma oma_be (m : ℕ) : A087808 (2 * m) = 2 * A087808 m := by
  rcases m with _ | k
  · simp [A087808]
  · rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, A087808, if_pos (by omega)]
    congr 2; omega

lemma oma_bo (m : ℕ) : A087808 (2 * m + 1) = A087808 m + 1 := by
  rw [A087808, if_neg (by omega)]; congr 2; omega

lemma oma_S (n : ℕ) : ∑ k ∈ range n, A087808 k =
    2 * ∑ k ∈ range ((n + 1) / 2), A087808 k + ∑ k ∈ range (n / 2), A087808 k + n / 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  match n with
  | 0 | 1 => simp [A087808]
  | m + 2 =>
    rw [sum_range_succ, sum_range_succ, ih m (by omega),
      show (m + 2 + 1) / 2 = (m + 1) / 2 + 1 by omega, show (m + 2) / 2 = m / 2 + 1 by omega,
      sum_range_succ, sum_range_succ]
    obtain ⟨t, rfl | rfl⟩ := m.even_or_odd'
    · rw [show (2 * t + 1) / 2 = t by omega, show 2 * t / 2 = t by omega, oma_be, oma_bo]; ring
    · rw [show (2 * t + 1 + 1) / 2 = t + 1 by omega, show (2 * t + 1) / 2 = t by omega,
        show 2 * t + 1 + 1 = 2 * (t + 1) by ring, oma_be, oma_bo]; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a086845.main := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  match n with
  | 1 => simp [a, A087808]
  | m + 2 =>
    rw [a, ih _ (by omega) (by omega), ih ((m + 3) / 2) (by omega) (by omega), oma_S (m + 2),
      show (m + 2 + 1) / 2 = (m + 3) / 2 by omega]
    ring
