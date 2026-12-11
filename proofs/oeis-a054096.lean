import OMAStatements.S_oeis_a054096

-- The original proof in PR 24335 uses cancellation along diagonals.
-- Here the same cancellation gives one row-sum formula valid from row zero.
open OMA.S_oeis_a054096 Finset

private def row (n : ℕ) : ℤ := ∑ j ∈ range (n + 1), T n j

private lemma left (n : ℕ) : T n 0 = 1 := by rw [T]

private lemma first (n : ℕ) : T (n + 1) 1 = row n := by rw [T, row]

private lemma step (n i : ℕ) (hi : i < n) :
    T (n + 1) (i + 2) = T (n + 1) (i + 1) - (-1) ^ (i + 2) * row (n - (i + 1)) := by
  rw [T, if_pos (by omega), Nat.succ_sub_succ_eq_sub, row]

private lemma cancel (n i : ℕ) (hi : i < n) :
    T (n + 1) (i + 2) = row n - T n (i + 1) := by
  cases n with
  | zero => omega
  | succ n =>
    induction i with
    | zero => rw [step _ _ hi, first, first, Nat.add_sub_cancel]; norm_num
    | succ i ih =>
      rw [step _ _ hi, ih (by omega), step n i (by omega),
        Nat.succ_sub_succ_eq_sub, pow_succ (-1 : ℤ) (i + 2)]
      ring

private lemma row_succ (n : ℕ) : row (n + 1) = n * row n + 2 := by
  have prev : row n = (∑ i ∈ range n, T n (i + 1)) + 1 := by
    rw [row, sum_range_succ', left]
  have shifted : (∑ i ∈ range n, T (n + 1) (i + 2)) =
      ∑ i ∈ range n, (row n - T n (i + 1)) :=
    sum_congr rfl fun i hi => cancel n i (mem_range.mp hi)
  conv_lhs => unfold row
  rw [sum_range_succ', sum_range_succ', shifted, sum_sub_distrib, sum_const,
    card_range, nsmul_eq_mul, first, left]
  linarith

private lemma differences (n : ℕ) : A006183 (n + 1) = row (n + 1) - row n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [A006183, row_succ, show row 0 = 1 by simp [row, left]]
  | one => norm_num [A006183, row_succ, show row 0 = 1 by simp [row, left]]
  | more n ih ih' =>
    rw [A006183, ih', ih, row_succ (n + 2), row_succ (n + 1), row_succ n]
    push_cast
    ring

theorem OMA.solution : type_of% @OMA.S_oeis_a054096.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  change T (m + 2) 2 = A006183 (m + 1)
  rw [differences, cancel (m + 1) 0 (by omega), first]
