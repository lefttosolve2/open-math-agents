import OMAStatements.S_mo_271626

-- The two odd coordinates in each block of four share a value.
private noncomputable def blockValue : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n + 2 => if n % 2 = 0 then blockValue (n / 2) else blockValue (n / 4)
termination_by n => n
decreasing_by all_goals omega

private lemma blockValue_even (k : ℕ) : blockValue (2 * k + 2) = blockValue k := by
  rw [blockValue, if_pos (by omega), show 2 * k / 2 = k by omega]

private lemma blockValue_odd (k : ℕ) : blockValue (2 * k + 3) = blockValue (k / 2) := by
  rw [show 2 * k + 3 = (2 * k + 1) + 2 by omega, blockValue,
    if_neg (by omega), show (2 * k + 1) / 4 = k / 2 by omega]

private lemma blockValue_bounds (n : ℕ) : 0 ≤ blockValue n ∧ blockValue n ≤ 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [blockValue]
    | 1 => simp [blockValue]
    | n + 2 =>
      rw [blockValue]
      split
      · exact ih (n / 2) (by omega)
      · exact ih (n / 4) (by omega)

private noncomputable def counterexample (n : ℕ) : ℝ :=
  if n % 2 = 1 then blockValue ((n - 1) / 4) else 1 - blockValue ((n - 1) / 4)

private lemma counterexample_odd {n i : ℕ} (hn : n % 2 = 1) (hi : (n - 1) / 4 = i) :
    counterexample n = blockValue i := by
  rw [counterexample, if_pos hn, hi]

private lemma counterexample_feasible : OMA.S_mo_271626.Feasible counterexample := by
  have odd (k : ℕ) : counterexample (2 * k + 1) = blockValue (k / 2) :=
    counterexample_odd (by omega) (by omega)
  have middle (k : ℕ) : counterexample (4 * k + 5) = counterexample (4 * k + 7) := by
    calc
      counterexample (4 * k + 5) = blockValue (k + 1) :=
        counterexample_odd (by omega) (by omega)
      _ = counterexample (4 * k + 7) :=
        (counterexample_odd (by omega) (by omega)).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    unfold counterexample
    split
    · exact (blockValue_bounds _).1
    · exact sub_nonneg.mpr (blockValue_bounds _).2
  · intro k
    have even : counterexample (2 * k + 2) = 1 - blockValue (k / 2) := by
      rw [counterexample, if_neg (by omega), show (2 * k + 2 - 1) / 4 = k / 2 by omega]
    rw [odd k, even]
    ring
  · norm_num [counterexample, blockValue]
  · norm_num [counterexample, blockValue]
  · intro k
    rw [middle k, sub_add_cancel,
      counterexample_odd (n := 4 * k + 3) (i := k) (by omega) (by omega),
      counterexample_odd (n := 8 * k + 11) (i := 2 * k + 2) (by omega) (by omega),
      blockValue_even, sub_self]
  · intro k
    rw [middle k, add_sub_cancel_right, odd k,
      counterexample_odd (n := 8 * k + 15) (i := 2 * k + 3) (by omega) (by omega),
      blockValue_odd, sub_self]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_271626.main) := by
  intro h
  have bound := h counterexample counterexample_feasible
  norm_num [counterexample, blockValue] at bound
