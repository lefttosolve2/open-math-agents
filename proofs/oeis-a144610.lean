import OMAStatements.S_oeis_a144610

open OMA.S_oeis_a144610

private theorem position_bounds (s : ℝ) (hs : 0 ≤ s) (m : ℕ) :
    let p := pos s m
    1 ≤ p.1 ∧ p.1 + p.2 = m + 1 ∧ (p.2 : ℝ) ≤ s * p.1 ∧
      ∀ k : ℕ, k < p.1 → s * k < ((p.2 + 1 : ℕ) : ℝ) := by
  induction m with
  | zero =>
    simp only [pos, Nat.cast_zero, Nat.cast_one, mul_one, Nat.add_zero]
    refine ⟨le_rfl, trivial, hs, ?_⟩
    intro k hk
    have : k = 0 := by omega
    simp [this]
  | succ m ih =>
    obtain ⟨hx, hsum, hy, hprev⟩ := ih
    simp only [pos]
    split
    next hup =>
      refine ⟨hx, by omega, hup, ?_⟩
      intro k hk
      exact (hprev k hk).trans (by exact_mod_cast Nat.lt_succ_self ((pos s m).2 + 1))
    next hright =>
      refine ⟨by omega, by omega, hy.trans ?_, ?_⟩
      · exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ (pos s m).1) hs
      · intro k hk
        by_cases h : k < (pos s m).1
        · exact hprev k h
        · have heq : k = (pos s m).1 := by omega
          rw [heq]
          exact lt_of_not_ge hright

theorem OMA.solution : type_of% @OMA.S_oeis_a144610.main := by
  intro n hn
  cases n with
  | zero => omega
  | succ m =>
    let s := Real.exp 1
    have hs : 0 ≤ s := (Real.exp_pos 1).le
    obtain ⟨hx, hsum, hy, hprev⟩ := position_bounds s hs m
    change sturm s (m + 1) = cut (m + 1)
    rw [sturm]
    unfold cut
    split
    next hup =>
      symm
      apply if_neg
      rintro ⟨k, -, hk⟩
      change m + 1 = k + ⌊(k : ℝ) * s⌋₊ at hk
      by_cases h : k < (pos s m).1
      · have hf : ⌊s * (k : ℝ)⌋₊ < (pos s m).2 + 1 :=
          (Nat.floor_lt (mul_nonneg hs (Nat.cast_nonneg k))).2 (hprev k h)
        rw [mul_comm] at hf
        omega
      · have hmul : s * (pos s m).1 ≤ s * (k : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_of_not_gt h) hs
        have hf : (pos s m).2 + 1 ≤ ⌊s * (k : ℝ)⌋₊ :=
          Nat.le_floor (hup.trans hmul)
        rw [mul_comm] at hf
        omega
    next hright =>
      symm
      apply if_pos
      refine ⟨(pos s m).1, hx, ?_⟩
      change m + 1 = (pos s m).1 + ⌊((pos s m).1 : ℝ) * s⌋₊
      rw [mul_comm, (Nat.floor_eq_iff (mul_nonneg hs (Nat.cast_nonneg _))).2
        ⟨hy, by exact_mod_cast lt_of_not_ge hright⟩]
      exact hsum.symm
