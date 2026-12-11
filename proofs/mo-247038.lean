import OMAStatements.S_mo_247038

private theorem le_catalan (n : ℕ) : n ≤ catalan n := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [catalan_succ', Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => catalan i * catalan j), Finset.sum_range_succ]
      simp only [Nat.sub_self, catalan_zero, mul_one]
      have h := Finset.single_le_sum (f := fun i : ℕ => catalan i * catalan (n + 1 - i))
        (fun i _ => Nat.zero_le _) (a := 0) (Finset.mem_range.mpr (Nat.succ_pos n))
      simp only [catalan_zero, Nat.sub_zero, one_mul] at h
      simp only [Nat.succ_eq_add_one] at h ih ⊢
      omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_247038.main) := by
  intro h
  -- At c = -1 the orbit alternates between zero and -1.
  specialize h (-1)
  have orbit (n : ℕ) :
      (fun z : ℂ => z ^ 2 + (-1))^[n] 0 = 0 ∨
        (fun z : ℂ => z ^ 2 + (-1))^[n] 0 = -1 := by
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with hx | hx
      · right
        rw [hx]
        norm_num
      · left
        rw [hx]
        norm_num
  obtain ⟨M, hM⟩ := h.mpr (by
    refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    rcases orbit n with hn | hn <;> simp [hn])
  -- Bounded partial sums would bound their successive differences.
  let S (N : ℕ) : ℂ := ∑ n ∈ Finset.range N, (catalan n : ℂ) * (-1) ^ n
  have hS (N : ℕ) : ‖S N‖ ≤ M := hM (Set.mem_range_self N)
  obtain ⟨n, hn⟩ := exists_nat_gt (M + M)
  have hdiff : S (n + 1) - S n = (catalan n : ℂ) * (-1) ^ n := by
    simp only [S, Finset.sum_range_succ, add_sub_cancel_left]
  have hterm : ‖S (n + 1) - S n‖ = (catalan n : ℝ) := by
    simp [hdiff, norm_pow]
  have hcast : (n : ℝ) ≤ (catalan n : ℝ) := by exact_mod_cast le_catalan n
  have hb := (norm_sub_le (S (n + 1)) (S n)).trans (add_le_add (hS _) (hS _))
  rw [hterm] at hb
  exact (not_le_of_gt hn) (hcast.trans hb)
