import OMAStatements.S_mo_247038

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_247038.main) := by
  intro hmain
  have hiff := hmain (-1)
  have horbit : ∀ n : ℕ, (fun z : ℂ => z ^ 2 + (-1))^[n] 0 = if n % 2 = 0 then 0 else -1 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      by_cases hk : k % 2 = 0
      · have hk1 : (k + 1) % 2 ≠ 0 := by omega
        rw [if_pos hk, if_neg hk1]
        norm_num
      · have hk1 : (k + 1) % 2 = 0 := by omega
        rw [if_neg hk, if_pos hk1]
        norm_num
  have hbdd : BddAbove (Set.range fun n : ℕ => ‖(fun z : ℂ => z ^ 2 + (-1))^[n] 0‖) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [horbit n]
    split_ifs
    · rw [norm_zero]
      exact zero_le_one
    · rw [norm_neg, norm_one]
  obtain ⟨M, hM⟩ := hiff.mpr hbdd
  have hcat_ge : ∀ n : ℕ, n ≤ catalan n := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      cases k with
      | zero => rw [catalan_one]
      | succ m =>
        have hstep : catalan (m + 1) + catalan (m + 1) ≤ catalan (m + 2) := by
          rw [catalan_succ (m + 1)]
          have hne : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) := by
            intro h
            have hv := congr_arg Fin.val h
            simp only [Fin.val_zero, Fin.val_last] at hv
            omega
          have hsub : ({0, Fin.last (m + 1)} : Finset (Fin (m + 2))) ⊆ Finset.univ :=
            Finset.subset_univ _
          have hsum := Finset.sum_le_sum_of_subset (f := fun i : Fin (m + 2) =>
            catalan i.val * catalan (m + 1 - i.val)) hsub
          rw [Finset.sum_pair hne] at hsum
          simpa only [Fin.val_zero, Fin.val_last, Nat.sub_zero, Nat.sub_self, catalan_zero,
            one_mul, mul_one] using hsum
        change catalan (m + 1) + catalan (m + 1) ≤ catalan (m + 1 + 1) at hstep
        omega
  obtain ⟨N, hN⟩ := exists_nat_gt (M + M)
  let S : ℕ → ℂ := fun k => ∑ n ∈ Finset.range k, (catalan n : ℂ) * (-1 : ℂ) ^ n
  have hSN : ‖S N‖ ≤ M := hM ⟨N, rfl⟩
  have hSN1 : ‖S (N + 1)‖ ≤ M := hM ⟨N + 1, rfl⟩
  have hdiff : S (N + 1) - S N = (catalan N : ℂ) * (-1 : ℂ) ^ N := by
    dsimp only [S]
    rw [Finset.sum_range_succ, add_sub_cancel_left]
  have hnorm_diff : ‖S (N + 1) - S N‖ = (catalan N : ℝ) := by
    rw [hdiff, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one, RCLike.norm_natCast]
  have hle : (catalan N : ℝ) ≤ M + M := by
    calc (catalan N : ℝ) = ‖S (N + 1) - S N‖ := hnorm_diff.symm
      _ ≤ ‖S (N + 1)‖ + ‖S N‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add hSN1 hSN
  have hNle : (N : ℝ) ≤ (catalan N : ℝ) := by exact_mod_cast hcat_ge N
  linarith
