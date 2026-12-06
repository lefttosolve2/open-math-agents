import OMAReductions.R_oeis_a269234_R1

-- Step oeis-a269234.R1.H1
/-! `Nat.log 3 m ≤ log m` (since `3 ^ Nat.log 3 m ≤ m` and `log 3 > 1`), so the `Nat.log 3` inequality
implies the natural-log one for every index; the density ratio is squeezed between the given one and `1`. -/
open OMA.S_oeis_a269234

theorem OMA.solution : OMA.R_oeis_a269234_R1.H1 := by
  intro h
  have hlog3 : (1 : ℝ) < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  have key : ∀ m : ℕ, ((Nat.log 3 m : ℕ) : ℝ) ≤ Real.log m := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have h3 : 3 ^ Nat.log 3 m ≤ m := Nat.pow_log_le_self 3 hm.ne'
      have h3r : ((3 : ℝ) ^ Nat.log 3 m) ≤ (m : ℝ) := by exact_mod_cast h3
      have hl := Real.log_le_log (by positivity) h3r
      rw [Real.log_pow] at hl
      have hk : (0 : ℝ) ≤ (Nat.log 3 m : ℝ) := Nat.cast_nonneg _
      nlinarith
  have imp : ∀ n, a n < 4 * Nat.log 3 (e n) ^ 2 → (a n : ℝ) < 4 * Real.log (e n) ^ 2 := by
    intro n hn
    have h1 : (a n : ℝ) < 4 * ((Nat.log 3 (e n) : ℕ) : ℝ) ^ 2 := by exact_mod_cast hn
    have h2 := key (e n)
    have h0 : (0 : ℝ) ≤ ((Nat.log 3 (e n) : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  unfold AlmostAlways at h ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds ?_ ?_
  · intro N
    have hsub : {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ a n < 4 * Nat.log 3 (e n) ^ 2} ⊆
        {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ (a n : ℝ) < 4 * Real.log (e n) ^ 2} :=
      fun n hn => ⟨hn.1, hn.2.1, imp n hn.2.2⟩
    have hfin : {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ (a n : ℝ) < 4 * Real.log (e n) ^ 2}.Finite :=
      (Set.finite_Iic N).subset (fun n hn => hn.2.1)
    have hle := Set.ncard_le_ncard hsub hfin
    show (_ : ℝ) / _ ≤ _ / _
    gcongr
  · intro N
    show (_ : ℝ) / _ ≤ 1
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · rw [div_le_one (by exact_mod_cast hN)]
      have hsub : {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ (a n : ℝ) < 4 * Real.log (e n) ^ 2} ⊆
          ((Finset.Icc 1 N : Finset ℕ) : Set ℕ) :=
        fun n hn => Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hn.1, hn.2.1⟩)
      have hle := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      rw [Set.ncard_coe_finset, Nat.card_Icc] at hle
      have : Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ (a n : ℝ) < 4 * Real.log (e n) ^ 2} ≤ N := by
        omega
      exact_mod_cast this
