import OMAStatements.S_mse_511378

-- Credit: @Oceanswave
/-! Direct proof of `mse-511378`: lower-bounds `ζ(3)` by its 16-term partial sum (`> 6/5`),
upper-bounds it by `65/54 < 11/9` via telescoping `1/(2t(t+1))`, and excludes all `a/b` with
`1 ≤ b ≤ 10` by linear integer arithmetic. -/

open OMA.S_mse_511378

theorem OMA.solution : type_of% @OMA.S_mse_511378.main := by
  have hlow : (6 : ℝ) / 5 < zetaThree := by
    have hsum : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 3) := by
      have h0 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 3) :=
        Real.summable_one_div_nat_pow.mpr (by norm_num)
      simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h0
    have hpart : (6 : ℝ) / 5 < ∑ n ∈ Finset.range 16, (1 : ℝ) / ((n : ℝ) + 1) ^ 3 := by
      norm_num [Finset.sum_range_succ]
    exact hpart.trans_le (hsum.sum_le_tsum (Finset.range 16) fun _ _ => by positivity)
  have hup_rec : ∀ m : ℕ, ∑ n ∈ Finset.range (m + 3), (1 : ℝ) / ((n : ℝ) + 1) ^ 3 ≤
      65 / 54 - 1 / (2 * ((m + 3 : ℕ) : ℝ) * (((m + 3 : ℕ) : ℝ) + 1)) := by
    intro m
    induction m with
    | zero => norm_num [Finset.sum_range_succ]
    | succ m ih =>
      have hrw : m + 1 + 3 = (m + 3) + 1 := by omega
      rw [hrw, Finset.sum_range_succ]
      set t : ℝ := ((m + 3 : ℕ) : ℝ)
      have ht : 0 < t := Nat.cast_pos.mpr (by omega)
      have heq : (((m + 3 + 1 : ℕ) : ℝ)) = t + 1 := by simp only [t, Nat.cast_add, Nat.cast_one]
      rw [heq]
      have hdiff : 1 / (2 * t * (t + 1)) - 1 / (2 * (t + 1) * (t + 1 + 1)) - 1 / (t + 1) ^ 3 =
          1 / (t * (t + 1) ^ 3 * (t + 1 + 1)) := by
        field_simp
        ring
      have hpos : (0 : ℝ) ≤ 1 / (t * (t + 1) ^ 3 * (t + 1 + 1)) := by positivity
      linarith
  have hup_all : ∀ N : ℕ, ∑ n ∈ Finset.range N, (1 : ℝ) / ((n : ℝ) + 1) ^ 3 ≤ 65 / 54 := by
    intro N
    by_cases hN : N < 3
    · interval_cases N <;> norm_num [Finset.sum_range_succ]
    · obtain ⟨m, rfl⟩ : ∃ m, N = m + 3 := ⟨N - 3, by omega⟩
      have hrec := hup_rec m
      have hpos : (0 : ℝ) ≤ 1 / (2 * ((m + 3 : ℕ) : ℝ) * (((m + 3 : ℕ) : ℝ) + 1)) := by positivity
      linarith
  have hup : zetaThree < 11 / 9 :=
    (Real.tsum_le_of_sum_range_le (fun _ => by positivity) hup_all).trans_lt (by norm_num)
  refine ⟨hlow, hup, fun a b hb0 hb10 heq => ?_⟩
  rw [heq] at hlow hup
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb0
  have h1 : (6 : ℝ) * (b : ℝ) < 5 * (a : ℝ) := by
    have := (div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 5) hb_pos).mp hlow; linarith
  have h2 : (9 : ℝ) * (a : ℝ) < 11 * (b : ℝ) := by
    have := (div_lt_div_iff₀ hb_pos (by norm_num : (0 : ℝ) < 9)).mp hup; linarith
  have h1z : 6 * (b : ℤ) < 5 * a := by exact_mod_cast h1
  have h2z : 9 * a < 11 * (b : ℤ) := by exact_mod_cast h2
  interval_cases b <;> omega
