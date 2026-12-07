import OMAStatements.S_oeis_a316942

/-!
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2).

An increment of the index increments exactly one argument of the recurrence, so
successive values differ by zero or one. This bounds the deviation of twice the
sequence from the index by the prime count, which has density zero.
-/

open OMA.S_oeis_a316942 Filter Topology
open scoped Nat.Prime

private theorem table_length (k : ℕ) : (table k).length = k + 2 := by
  induction k <;> simp_all [table, extend]

private theorem stable (k i : ℕ) (hi : i < k + 2) (j : ℕ) (h : k ≤ j) :
    (table j).getD i 0 = (table k).getD i 0 := by
  induction j, h using Nat.le_induction with
  | base => rfl
  | succ j h ih =>
    rw [table, extend, List.getD_append _ _ _ _ (by rw [table_length]; omega), ih]

private theorem term_table (n k : ℕ) (hn : 1 ≤ n) (hk : n ≤ k + 2) : term (table k) n = a n := by
  unfold a term
  rw [if_neg (by omega), if_neg (by omega),
    stable (n - 2) _ (by omega) k (by omega), stable (n - 2) _ (by omega) n (by omega)]

private theorem pc_succ (n : ℕ) : π (n + 1) = π n + if (n + 1).Prime then 1 else 0 :=
  Nat.count_succ Nat.Prime (n + 1)

private theorem pc_lt (n : ℕ) (hn : 1 ≤ n) : π n < n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pc_succ]; split <;> omega

private theorem pc_pos (n : ℕ) (hn : 2 ≤ n) : 1 ≤ π n := by
  have := Nat.primeCounting_eq_zero_iff (n := n)
  omega

private theorem a_rec (n : ℕ) (hn : 3 ≤ n) : a n = n - a (π n) - a (n - π n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have hp := pc_pos (k + 3) (by omega)
  have hq := pc_lt (k + 3) (by omega)
  rw [← term_table _ (k + 1) (by omega) (by omega),
    ← term_table _ k hp (by omega), ← term_table _ k (by omega) (by omega)]
  change (table (k + 1)).getD (k + 2) 0 = _
  rw [table, extend, List.getD_append_right _ _ _ _ (by rw [table_length]), table_length,
    Nat.sub_self]
  rfl

private theorem a_le (n : ℕ) : a n ≤ n := by
  by_cases hn : 3 ≤ n
  · rw [a_rec n hn]; omega
  · interval_cases n <;> decide

private theorem a_step (n : ℕ) : a n ≤ a (n + 1) ∧ a (n + 1) ≤ a n + 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : 3 ≤ n
    · have hp := pc_pos n (by omega)
      have hq := pc_lt n (by omega)
      have hr := a_rec n h
      have hs := a_rec (n + 1) (by omega)
      rw [pc_succ] at hs
      have hp' := ih (π n) hq
      have hq' := ih (n - π n) (by omega)
      have := a_le (π n)
      have := a_le (n - π n)
      generalize π n = p at *
      split at hs
      · rw [show n + 1 - (p + 1) = n - p by omega] at hs
        omega
      · rw [add_zero, show n + 1 - p = n - p + 1 by omega] at hs
        omega
    · interval_cases n <;> decide

private theorem a_lip (k m : ℕ) : a k ≤ a (k + m) ∧ a (k + m) ≤ a k + m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have := a_step (k + m)
    rw [← add_assoc]
    omega

private theorem key_bound (n : ℕ) (hn : 3 ≤ n) :
    2 * a n ≤ n + π n ∧ n ≤ 2 * a n + π n := by
  have hp := pc_lt n (by omega)
  have hr := a_rec n hn
  have := a_le (π n)
  have := a_le (n - π n)
  have hl := a_lip (n - π n) (π n)
  rw [Nat.sub_add_cancel hp.le] at hl
  omega

private theorem density : Tendsto (fun n : ℕ => (π n : ℝ) / n) atTop (𝓝 0) := by
  have h := tendsto_natCast_atTop_atTop (R := ℝ) |>.eventually
    (Chebyshev.eventually_primeCounting_le (ε := 1) one_pos)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds (x := Real.log 4 + 1) |>.div_atTop
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  · filter_upwards with n; positivity
  · filter_upwards [h, eventually_gt_atTop 0] with n hn hpos
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hpos
    rw [div_le_iff₀ hn0, div_mul_eq_mul_div]
    simpa using hn

theorem OMA.solution : type_of% @OMA.S_oeis_a316942.main := by
  have h := tendsto_const_nhds (x := (1 / 2 : ℝ)) (f := (atTop : Filter ℕ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using h.sub density)
    (by simpa only [add_zero] using h.add density)
  all_goals
    filter_upwards [eventually_ge_atTop 3] with n hn
    obtain ⟨hl, hu⟩ := key_bound n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have h₁ : 2 * (a n : ℝ) ≤ n + (π n : ℝ) := by exact_mod_cast hl
    have h₂ : (n : ℝ) ≤ 2 * (a n : ℝ) + (π n : ℝ) := by exact_mod_cast hu
    field_simp
    linarith
