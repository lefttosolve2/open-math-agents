import OMAStatements.S_oeis_a072834

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a072834.main := by
  have h : ∀ n, OMA.S_oeis_a072834.a n = 4 * n + OMA.S_oeis_a072834.pa (n % 4) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      match n, ih with
      | 0, _ => simp [OMA.S_oeis_a072834.a, OMA.S_oeis_a072834.pa]
      | 1, _ => simp [OMA.S_oeis_a072834.a, OMA.S_oeis_a072834.pa]
      | 2, _ => simp [OMA.S_oeis_a072834.a, OMA.S_oeis_a072834.pa]
      | 3, _ => simp [OMA.S_oeis_a072834.a, OMA.S_oeis_a072834.pa]
      | k + 4, ih =>
        rw [OMA.S_oeis_a072834.a, ih k (by omega), Nat.add_mod_right]
        omega
  have b : ∀ n, 4 * n ≤ OMA.S_oeis_a072834.a n ∧ OMA.S_oeis_a072834.a n ≤ 4 * n + 4 := by
    intro n
    rw [h n]
    unfold OMA.S_oeis_a072834.pa
    split_ifs <;> omega
  have low : ∀ n : ℕ, 0 < n → (4 : ℝ) ≤ (OMA.S_oeis_a072834.a n : ℝ) / n := by
    intro n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [le_div_iff₀ hn']
    exact_mod_cast (b n).1
  have up : ∀ n : ℕ, 0 < n → (OMA.S_oeis_a072834.a n : ℝ) / n ≤ 4 + 4 / (n : ℝ) := by
    intro n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_iff₀ hn', add_mul, div_mul_cancel₀ _ hn'.ne']
    exact_mod_cast (b n).2
  refine ⟨h, ?_, low, ?_⟩
  · have t : Filter.Tendsto (fun n : ℕ => (4 : ℝ) + 4 / (n : ℝ)) Filter.atTop (nhds 4) := by
      have := (tendsto_const_nhds (x := (4 : ℝ))).add (tendsto_const_div_atTop_nhds_zero_nat (4 : ℝ))
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t ?_ ?_
    · filter_upwards [Filter.eventually_gt_atTop 0] with n hn using low n hn
    · filter_upwards [Filter.eventually_gt_atTop 0] with n hn using up n hn
  · intro n
    rw [h (n + 4), h n, Nat.add_mod_right]
    omega
