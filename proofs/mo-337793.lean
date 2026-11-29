import OMAStatements.S_mo_337793

theorem OMA.solution : type_of% @OMA.S_mo_337793.main := by
  have heven : ∀ n : ℕ, Even (Nat.fib (3 * n)) := fun n => by
    induction n with
    | zero => exact Even.zero
    | succ n ih =>
      obtain ⟨m, hm⟩ := ih
      exact ⟨Nat.fib (3 * n + 1) + m, by rw [show 3 * (n + 1) = (3 * n + 1) + 2 by omega, Nat.fib_add_two, show (3 * n + 1) + 1 = 3 * n + 2 by omega, Nat.fib_add_two, hm]; ring⟩
  have hcos : ∀ n : ℕ, Real.cos (Real.pi / Real.sqrt 5 * Real.goldenRatio ^ (3 * n)) =
      Real.cos (Real.pi / Real.sqrt 5 * (Real.goldenConj ^ 3) ^ n) := fun n => by
    obtain ⟨m, hm⟩ := heven n
    have hfib : ((m + m : ℕ) : ℝ) = (Real.goldenRatio ^ (3 * n) - Real.goldenConj ^ (3 * n)) / Real.sqrt 5 := hm ▸ Real.coe_fib_eq (3 * n)
    rw [show Real.pi / Real.sqrt 5 * Real.goldenRatio ^ (3 * n) = Real.pi / Real.sqrt 5 * (Real.goldenConj ^ 3) ^ n + (m : ℝ) * (2 * Real.pi) by
      rw [← pow_mul]; push_cast at hfib; linear_combination Real.pi * hfib.symm, Real.cos_add_nat_mul_two_pi]
  have hψ3 : |Real.goldenConj ^ 3| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg _) (abs_lt.mpr ⟨by dsimp [Real.goldenConj]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5], by linarith [Real.goldenConj_neg]⟩) (by norm_num)
  have hlim : Filter.Tendsto (fun n : ℕ => Real.pi / Real.sqrt 5 * (Real.goldenConj ^ 3) ^ n) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hψ3).const_mul (Real.pi / Real.sqrt 5)
  simp_rw [hcos]
  have h0 : Filter.Tendsto (fun n : ℕ => Real.cos (Real.pi / Real.sqrt 5 * (Real.goldenConj ^ 3) ^ n)) Filter.atTop (nhds (Real.cos 0)) :=
    (Real.continuous_cos.tendsto 0).comp hlim
  simpa [Real.cos_zero] using h0
