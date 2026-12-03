import OMAStatements.S_mo_415025

theorem OMA.solution : type_of% @OMA.S_mo_415025.main := by
  intro p _
  -- p^k divides N! once N ≥ p * k
  have hdvd : ∀ k N : ℕ, p * k ≤ N → p ^ k ∣ N.factorial := by
    intro k N hN
    have h1 : (∏ _i ∈ Finset.range k, p.factorial) ∣ (∑ _i ∈ Finset.range k, p).factorial :=
      Nat.prod_factorial_dvd_factorial_sum _ _
    simp only [Finset.prod_const, Finset.card_range, Finset.sum_const, smul_eq_mul] at h1
    have h2 : p ^ k ∣ p.factorial ^ k := pow_dvd_pow_of_dvd (Nat.dvd_factorial (Fact.out : p.Prime).pos le_rfl) k
    exact h2.trans (h1.trans (Nat.factorial_dvd_factorial (by rw [mul_comm]; exact hN)))
  -- a natural multiple of N! tends to 0
  have hsmall : ∀ f : ℕ → ℕ, (∀ N, N.factorial ∣ f N) →
      Filter.Tendsto (fun N => ((f N : ℕ) : ℚ_[p])) Filter.atTop (nhds 0) := by
    intro f hf
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hp1)
    refine ⟨p * k, fun N hN => ?_⟩
    rw [dist_zero_right]
    have hd : ((p : ℤ) ^ k) ∣ ((f N : ℕ) : ℤ) := by
      exact_mod_cast (hdvd k N hN).trans (hf N)
    have := (Padic.norm_int_le_pow_iff_dvd ((f N : ℕ) : ℤ) k).mpr hd
    push_cast at this
    calc ‖((f N : ℕ) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := this
      _ = ((p : ℝ)⁻¹) ^ k := by rw [zpow_neg, zpow_natCast, inv_pow]
      _ < ε := hk
  have id1 : ∀ N : ℕ, ∑ n ∈ Finset.range N, n * n.factorial + 1 = N.factorial := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, add_right_comm, ih, Nat.factorial_succ]
      ring
  have id2 : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), n.factorial * (n ^ 2 + 1) =
      N * (N + 1).factorial + 1 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, Nat.factorial_succ (N + 1), Nat.factorial_succ N]
      ring
  constructor
  · have e : ∀ N : ℕ, ∑ n ∈ Finset.range N, ((n * n.factorial : ℕ) : ℚ_[p]) =
        ((N.factorial : ℕ) : ℚ_[p]) - 1 := by
      intro N
      rw [← Nat.cast_sum, ← id1 N]
      push_cast
      ring
    simp_rw [e]
    have := (hsmall (fun N => N.factorial) (fun N => dvd_rfl)).sub_const 1
    simpa using this
  · have e : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), ((n.factorial * (n ^ 2 + 1) : ℕ) : ℚ_[p]) =
        (((N * (N + 1).factorial : ℕ) : ℚ_[p])) + 1 := by
      intro N
      rw [← Nat.cast_sum, id2 N]
      push_cast
      ring
    have h := ((hsmall (fun N => N * (N + 1).factorial)
      (fun N => (Nat.factorial_dvd_factorial (Nat.le_succ N)).trans (dvd_mul_left _ _))).add_const 1)
    simp only [zero_add] at h
    rw [← Filter.tendsto_add_atTop_iff_nat 1]
    simp_rw [e]
    exact h
