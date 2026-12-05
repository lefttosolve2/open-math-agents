import OMAStatements.S_mo_448902

-- Problem: mo-448902
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_448902.main := by
  intro K _ _ D f n hn hf
  have hpow : ∀ (B : ℝ), 1 ≤ B → ∀ (a b : K), ‖a‖ ≤ B → ‖b‖ ≤ B → ∀ m : ℕ, ‖a ^ m - b ^ m‖ ≤ m * B ^ m * ‖a - b‖ := by
    intro B hB a b ha hb m
    have hB0 : (0:ℝ) ≤ B := by linarith
    induction m with
    | zero => simp
    | succ m ih =>
      have e : a ^ (m+1) - b ^ (m+1) = a ^ m * (a - b) + (a ^ m - b ^ m) * b := by ring
      have h1 : ‖a ^ m * (a - b)‖ ≤ B ^ m * ‖a - b‖ := by
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ha m) (norm_nonneg _)
      have h2 : ‖(a ^ m - b ^ m) * b‖ ≤ (m * B ^ m * ‖a - b‖) * B := by
        rw [norm_mul]
        exact mul_le_mul ih hb (norm_nonneg _) (mul_nonneg (mul_nonneg (Nat.cast_nonneg m) (pow_nonneg hB0 m)) (norm_nonneg _))
      have h3 : B ^ m ≤ B ^ (m+1) := pow_le_pow_right₀ hB (Nat.le_succ m)
      have h4 : B ^ m * ‖a - b‖ ≤ B ^ (m+1) * ‖a - b‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
      rw [e]
      calc ‖a ^ m * (a - b) + (a ^ m - b ^ m) * b‖ ≤ ‖a ^ m * (a - b)‖ + ‖(a ^ m - b ^ m) * b‖ := norm_add_le _ _
        _ ≤ B ^ (m+1) * ‖a - b‖ + (m * B ^ m * ‖a - b‖) * B := add_le_add (h1.trans h4) h2
        _ = ((m+1 : ℕ) : ℝ) * B ^ (m+1) * ‖a - b‖ := by push_cast; ring
  obtain ⟨p0, q0, hq0, ⟨C0, hC0⟩, hap0⟩ := hf 1 one_pos
  obtain ⟨B, hB1, hfB⟩ : ∃ B : ℝ, 1 ≤ B ∧ ∀ x ∈ D, ‖f x‖ + 1 ≤ B := by
    refine ⟨|C0| + 3, by have := abs_nonneg C0; linarith, fun x hx => ?_⟩
    have h1 := hap0 x hx
    have h2 : ‖p0.eval x / q0.eval x‖ ≤ C0 := hC0 x hx
    have h3 : ‖f x‖ ≤ ‖f x - p0.eval x / q0.eval x‖ + ‖p0.eval x / q0.eval x‖ := by
      have := norm_add_le (f x - p0.eval x / q0.eval x) (p0.eval x / q0.eval x)
      rwa [sub_add_cancel] at this
    have h4 := le_abs_self C0
    linarith
  intro ε hε
  have hnB : (0:ℝ) < n * B ^ n := mul_pos (Nat.cast_pos.mpr hn) (pow_pos (by linarith) n)
  obtain ⟨p, q, hq, ⟨C, hC⟩, hap⟩ := hf (min 1 (ε / (n * B ^ n))) (lt_min one_pos (div_pos hε hnB))
  refine ⟨p ^ n, q ^ n, fun x hx => ?_, ?_, fun x hx => ?_⟩
  · rw [Polynomial.eval_pow]
    exact pow_ne_zero n (hq x hx)
  · unfold OMA.S_mo_448902.boundedOn
    refine ⟨C ^ n, fun x hx => ?_⟩
    show ‖(p ^ n).eval x / (q ^ n).eval x‖ ≤ C ^ n
    rw [Polynomial.eval_pow, Polynomial.eval_pow, ← div_pow, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC x hx) n
  · show ‖f x ^ n - (p ^ n).eval x / (q ^ n).eval x‖ < ε
    rw [Polynomial.eval_pow, Polynomial.eval_pow, ← div_pow]
    have h1 := hap x hx
    have h2 : ‖f x - p.eval x / q.eval x‖ < 1 := lt_of_lt_of_le h1 (min_le_left _ _)
    have h3 : ‖f x - p.eval x / q.eval x‖ < ε / (n * B ^ n) := lt_of_lt_of_le h1 (min_le_right _ _)
    have h4 := hfB x hx
    have h5 : ‖p.eval x / q.eval x‖ ≤ B := by
      have := norm_sub_norm_le (p.eval x / q.eval x) (f x)
      rw [norm_sub_rev] at this
      linarith
    have h6 := hpow B hB1 (f x) (p.eval x / q.eval x) (by linarith [norm_nonneg (f x)]) h5 n
    calc ‖f x ^ n - (p.eval x / q.eval x) ^ n‖ ≤ n * B ^ n * ‖f x - p.eval x / q.eval x‖ := h6
      _ < n * B ^ n * (ε / (n * B ^ n)) := mul_lt_mul_of_pos_left h3 hnB
      _ = ε := by field_simp
