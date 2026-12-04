import OMAStatements.S_mo_369262

theorem OMA.solution : type_of% @OMA.S_mo_369262.main := by
  dsimp only
  refine ⟨fun y => by nlinarith, by norm_num, fun n => ?_, fun C hC => ?_⟩
  · have hd : HasDerivAt (fun x : ℝ => 2 * x ^ 2) (2 * ((2 : ℕ) * ((-3 : ℝ) ^ n) ^ (2 - 1))) ((-3 : ℝ) ^ n) :=
      (hasDerivAt_pow 2 ((-3 : ℝ) ^ n)).const_mul (2 : ℝ)
    rw [hd.deriv, pow_succ]
    norm_num
    ring
  · obtain ⟨N, hN⟩ := exists_nat_gt C
    refine ⟨N + 2, ?_⟩
    rw [abs_pow, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hpow : ∀ m : ℕ, ((m + 1 : ℕ) : ℝ) ^ 2 < (3 : ℝ) ^ (m + 2) := by
      intro m
      induction m with
      | zero => norm_num
      | succ m ih =>
        have h1 : (3 : ℝ) ^ (m + 1 + 2) = 3 * (3 : ℝ) ^ (m + 2) := by
          rw [show m + 1 + 2 = m + 2 + 1 by omega, pow_succ']
        rw [h1]
        rcases m with _ | m
        · norm_num
        · have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          push_cast at ih ⊢
          nlinarith
    have hsq : Real.sqrt ((N + 2 : ℕ) + 1 : ℝ) < (N + 2 : ℝ) := by
      rw [Real.sqrt_lt' (by positivity)]
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) N]
    have hpowN := hpow N
    have hsq_nn : 0 ≤ Real.sqrt ((N + 2 : ℕ) + 1 : ℝ) := Real.sqrt_nonneg _
    have h1 : C * Real.sqrt ((N + 2 : ℕ) + 1 : ℝ) ≤ (N : ℝ) * (N + 2 : ℝ) := by
      have : C ≤ (N : ℝ) := hN.le
      nlinarith
    have h2 : (N : ℝ) * (N + 2 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ 2 := by
      push_cast; nlinarith
    linarith
