import OMAStatements.S_mo_369262

theorem OMA.solution : type_of% @OMA.S_mo_369262.main := by
  intro f x
  have hd : ∀ z, deriv f z = 4 * z := fun z => by
    have h : HasDerivAt f _ z := (hasDerivAt_pow 2 z).const_mul 2
    rw [h.deriv, show (2:ℕ) - 1 = 1 from rfl, pow_one]
    push_cast
    ring
  refine ⟨fun y => by simp only [f]; nlinarith [sq_nonneg y], by simp [x], fun n => ?_, fun C hC => ?_⟩
  · rw [hd]
    simp only [x]
    ring
  · obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C (by norm_num : (1:ℝ) < 3 / 2)
    refine ⟨n, ?_⟩
    simp only [x]
    rw [abs_pow, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 3)]
    have h1 : Real.sqrt (n + 1) ≤ n + 1 := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    have h2 : ((n:ℝ) + 1) ≤ 2 ^ n := by exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n))
    have h3 : (3:ℝ) ^ n = (3 / 2) ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
    calc C * Real.sqrt (n + 1) ≤ C * (n + 1) := mul_le_mul_of_nonneg_left h1 hC.le
      _ < (3 / 2) ^ n * (n + 1) := mul_lt_mul_of_pos_right hn (by positivity)
      _ ≤ (3 / 2) ^ n * 2 ^ n := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 3 ^ n := h3.symm
