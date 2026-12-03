import OMAStatements.S_mo_310754

-- Proof against a statement another account has sent (pull request 131972); not merged yet.
-- Once X_k = 2, the second term vanishes and X_{k+1} = 2 sqrt a; then X_{t+1}^2 = a X_t^2
-- keeps the second term zero, so X_{k+j} = 2 (sqrt a)^j, which tends to 0.

theorem OMA.solution : type_of% @OMA.S_mo_310754.main := by
  intro α X hα0 hα1 hX0 _ hrec ⟨k, hk⟩
  set s := Real.sqrt α with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg α
  have hss : s ^ 2 = α := Real.sq_sqrt hα0.le
  have hs1 : s < 1 := by
    rw [hs, show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt hα0.le hα1
  have hsqrt : ∀ a : ℝ, 0 ≤ a → Real.sqrt (α * a ^ 2) = s * a := by
    intro a ha
    rw [Real.sqrt_mul hα0.le, Real.sqrt_sq ha]
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, hX0] at hk; norm_num at hk
    · exact h
  have key : ∀ j : ℕ, X (k + j) = 2 * s ^ j ∧ X (k + j + 1) = 2 * s ^ (j + 1) := by
    intro j
    induction j with
    | zero =>
      refine ⟨by simpa using hk, ?_⟩
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have h := hrec m
      rw [show m + 2 = m + 1 + 0 + 1 by ring, show m + 1 = m + 1 + 0 by ring] at h
      rw [h, show m + 1 + 0 = m + 1 by ring, hk]
      norm_num
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← hs]
      ring
    | succ j ih =>
      obtain ⟨h1, h2⟩ := ih
      refine ⟨by rw [← add_assoc]; exact h2, ?_⟩
      have h := hrec (k + j)
      rw [show k + (j + 1) + 1 = k + j + 2 by ring, h, h2, h1]
      have hzero : (2 * s ^ (j + 1)) ^ 2 - α * (2 * s ^ j) ^ 2 = 0 := by
        rw [← hss]; ring
      rw [hzero, zero_mul, zero_div, add_zero, hsqrt _ (by positivity)]
      ring
  have hlim : Filter.Tendsto (fun j : ℕ => X (j + k)) Filter.atTop (nhds 0) := by
    have hg : Filter.Tendsto (fun j : ℕ => 2 * s ^ j) Filter.atTop (nhds (2 * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hs0 hs1).const_mul 2
    rw [mul_zero] at hg
    refine hg.congr (fun j => ?_)
    rw [add_comm j k]
    exact (key j).1.symm
  exact (Filter.tendsto_add_atTop_iff_nat k).mp hlim
