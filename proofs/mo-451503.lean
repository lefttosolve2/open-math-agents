import OMAStatements.S_mo_451503

theorem OMA.solution : type_of% @OMA.S_mo_451503.main := by
  intro n hn c hc
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn0.le
  have hsq_ne : (n : ℝ) ≠ 0 := hn0.ne'
  have hdiv : (c / Real.sqrt n) ^ 2 = c ^ 2 / (n : ℝ) := by
    rw [div_pow, hsq]
  constructor
  · intro x hx
    have hle : ∑ _i : Fin n, (c / Real.sqrt n) ^ 2 ≤ ∑ i : Fin n, (x i) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      have h0 : 0 ≤ c / Real.sqrt n := div_nonneg hc (Real.sqrt_nonneg _)
      nlinarith [hx i]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hdiv] at hle
    rwa [mul_div_cancel₀ _ hsq_ne] at hle
  · refine ⟨fun _ => c / Real.sqrt n, fun _ => rfl, ?_⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hdiv]
    exact mul_div_cancel₀ _ hsq_ne
