import OMAStatements.S_mo_476798
open OMA.S_mo_476798

noncomputable def mo476798Form : H →L⋆[ℂ] H →L[ℂ] ℂ := -innerSL ℂ

noncomputable def mo476798Vec (n : ℕ) : H := lp.single 2 n (1 : ℂ)

lemma mo476798Diag (u : H) :
    mo476798Form u u = -((‖u‖ ^ 2 : ℝ) : ℂ) := by
  simp [mo476798Form, inner_self_eq_norm_sq_to_K]

lemma mo476798Norm (n : ℕ) : ‖mo476798Vec n‖ = 1 := by
  simp [mo476798Vec, lp.norm_single]

lemma mo476798Weak (n : ℕ) : weakSq (mo476798Vec n) = 1 / ((n : ℝ) + 1) ^ 2 := by
  unfold weakSq
  rw [tsum_eq_single n]
  · simp [mo476798Vec]
  · intro j hj
    simp [mo476798Vec, hj]

theorem OMA.solution : type_of% @OMA.S_mo_476798.main := by
  constructor
  · intro D C lam h u
    simpa [Complex.add_re] using (show (D u u).re + lam * weakSq u ≥ C * ‖u‖ ^ 2 by
      linarith [h u])
  · refine ⟨mo476798Form, ?_, ?_, ?_⟩
    · intro u
      rw [mo476798Diag, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    · rintro ⟨C, hC, lam, h⟩
      obtain ⟨n, hn⟩ := exists_nat_gt lam
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have ht : 0 < ((n : ℝ) + 1) ^ 2 := by positivity
      have hlt : lam < ((n : ℝ) + 1) ^ 2 := by nlinarith
      have hu := h (mo476798Vec n)
      rw [mo476798Diag, mo476798Norm, mo476798Weak] at hu
      norm_num [Complex.neg_re, Complex.ofReal_re] at hu
      have hdiv : lam * (1 / ((n : ℝ) + 1) ^ 2) < 1 := by
        rw [mul_one_div]
        exact (div_lt_iff₀ ht).2 (by simpa using hlt)
      rw [one_div] at hdiv
      linarith
    · intro R
      obtain ⟨n, hn⟩ := exists_nat_gt R
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have ht : 0 < ((n : ℝ) + 1) ^ 2 := by positivity
      refine ⟨((n : ℝ) + 1) ^ 2, by nlinarith, ht, mo476798Vec n, mo476798Norm n, ?_⟩
      rw [mo476798Diag, mo476798Norm, mo476798Weak]
      have hmul : ((n : ℝ) + 1) ^ 2 * (1 / ((n : ℝ) + 1) ^ 2) = 1 := by
        field_simp [ht.ne']
      rw [hmul]
      norm_num
