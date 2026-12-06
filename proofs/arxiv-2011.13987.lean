import OMAStatements.S_arxiv_2011_13987

open OMA.S_arxiv_2011_13987

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_13987.main := by
  intro d₁ d₂ hd₂ J hJ
  by_contra hnot
  rw [Nat.not_even_iff_odd] at hnot
  let μ : Fin d₂ → ℝ := fun _ => 1
  have hμ : μ ≠ 0 := by
    intro h0
    have := congrFun h0 ⟨0, hd₂⟩
    simp [μ] at this
  have hdet := congrArg Matrix.det (hJ μ hμ)
  have hpos : (0 : ℝ) < (d₂ : ℝ) ^ d₁ := pow_pos (Nat.cast_pos.mpr hd₂) d₁
  have hnonneg : (0 : ℝ) ≤ (J μ).det * (J μ).det := mul_self_nonneg _
  simp only [Matrix.det_mul, Matrix.det_neg, Matrix.det_smul, Matrix.det_one,
    Fintype.card_fin, μ, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    mul_one, hnot.neg_one_pow, hnot.neg_pow] at hdet
  linarith
