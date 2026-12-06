import OMAStatements.S_arxiv_2011_13987

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_13987.main := by
  intro d₁ d₂ hd₂ J hJ
  let μ : Fin d₂ → ℝ := Pi.single ⟨0, hd₂⟩ 1
  have hμ_ne : μ ≠ 0 := by
    intro h
    have := congrFun h ⟨0, hd₂⟩
    simp [μ] at this
  have hμ_sum : ∑ i : Fin d₂, μ i ^ 2 = 1 := by
    have hsingle : (fun i : Fin d₂ => μ i ^ 2) = Pi.single ⟨0, hd₂⟩ 1 := by
      ext i
      by_cases hi : i = ⟨0, hd₂⟩
      · subst hi; simp [μ]
      · simp [μ, hi]
    rw [hsingle, Finset.sum_pi_single']
    simp
  have hsq : J μ * J μ = (-1 : ℝ) • (1 : Matrix (Fin d₁) (Fin d₁) ℝ) := by
    have h := hJ μ hμ_ne
    rw [hμ_sum] at h
    simpa [neg_smul] using h
  have hdet : (J μ).det ^ 2 = (-1 : ℝ) ^ d₁ := by
    have h := congrArg Matrix.det hsq
    rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, ← sq] at h
    exact h
  by_contra hnot
  have hodd : Odd d₁ := Nat.not_even_iff_odd.mp hnot
  rw [hodd.neg_one_pow] at hdet
  nlinarith [sq_nonneg (J μ).det]
