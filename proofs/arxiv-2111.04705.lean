import OMAStatements.S_arxiv_2111_04705
import Mathlib

/-!
The pooled contrast is `c` times the group difference, with `c = n₂ / (n₁ + n₂)`, since the
total score sum is invariant under the assignment permutation. The covariance matrix is then
scaled by `c * c`, its inverse by `(c * c)⁻¹`, and the quadratic statistic is unchanged.
-/

open ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_2111_04705.main := by
  intro n₁ n₂ d Ω _ μ _ score assignment h1 h2 hdet ω
  obtain ⟨c, hc_def⟩ : ∃ c : ℝ, c = (n₂ : ℝ) / ((n₁ : ℝ) + n₂) := ⟨_, rfl⟩
  have hn1 : (n₁ : ℝ) ≠ 0 := by exact_mod_cast h1.ne'
  have hn2 : (n₂ : ℝ) ≠ 0 := by exact_mod_cast h2.ne'
  have hs : (n₁ : ℝ) + n₂ ≠ 0 := by positivity
  have hc : c ≠ 0 := by rw [hc_def]; exact div_ne_zero hn2 hs
  have hD : OMA.S_arxiv_2111_04705.pooledContrast score assignment =
      fun ω => c • OMA.S_arxiv_2111_04705.groupDifference score assignment ω := by
    funext ω' k
    simp only [OMA.S_arxiv_2111_04705.pooledContrast, OMA.S_arxiv_2111_04705.groupDifference,
      Pi.smul_apply, smul_eq_mul]
    have hperm : ∑ i, score i k = (∑ i : Fin n₁, score (assignment ω' (Sum.inl i)) k) +
        ∑ i : Fin n₂, score (assignment ω' (Sum.inr i)) k := by
      calc ∑ i, score i k = ∑ i, score (assignment ω' i) k :=
            (Equiv.sum_comp (assignment ω') (fun i => score i k)).symm
        _ = _ := Fintype.sum_sum_type _
    rw [hperm, hc_def]
    generalize (∑ i : Fin n₁, score (assignment ω' (Sum.inl i)) k) = A
    generalize (∑ i : Fin n₂, score (assignment ω' (Sum.inr i)) k) = B
    have e1 : (n₁ : ℝ) * (n₁ : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hn1
    have e2 : (n₂ : ℝ) * (n₂ : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hn2
    have e3 : ((n₁ : ℝ) + n₂) * ((n₁ : ℝ) + n₂)⁻¹ = 1 := mul_inv_cancel₀ hs
    linear_combination (B * ((n₁ : ℝ) + n₂)⁻¹) * e2 - (A * (n₁ : ℝ)⁻¹) * e3
      + (A * ((n₁ : ℝ) + n₂)⁻¹) * e1
  have hM : OMA.S_arxiv_2111_04705.scoreCovariance μ
      (fun ω => c • OMA.S_arxiv_2111_04705.groupDifference score assignment ω) =
      (c * c) • OMA.S_arxiv_2111_04705.scoreCovariance μ
        (OMA.S_arxiv_2111_04705.groupDifference score assignment) := by
    ext i j
    rw [Matrix.smul_apply, smul_eq_mul]
    change covariance (fun ω => c * OMA.S_arxiv_2111_04705.groupDifference score assignment ω i)
        (fun ω => c * OMA.S_arxiv_2111_04705.groupDifference score assignment ω j) μ =
      c * c * covariance (fun ω => OMA.S_arxiv_2111_04705.groupDifference score assignment ω i)
        (fun ω => OMA.S_arxiv_2111_04705.groupDifference score assignment ω j) μ
    rw [covariance_const_mul_left, covariance_const_mul_right, mul_assoc]
  have hcc : c * c ≠ 0 := mul_ne_zero hc hc
  have hinv : ((c * c) • OMA.S_arxiv_2111_04705.scoreCovariance μ
        (OMA.S_arxiv_2111_04705.groupDifference score assignment))⁻¹ =
      (c * c)⁻¹ • (OMA.S_arxiv_2111_04705.scoreCovariance μ
        (OMA.S_arxiv_2111_04705.groupDifference score assignment))⁻¹ := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.nonsing_inv_mul _ hdet, smul_smul,
      inv_mul_cancel₀ hcc, one_smul]
  unfold OMA.S_arxiv_2111_04705.statistic
  rw [hD, hM, hinv]
  beta_reduce
  rw [Matrix.mulVec_smul, Matrix.smul_mulVec,
    dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hcc, one_mul]
