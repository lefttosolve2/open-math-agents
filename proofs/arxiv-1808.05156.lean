import OMAStatements.S_arxiv_1808_05156

open Matrix OMA.S_arxiv_1808_05156

private lemma transition_apply (p q f y z d : ℝ) :
    transition p q *ᵥ ![y, z] + ![(1 - p * (1 - f)) * d, d] =
      ![mix p (y + f * d) (mix q z y + d), mix q z y + d] := by
  ext i
  fin_cases i <;> simp [transition, mix] <;> ring

theorem OMA.solution : type_of% @OMA.S_arxiv_1808_05156.main := by
  intro n ψ ϕ φ k d s hψ hϕ t j
  have hdet (t : ℕ) : IsUnit (basis ψ ϕ t).det := by
    induction t with
    | zero => simp [basis]
    | succ t ht =>
      rw [basis, Matrix.det_mul]
      apply IsUnit.mul _ ht
      have he : (transition (ψ (t + 1)) (ϕ t)).det = ψ (t + 1) * ϕ t := by
        simp [transition, Matrix.det_fin_two]
        ring
      rw [he]
      exact (isUnit_iff_ne_zero.mpr (hψ _)).mul (isUnit_iff_ne_zero.mpr (hϕ _))
  have decoded (t : ℕ) :
      basis ψ ϕ t *ᵥ stored n ψ ϕ φ k d s j t =
        ![mix (ψ t) (basic n ψ ϕ φ k d s j t).1 (basic n ψ ϕ φ k d s j t).2,
          (basic n ψ ϕ φ k d s j t).2] := by
    induction t with
    | zero =>
      simp only [basis, stored, Matrix.one_mulVec, basic]
      have he : mix (ψ 0) (s j) (s j) = s j := by unfold mix; ring
      rw [he]
    | succ t ht =>
      rw [stored, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hdet _),
        Matrix.one_mulVec]
      conv_lhs => arg 1; rw [basis, ← Matrix.mulVec_mulVec, ht]
      simpa only [basic] using transition_apply (ψ (t + 1)) (ϕ t) (n * φ t)
        (mix (ψ t) (basic n ψ ϕ φ k d s j t).1 (basic n ψ ϕ φ k d s j t).2)
        (basic n ψ ϕ φ k d s j t).2 (if j = k t then d t else 0)
  change
    ((basis ψ ϕ t *ᵥ stored n ψ ϕ φ k d s j t) 0 -
      (1 - ψ t) * (basis ψ ϕ t *ᵥ stored n ψ ϕ φ k d s j t) 1) / ψ t =
      (basic n ψ ϕ φ k d s j t).1 ∧ _
  rw [decoded t]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨(div_eq_iff (hψ t)).2 ?_, by simp⟩
  unfold mix
  ring
