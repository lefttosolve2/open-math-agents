import OMAStatements.S_arxiv_1808_05156

open OMA.S_arxiv_1808_05156
open Matrix

private lemma det_transition (p q : ℝ) : (transition p q).det = p * q := by
  unfold transition
  rw [Matrix.det_fin_two_of]
  ring

private lemma det_basis_ne_zero (ψ ϕ : ℕ → ℝ) (hψ : ∀ t, ψ t ≠ 0) (hϕ : ∀ t, ϕ t ≠ 0) :
    ∀ t, (basis ψ ϕ t).det ≠ 0
  | 0 => by simp [basis]
  | t + 1 => by
    simp only [basis, Matrix.det_mul, det_transition]
    exact mul_ne_zero (mul_ne_zero (hψ (t + 1)) (hϕ t)) (det_basis_ne_zero ψ ϕ hψ hϕ t)

theorem OMA.solution : type_of% @OMA.S_arxiv_1808_05156.main := by
  intro n ψ ϕ φ k d s hψ hϕ t j
  have hcore : ∀ t : ℕ,
      (basis ψ ϕ t *ᵥ stored n ψ ϕ φ k d s j t) 0 =
        mix (ψ t) (basic n ψ ϕ φ k d s j t).1 (basic n ψ ϕ φ k d s j t).2 ∧
      (basis ψ ϕ t *ᵥ stored n ψ ϕ φ k d s j t) 1 =
        (basic n ψ ϕ φ k d s j t).2 := by
    intro t
    induction t with
    | zero =>
      simp [basis, stored, basic, mix]
      ring
    | succ t ih =>
      rcases ih with ⟨ih0, ih1⟩
      have hdet : IsUnit (basis ψ ϕ (t + 1)).det :=
        isUnit_iff_ne_zero.2 (det_basis_ne_zero ψ ϕ hψ hϕ (t + 1))
      have hmul_inv : basis ψ ϕ (t + 1) * (basis ψ ϕ (t + 1))⁻¹ = 1 :=
        Matrix.mul_nonsing_inv _ hdet
      set Δ : ℝ := if j = k t then d t else 0
      set v : Fin 2 → ℝ := ![(1 - ψ (t + 1) * (1 - n * φ t)) * Δ, Δ]
      have hstep : basis ψ ϕ (t + 1) *ᵥ stored n ψ ϕ φ k d s j (t + 1) =
          transition (ψ (t + 1)) (ϕ t) *ᵥ (basis ψ ϕ t *ᵥ stored n ψ ϕ φ k d s j t) + v := by
        rw [stored, Matrix.mulVec_add, Matrix.mulVec_mulVec, hmul_inv, Matrix.one_mulVec,
          basis, ← Matrix.mulVec_mulVec]
      rw [hstep]
      have hr0 : (transition (ψ (t + 1)) (ϕ t) *ᵥ (basis ψ ϕ t *ᵥ stored n ψ ϕ φ k d s j t) + v) 0 =
          (1 - ϕ t * (1 - ψ (t + 1))) * (basis ψ ϕ t *ᵥ stored n ψ ϕ φ k d s j t) 0 +
          ϕ t * (1 - ψ (t + 1)) * (basis ψ ϕ t *ᵥ stored n ψ ϕ φ k d s j t) 1 + v 0 := by
        simp [transition, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      have hr1 : (transition (ψ (t + 1)) (ϕ t) *ᵥ (basis ψ ϕ t *ᵥ stored n ψ ϕ φ k d s j t) + v) 1 =
          (1 - ϕ t) * (basis ψ ϕ t *ᵥ stored n ψ ϕ φ k d s j t) 0 +
          ϕ t * (basis ψ ϕ t *ᵥ stored n ψ ϕ φ k d s j t) 1 + v 1 := by
        simp [transition, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      rw [hr0, hr1, ih0, ih1]
      constructor
      · simp only [basic, mix, v, Δ, Matrix.cons_val_zero]
        ring
      · simp only [basic, mix, v, Δ, Matrix.cons_val_one, Matrix.cons_val_zero]
        ring
  rcases hcore t with ⟨hr0, hr1⟩
  refine ⟨?_, hr0, hr1, ?_⟩
  · rw [hr0, hr1]
    unfold mix
    have hψt : ψ t ≠ 0 := hψ t
    field_simp
    ring
  · rw [hr0, hr1]

