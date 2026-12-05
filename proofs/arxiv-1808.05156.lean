import OMAStatements.S_arxiv_1808_05156
import Mathlib

open OMA.S_arxiv_1808_05156 Matrix

theorem OMA.aux_det (ψ ϕ : ℕ → ℝ) (hψ : ∀ t, ψ t ≠ 0) (hϕ : ∀ t, ϕ t ≠ 0) :
    ∀ t, IsUnit (basis ψ ϕ t).det := by
  intro t
  induction t with
  | zero => simp [basis]
  | succ t ih =>
    simp only [basis, det_mul]
    refine IsUnit.mul ?_ ih
    rw [isUnit_iff_ne_zero]
    simp only [transition, det_fin_two_of]
    have h : (1 - ϕ t * (1 - ψ (t + 1))) * ϕ t - ϕ t * (1 - ψ (t + 1)) * (1 - ϕ t) =
        ϕ t * ψ (t + 1) := by ring
    rw [h]
    exact mul_ne_zero (hϕ t) (hψ (t + 1))

theorem OMA.aux_key (n : ℕ) (ψ ϕ φ : ℕ → ℝ) (k : ℕ → Fin n) (d : ℕ → ℝ) (s : Fin n → ℝ)
    (hψ : ∀ t, ψ t ≠ 0) (hϕ : ∀ t, ϕ t ≠ 0) (j : Fin n) :
    ∀ t, basis ψ ϕ t *ᵥ stored n ψ ϕ φ k d s j t =
      ![mix (ψ t) (basic n ψ ϕ φ k d s j t).1 (basic n ψ ϕ φ k d s j t).2,
        (basic n ψ ϕ φ k d s j t).2] := by
  intro t
  induction t with
  | zero =>
    simp only [basis, stored, basic, one_mulVec, mix]
    have h : ψ 0 * s j + (1 - ψ 0) * s j = s j := by ring
    rw [h]
  | succ t ih =>
    have hdet := OMA.aux_det ψ ϕ hψ hϕ (t + 1)
    simp only [stored]
    rw [mulVec_add, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
    simp only [basis]
    rw [← mulVec_mulVec, ih]
    simp only [basic]
    generalize basic n ψ ϕ φ k d s j t = b
    obtain ⟨b1, b2⟩ := b
    dsimp only
    generalize (if j = k t then d t else 0) = Δ
    generalize mix (ψ t) b1 b2 = y
    ext i
    fin_cases i
    · simp [transition, mix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    · simp [transition, mix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring

theorem OMA.solution : type_of% @OMA.S_arxiv_1808_05156.main := by
  intro n ψ ϕ φ k d s hψ hϕ t j
  have h := OMA.aux_key n ψ ϕ φ k d s hψ hϕ j t
  dsimp only
  rw [h]
  generalize basic n ψ ϕ φ k d s j t = b
  refine ⟨?_, rfl, rfl, rfl⟩
  show (mix (ψ t) b.1 b.2 - (1 - ψ t) * b.2) / ψ t = b.1
  rw [div_eq_iff (hψ t)]
  unfold mix
  ring
