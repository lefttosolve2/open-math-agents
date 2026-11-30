import OMAStatements.S_arxiv_2610_04567
import Mathlib

namespace OMA.P_arxiv_2610_04567
open OMA.S_arxiv_2610_04567 Polynomial Matrix

theorem quad (a b : ℝ) : (X - C a) * (X - C b) = X ^ 2 - C (a + b) * X + C (a * b) := by
  simp only [map_add, map_mul]; ring

theorem coeffs (a b T D : ℝ) (h : X ^ 2 - C a * X + C b = X ^ 2 - C T * X + (C D : ℝ[X])) :
    a = T ∧ b = D := by
  have h0 := congrArg (fun p => Polynomial.coeff p 0) h
  have h1 := congrArg (fun p => Polynomial.coeff p 1) h
  simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X, coeff_C] at h0 h1
  norm_num at h0 h1
  exact ⟨h1, h0⟩

theorem tr (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (Mᵀ * M).trace = M 0 0 ^ 2 + M 0 1 ^ 2 + M 1 0 ^ 2 + M 1 1 ^ 2 := by
  simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring

theorem dt (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (Mᵀ * M).det = (M 0 0 * M 1 1 - M 0 1 * M 1 0) ^ 2 := by
  simp [Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring

theorem hP (M : Matrix (Fin 2) (Fin 2) ℝ) :
    rPlus M ^ 2 = (M 0 0 + M 1 1) ^ 2 + (M 0 1 - M 1 0) ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem hQ (M : Matrix (Fin 2) (Fin 2) ℝ) :
    rMinus M ^ 2 = (M 0 0 - M 1 1) ^ 2 + (M 0 1 + M 1 0) ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem sv_iff (M : Matrix (Fin 2) (Fin 2) ℝ) (s₁ s₂ : ℝ) :
    IsSingularValues M s₁ s₂ ↔ s₂ ≤ s₁ ∧ 0 ≤ s₂ ∧
      s₁ ^ 2 + s₂ ^ 2 = (Mᵀ * M).trace ∧ s₁ ^ 2 * s₂ ^ 2 = (Mᵀ * M).det := by
  unfold IsSingularValues
  rw [charpoly_fin_two, quad]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, coeffs _ _ _ _ h3.symm⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, by rw [h3, h4]⟩

end OMA.P_arxiv_2610_04567

open Matrix OMA.S_arxiv_2610_04567 OMA.P_arxiv_2610_04567 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_04567.main := by
  intro M
  have Pn : 0 ≤ rPlus M := Real.sqrt_nonneg _
  have Qn : 0 ≤ rMinus M := Real.sqrt_nonneg _
  have P2 := hP M
  have Q2 := hQ M
  set P := rPlus M
  set Q := rMinus M
  have hT : ((P + Q) / 2) ^ 2 + |(P - Q) / 2| ^ 2 = (Mᵀ * M).trace := by
    rw [sq_abs, tr]; nlinarith [P2, Q2]
  have hD : ((P + Q) / 2) ^ 2 * |(P - Q) / 2| ^ 2 = (Mᵀ * M).det := by
    rw [sq_abs, dt]
    have : ((P + Q) / 2) ^ 2 * ((P - Q) / 2) ^ 2 = ((P ^ 2 - Q ^ 2) / 4) ^ 2 := by ring
    rw [this, P2, Q2]; ring
  have hle : |(P - Q) / 2| ≤ (P + Q) / 2 := by
    rw [abs_le]; constructor <;> linarith
  refine ⟨(sv_iff M _ _).mpr ⟨hle, abs_nonneg _, hT, hD⟩, fun s₁ s₂ hs => ?_⟩
  obtain ⟨h21, h2n, hsT, hsD⟩ := (sv_iff M s₁ s₂).mp hs
  set t₁ := (P + Q) / 2
  set t₂ := |(P - Q) / 2|
  have t2n : 0 ≤ t₂ := abs_nonneg _
  have s1n : 0 ≤ s₁ := h2n.trans h21
  have t1n : 0 ≤ t₁ := t2n.trans hle
  have hprod : s₁ * s₂ = t₁ * t₂ := by
    have e : (s₁ * s₂) ^ 2 = (t₁ * t₂) ^ 2 := by rw [mul_pow, mul_pow, hsD, hD]
    exact (pow_left_inj₀ (mul_nonneg s1n h2n) (mul_nonneg t1n t2n) two_ne_zero).mp e
  have hsum : s₁ + s₂ = t₁ + t₂ := by
    have e : (s₁ + s₂) ^ 2 = (t₁ + t₂) ^ 2 := by nlinarith [hsT, hT, hprod]
    exact (pow_left_inj₀ (by linarith) (by linarith) two_ne_zero).mp e
  have hdiff : s₁ - s₂ = t₁ - t₂ := by
    have e : (s₁ - s₂) ^ 2 = (t₁ - t₂) ^ 2 := by nlinarith [hsT, hT, hprod]
    exact (pow_left_inj₀ (by linarith) (by linarith) two_ne_zero).mp e
  refine ⟨by linarith, by linarith, ?_⟩
  rw [hsum]
  show (P + Q) / 2 + |(P - Q) / 2| = max P Q
  rcases le_total P Q with h | h
  · rw [max_eq_right h, abs_of_nonpos (by linarith)]; ring
  · rw [max_eq_left h, abs_of_nonneg (by linarith)]; ring
