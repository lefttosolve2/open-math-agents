import OMAStatements.S_mo_292309
import Mathlib

open OMA.S_mo_292309
open scoped ComplexOrder Matrix

namespace OMA.S_mo_292309.Aux

lemma nonneg_re {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ (Mᴴ * M).trace.re := by
  have h := (Matrix.posSemidef_conjTranspose_mul_self M).trace_nonneg
  exact (Complex.le_def.1 h).1

lemma L1 {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A * B).trace.re ≤ (1 / 2) * (A * A).trace.re + (1 / 2) * (B * B).trace.re := by
  have hD : (A - B)ᴴ = A - B := by
    rw [Matrix.conjTranspose_sub, hA.eq, hB.eq]
  have h := nonneg_re (A - B)
  rw [hD] at h
  have e : ((A - B) * (A - B)).trace
      = (A * A).trace - (A * B).trace - (B * A).trace + (B * B).trace := by
    simp only [mul_sub, sub_mul, Matrix.trace_sub]
    ring
  rw [e, Matrix.trace_mul_comm B A] at h
  simp only [Complex.add_re, Complex.sub_re] at h
  linarith

lemma L2 {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ((A * B) * (A * B)).trace.re ≤ (A * A * (B * B)).trace.re := by
  have hC : (A * B - B * A)ᴴ = -(A * B - B * A) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hA.eq, hB.eq]
    abel
  have h := nonneg_re (A * B - B * A)
  rw [hC, neg_mul, Matrix.trace_neg, Complex.neg_re] at h
  have t1 : (B * A * (B * A)).trace = (A * B * (A * B)).trace := by
    have := Matrix.trace_mul_comm (B * A * B) A
    simp only [Matrix.mul_assoc] at this ⊢
    exact this
  have t2 : (A * B * (B * A)).trace = (A * A * (B * B)).trace := by
    have := Matrix.trace_mul_comm (A * B * B) A
    simp only [Matrix.mul_assoc] at this ⊢
    exact this
  have t3 : (B * A * (A * B)).trace = (A * A * (B * B)).trace := by
    have := Matrix.trace_mul_comm (B * A * A) B
    have h2 := Matrix.trace_mul_comm (A * A * B) B
    simp only [Matrix.mul_assoc] at this h2 ⊢
    rw [this]
    have := Matrix.trace_mul_comm (A * A) (B * B)
    simp only [Matrix.mul_assoc] at this
    exact this.symm ▸ rfl
  have e : ((A * B - B * A) * (A * B - B * A)).trace
      = (A * B * (A * B)).trace - (A * B * (B * A)).trace
        - (B * A * (A * B)).trace + (B * A * (B * A)).trace := by
    simp only [mul_sub, sub_mul, Matrix.trace_sub]
    ring
  rw [e, t1, t2, t3] at h
  simp only [Complex.add_re, Complex.sub_re] at h
  linarith

end OMA.S_mo_292309.Aux

theorem OMA.solution : type_of% @OMA.S_mo_292309.main := by
  intro n A B hA hB
  refine ⟨?_, ?_⟩
  · simpa [pow_two] using Aux.L1 A B hA hB
  · have h2 := Aux.L2 A B hA hB
    have hA2 : (A * A).IsHermitian := by
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_mul, hA.eq]
    have hB2 : (B * B).IsHermitian := by
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_mul, hB.eq]
    have h1 := Aux.L1 (A * A) (B * B) hA2 hB2
    have e4A : A ^ 4 = A * A * (A * A) := by
      simp only [pow_succ, pow_zero, one_mul, Matrix.mul_assoc]
    have e4B : B ^ 4 = B * B * (B * B) := by
      simp only [pow_succ, pow_zero, one_mul, Matrix.mul_assoc]
    rw [e4A, e4B, pow_two]
    linarith
