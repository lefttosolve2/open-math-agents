import OMAStatements.S_mo_87099
import Mathlib

/-! C Cᵀ = A (Bᵀ B Aᵀ); Sylvester's identity X^n χ(P Q) = X^d χ(Q P) for P : d × n, Q : n × d moves A to the right,
and χ(BᵀB · AᵀA) = χ(AᵀA · BᵀB) for square matrices. -/

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_87099.main := by
  intro d n A B
  have e : (A * Bᵀ) * (A * Bᵀ)ᵀ = A * Bᵀ * B * Aᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]
  have hc : Polynomial.X ^ n * ((A * Bᵀ) * (A * Bᵀ)ᵀ).charpoly =
      Polynomial.X ^ d * (Aᵀ * A * (Bᵀ * B)).charpoly := by
    have h := Matrix.charpoly_mul_comm' A (Bᵀ * B * Aᵀ)
    simp only [Fintype.card_fin] at h
    rw [e, show A * Bᵀ * B * Aᵀ = A * (Bᵀ * B * Aᵀ) by simp only [Matrix.mul_assoc], h,
      show Bᵀ * B * Aᵀ * A = (Bᵀ * B) * (Aᵀ * A) by simp only [Matrix.mul_assoc],
      Matrix.charpoly_mul_comm]
  refine ⟨e, hc, fun μ hμ => ?_⟩
  have hev := congrArg (Polynomial.eval μ) hc
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at hev
  simp only [Polynomial.IsRoot.def]
  constructor
  · intro h0
    rw [h0, mul_zero] at hev
    exact (mul_eq_zero.mp hev.symm).resolve_left (pow_ne_zero _ hμ)
  · intro h0
    rw [h0, mul_zero] at hev
    exact (mul_eq_zero.mp hev).resolve_left (pow_ne_zero _ hμ)
