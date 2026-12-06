import OMAStatements.S_mo_87099
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_87099.main := by
  intro d n A B
  have e1 : (A * Bᵀ) * (A * Bᵀ)ᵀ = A * Bᵀ * B * Aᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]; simp only [Matrix.mul_assoc]
  have e2 : Polynomial.X ^ n * ((A * Bᵀ) * (A * Bᵀ)ᵀ).charpoly =
      Polynomial.X ^ d * (Aᵀ * A * (Bᵀ * B)).charpoly := by
    rw [e1]
    have h := Matrix.charpoly_mul_comm' A (Bᵀ * B * Aᵀ)
    simp only [Fintype.card_fin] at h
    have h3 : (Bᵀ * B * Aᵀ * A).charpoly = (Aᵀ * A * (Bᵀ * B)).charpoly := by
      rw [show Bᵀ * B * Aᵀ * A = (Bᵀ * B) * (Aᵀ * A) by simp only [Matrix.mul_assoc]]
      exact Matrix.charpoly_mul_comm _ _
    rw [← h3, show A * Bᵀ * B * Aᵀ = A * (Bᵀ * B * Aᵀ) by simp only [Matrix.mul_assoc], h]
  refine ⟨e1, e2, fun μ hμ => ?_⟩
  have h := congrArg (Polynomial.eval μ) e2
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at h
  have hn : μ ^ n ≠ 0 := pow_ne_zero _ hμ
  have hd : μ ^ d ≠ 0 := pow_ne_zero _ hμ
  simp only [Polynomial.IsRoot.def]
  constructor
  · intro hr; rw [hr, mul_zero] at h; exact (mul_eq_zero.1 h.symm).resolve_left hd
  · intro hr; rw [hr, mul_zero] at h; exact (mul_eq_zero.1 h).resolve_left hn
