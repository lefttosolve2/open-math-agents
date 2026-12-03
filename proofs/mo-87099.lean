import OMAStatements.S_mo_87099
import Mathlib

open Matrix in
theorem OMA.W210.aux87099 (d n : ℕ) (A B : Matrix (Fin d) (Fin n) ℝ) :
    Polynomial.X ^ n * ((A * Bᵀ) * (A * Bᵀ)ᵀ).charpoly =
      Polynomial.X ^ d * (Aᵀ * A * (Bᵀ * B)).charpoly := by
  have h1 : (A * Bᵀ) * (A * Bᵀ)ᵀ = A * (Bᵀ * B * Aᵀ) := by
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  have h2 := Matrix.charpoly_mul_comm' A (Bᵀ * B * Aᵀ)
  simp only [Fintype.card_fin] at h2
  rw [h1, h2, Matrix.mul_assoc, Matrix.charpoly_mul_comm]

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_87099.main := by
  intro d n A B
  have hc := OMA.W210.aux87099 d n A B
  refine ⟨by simp [Matrix.transpose_mul, Matrix.mul_assoc], hc, ?_⟩
  intro μ hμ
  have he := congrArg (Polynomial.eval μ) hc
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at he
  have hn : μ ^ n ≠ 0 := pow_ne_zero _ hμ
  have hd : μ ^ d ≠ 0 := pow_ne_zero _ hμ
  simp only [Polynomial.IsRoot.def]
  constructor
  · intro h; rw [h, mul_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left hd
  · intro h; rw [h, mul_zero] at he
    exact (mul_eq_zero.mp he).resolve_left hn
