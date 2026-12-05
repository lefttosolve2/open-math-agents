import OMAStatements.S_mo_433840
import Mathlib

/-!
# Algebraic Galois-cohomology obstruction for the norm-one torus `U(1)` over `ℝ` (MathOverflow 433840)

We verify that `-1 : ℂ` satisfies `z * (star z)⁻¹ = 1` (the cocycle identity for the complex
Galois action `z ↦ 1 / conj(z)`), and cannot be a coboundary `b⁻¹ * (star b)⁻¹ = -1` for any
nonzero `b : ℂ`, since `b * star b = b.re ^ 2 + b.im ^ 2 ≥ 0 ≠ -1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_433840.main := by
  refine ⟨?_, ?_⟩
  · simp
  · intro b _ heq
    have hmul : b * star b = -1 := by
      have hinv : (b * star b)⁻¹ = -1 := by
        calc (b * star b)⁻¹ = (star b)⁻¹ * b⁻¹ := mul_inv_rev b (star b)
          _ = b⁻¹ * (star b)⁻¹ := mul_comm _ _
          _ = -1 := heq
      calc b * star b = ((b * star b)⁻¹)⁻¹ := (inv_inv _).symm
        _ = (-1 : ℂ)⁻¹ := by rw [hinv]
        _ = -1 := by norm_num
    have hre := congrArg Complex.re hmul
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      mul_neg, sub_neg_eq_add, Complex.neg_re, Complex.one_re] at hre
    nlinarith
