import OMAStatements.S_mo_236606
import Mathlib

namespace Mo236606

open Matrix Polynomial OMA.S_mo_236606

theorem main' (m r : ℕ) (Q : Matrix (Index m r) (Index m r) ℝ) (a : Index m r → ℝ)
    (d₁ d₂ t : ℝ) (hQ2 : Q * Qᵀ = 1) (hl : ∀ i, t - d₁ - a i ≠ 0) :
    let A := Q * diagonal a * Qᵀ
    let D := fromBlocks (d₁ • (1 : Matrix (Fin m) (Fin m) ℝ)) 0 0
      (d₂ • (1 : Matrix (Fin r) (Fin r) ℝ))
    let U := fromRows (0 : Matrix (Fin m) (Fin r) ℝ) (1 : Matrix (Fin r) (Fin r) ℝ)
    let W := Qᵀ * U
    let l := fun i => t - d₁ - a i
    (A + D).charpoly.eval t = (∏ i, l i) *
      det (1 - (d₂-d₁) • (Wᵀ * diagonal (fun i => (l i)⁻¹) * W)) := by
  intro A D U W l
  have hUU : U * Uᵀ = fromBlocks (0 : Matrix (Fin m) (Fin m) ℝ) 0 0
      (1 : Matrix (Fin r) (Fin r) ℝ) := by
    show fromRows (0 : Matrix (Fin m) (Fin r) ℝ) 1
      * (fromRows (0 : Matrix (Fin m) (Fin r) ℝ) 1)ᵀ = _
    rw [transpose_fromRows, fromRows_mul_fromCols]
    simp
  have h1 : (1 : Matrix (Index m r) (Index m r) ℝ)
      = fromBlocks (1 : Matrix (Fin m) (Fin m) ℝ) 0 0 (1 : Matrix (Fin r) (Fin r) ℝ) :=
    fromBlocks_one.symm
  have hD : D = d₁ • (1 : Matrix (Index m r) (Index m r) ℝ) + (d₂ - d₁) • (U * Uᵀ) := by
    rw [hUU, h1, fromBlocks_smul, fromBlocks_smul, fromBlocks_add]
    simp only [smul_zero, add_zero, ← add_smul, add_sub_cancel]
    rfl
  have hL : diagonal l = (t - d₁) • (1 : Matrix (Index m r) (Index m r) ℝ) - diagonal a := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [l]
    · simp [hij]
  have hQW : Q * W = U := by
    show Q * (Qᵀ * U) = U
    rw [← Matrix.mul_assoc, hQ2, Matrix.one_mul]
  have hWQ : Wᵀ * Qᵀ = Uᵀ := by
    rw [← Matrix.transpose_mul, hQW]
  have e3 : Matrix.scalar (Index m r) t = t • (1 : Matrix (Index m r) (Index m r) ℝ) := by
    rw [Matrix.smul_one_eq_diagonal]
    rfl
  have hkey : Matrix.scalar (Index m r) t - (A + D)
      = Q * (diagonal l - (d₂ - d₁) • (W * Wᵀ)) * Qᵀ := by
    have e1 : Q * (diagonal l - (d₂ - d₁) • (W * Wᵀ)) * Qᵀ
        = Q * diagonal l * Qᵀ - (d₂ - d₁) • ((Q * W) * (Wᵀ * Qᵀ)) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
      simp only [Matrix.mul_assoc]
    have e2 : Q * diagonal l * Qᵀ
        = (t - d₁) • (1 : Matrix (Index m r) (Index m r) ℝ) - A := by
      rw [hL, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        hQ2]
    rw [e1, e2, hQW, hWQ, hD, e3]
    module
  have hdetQ : Q.det * Q.det = 1 := by
    have h := congrArg Matrix.det hQ2
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    exact h
  have hLinv : diagonal l * diagonal (fun i => (l i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have h : (fun i => l i * (l i)⁻¹) = fun _ => (1:ℝ) := by
      funext i
      exact mul_inv_cancel₀ (hl i)
    rw [h, Matrix.diagonal_one]
  have hfact : diagonal l - (d₂ - d₁) • (W * Wᵀ)
      = diagonal l * (1 - ((d₂ - d₁) • (diagonal (fun i => (l i)⁻¹) * W)) * Wᵀ) := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hLinv, Matrix.one_mul]
  have e5 : Wᵀ * ((d₂ - d₁) • (diagonal (fun i => (l i)⁻¹) * W))
      = (d₂ - d₁) • (Wᵀ * diagonal (fun i => (l i)⁻¹) * W) := by
    rw [Matrix.mul_smul, Matrix.mul_assoc]
  rw [Matrix.eval_charpoly, hkey, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hfact,
    Matrix.det_mul, Matrix.det_diagonal, Matrix.det_one_sub_mul_comm, e5, mul_right_comm, hdetQ,
    one_mul]

end Mo236606

theorem OMA.solution : type_of% @OMA.S_mo_236606.main := fun m r Q a d₁ d₂ t _ hQ2 _ _ hl => Mo236606.main' m r Q a d₁ d₂ t hQ2 hl
