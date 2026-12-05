import OMAStatements.S_mo_236606
import Mathlib

/-!
# Secular determinant reduction for a two-level diagonal perturbation

We prove `OMA.S_mo_236606.main` by expressing `D` as `d₁ • 1 + (d₂ - d₁) • (U * Uᵀ)`,
conjugating `t • 1 - (A + D)` by the orthogonal matrix `Q`, factoring out
`diagonal (fun i => t - d₁ - a i)`, and applying the Weinstein–Aronszajn identity
`Matrix.det_one_add_mul_comm`.
-/

namespace OMA.P_mo_236606

open Matrix Polynomial

private lemma eval_charpoly_eq_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (t : ℝ) :
    M.charpoly.eval t = (t • (1 : Matrix ι ι ℝ) - M).det := by
  have hmap : M.charpoly.eval t =
      ((Polynomial.evalRingHom t).mapMatrix M.charmatrix).det := by
    change (Polynomial.evalRingHom t) M.charmatrix.det = _
    exact RingHom.map_det (Polynomial.evalRingHom t) M.charmatrix
  rw [hmap]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix_apply,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.diagonal_apply,
    Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_C]
  by_cases hij : i = j <;> simp [hij]

private lemma two_level_diag_decomp (m r : ℕ) (d₁ d₂ : ℝ) :
    fromBlocks (d₁ • (1 : Matrix (Fin m) (Fin m) ℝ)) 0 0
        (d₂ • (1 : Matrix (Fin r) (Fin r) ℝ)) =
      d₁ • (1 : Matrix (OMA.S_mo_236606.Index m r) (OMA.S_mo_236606.Index m r) ℝ) +
        (d₂ - d₁) •
          ((fromRows (0 : Matrix (Fin m) (Fin r) ℝ) (1 : Matrix (Fin r) (Fin r) ℝ)) *
            (fromRows (0 : Matrix (Fin m) (Fin r) ℝ) (1 : Matrix (Fin r) (Fin r) ℝ))ᵀ) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · simp [Matrix.one_apply]
  · simp
  · simp
  · have hsum : (∑ x : Fin r, (if i = x then (1 : ℝ) else 0) *
        (if j = x then (1 : ℝ) else 0)) = if i = j then 1 else 0 := by
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, Finset.sum_eq_single i]
        · simp
        · intro x _ hx
          simp [Ne.symm hx]
        · simp
      · rw [if_neg hij, Finset.sum_eq_zero]
        intro x _
        by_cases hix : i = x
        · subst hix
          simp [Ne.symm hij]
        · simp [hix]
    simp only [fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply, Sum.inr.injEq,
      smul_eq_mul, Matrix.add_apply, Matrix.mul_apply, fromRows_apply_inr, transpose_apply, hsum]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij]

private lemma solution_aux : type_of% @OMA.S_mo_236606.main := by
  intro m r Q a d₁ d₂ t hQTQ hQQT _ha _hd hl
  dsimp only
  set A : Matrix (OMA.S_mo_236606.Index m r) (OMA.S_mo_236606.Index m r) ℝ :=
    Q * diagonal a * Qᵀ
  set U : Matrix (OMA.S_mo_236606.Index m r) (Fin r) ℝ :=
    fromRows (0 : Matrix (Fin m) (Fin r) ℝ) (1 : Matrix (Fin r) (Fin r) ℝ)
  set D : Matrix (OMA.S_mo_236606.Index m r) (OMA.S_mo_236606.Index m r) ℝ :=
    fromBlocks (d₁ • (1 : Matrix (Fin m) (Fin m) ℝ)) 0 0
      (d₂ • (1 : Matrix (Fin r) (Fin r) ℝ))
  set W : Matrix (OMA.S_mo_236606.Index m r) (Fin r) ℝ := Qᵀ * U
  let l : OMA.S_mo_236606.Index m r → ℝ := fun i => t - d₁ - a i
  have hD : D = d₁ • (1 : Matrix (OMA.S_mo_236606.Index m r) (OMA.S_mo_236606.Index m r) ℝ) +
      (d₂ - d₁) • (U * Uᵀ) := two_level_diag_decomp m r d₁ d₂
  have hdetQ : Qᵀ.det * Q.det = 1 := by
    rw [← Matrix.det_mul, hQTQ, Matrix.det_one]
  have hconj : (t • (1 : Matrix (OMA.S_mo_236606.Index m r) (OMA.S_mo_236606.Index m r) ℝ) -
      (A + D)).det =
      (Qᵀ * (t • (1 : Matrix (OMA.S_mo_236606.Index m r) (OMA.S_mo_236606.Index m r) ℝ) -
        (A + D)) * Q).det := by
    rw [Matrix.det_mul, Matrix.det_mul]
    calc
      (t • (1 : Matrix (OMA.S_mo_236606.Index m r) (OMA.S_mo_236606.Index m r) ℝ) - (A + D)).det
          = (Qᵀ.det * Q.det) *
              (t • (1 : Matrix (OMA.S_mo_236606.Index m r) (OMA.S_mo_236606.Index m r) ℝ) -
                (A + D)).det := by
            rw [hdetQ, one_mul]
      _ = Qᵀ.det *
            (t • (1 : Matrix (OMA.S_mo_236606.Index m r) (OMA.S_mo_236606.Index m r) ℝ) -
              (A + D)).det * Q.det := by ring
  have hQ_eq : Qᵀ * (t • (1 : Matrix (OMA.S_mo_236606.Index m r) (OMA.S_mo_236606.Index m r) ℝ) -
      (A + D)) * Q =
      diagonal l - (d₂ - d₁) • (W * Wᵀ) := by
    have hA : Qᵀ * A * Q = diagonal a := by
      dsimp [A]
      calc
        Qᵀ * (Q * diagonal a * Qᵀ) * Q
            = (Qᵀ * Q) * diagonal a * (Qᵀ * Q) := by simp only [Matrix.mul_assoc]
        _ = 1 * diagonal a * 1 := by rw [hQTQ]
        _ = diagonal a := by simp
    have hU : Qᵀ * ((d₂ - d₁) • (U * Uᵀ)) * Q = (d₂ - d₁) • (W * Wᵀ) := by
      dsimp [W]
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
      simp only [Matrix.mul_assoc]
    have hdiag : Qᵀ * (t • (1 : Matrix (OMA.S_mo_236606.Index m r)
          (OMA.S_mo_236606.Index m r) ℝ)) * Q -
        (diagonal a + Qᵀ * (d₁ • (1 : Matrix (OMA.S_mo_236606.Index m r)
          (OMA.S_mo_236606.Index m r) ℝ)) * Q) = diagonal l := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQTQ]
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQTQ]
      ext i j
      by_cases hij : i = j
      · simp [hij, l, Matrix.diagonal]; ring
      · simp [hij, Matrix.diagonal]
    rw [hD, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_add, Matrix.add_mul, hA, hU]
    rw [← sub_sub, ← hdiag]
    abel
  let lInv : OMA.S_mo_236606.Index m r → ℝ := fun i => (l i)⁻¹
  have hdiag_inv : diagonal l * diagonal lInv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [diagonal_apply_eq, one_apply_eq, lInv]
      exact mul_inv_cancel₀ (hl i)
    · simp [hij]
  have hfactor : diagonal l - (d₂ - d₁) • (W * Wᵀ) =
      diagonal l * (1 + (-((d₂ - d₁) • (diagonal lInv * W))) * Wᵀ) := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.smul_mul, Matrix.mul_smul]
    have hassoc : diagonal l * (diagonal lInv * W * Wᵀ) = W * Wᵀ := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hdiag_inv, Matrix.one_mul]
    rw [hassoc, ← sub_eq_add_neg]
  rw [eval_charpoly_eq_det, hconj, hQ_eq, hfactor, Matrix.det_mul, Matrix.det_diagonal]
  rw [Matrix.det_one_add_mul_comm]
  congr 2
  rw [Matrix.mul_neg, Matrix.mul_smul, ← sub_eq_add_neg, Matrix.mul_assoc]

end OMA.P_mo_236606

theorem OMA.solution : type_of% @OMA.S_mo_236606.main := OMA.P_mo_236606.solution_aux
