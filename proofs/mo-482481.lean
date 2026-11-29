import OMAStatements.S_mo_482481
import Mathlib

namespace OMA.P_mo_482481
open Polynomial Matrix

variable {K : Type} [Field K]

/-- The matrix of `X ↦ A * X - X * A` in the standard basis of matrix units. -/
def adMat {n : ℕ} (A : Matrix (Fin n) (Fin n) K) : Matrix (Fin n × Fin n) (Fin n × Fin n) K :=
  Matrix.of fun p q => (if p.2 = q.2 then A p.1 q.1 else 0) - (if p.1 = q.1 then A q.2 p.2 else 0)

/-- Coordinates in the standard basis are the entries. -/
lemma std_repr {F : Type} [Field F] {n : ℕ} (M : Matrix (Fin n) (Fin n) F) (p : Fin n × Fin n) :
    (Matrix.stdBasis F (Fin n) (Fin n)).repr M p = M p.1 p.2 := by
  simp [Matrix.stdBasis]

/-- `det (c + Aᵀ) = ∏ (c + λ j)` over the polynomial ring. -/
lemma det_scalar_add {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (ev : Fin n → K)
    (h : A.charpoly = ∏ i, (X - C (ev i))) (c : K[X]) :
    (Matrix.scalar (Fin n) c + Aᵀ.map C).det = ∏ j, (c + C (ev j)) := by
  have e : (Aᵀ.map C).charpoly.eval (-c) = (Matrix.scalar (Fin n) (-c) - Aᵀ.map C).det :=
    Matrix.eval_charpoly _ _
  rw [Matrix.charpoly_map, Matrix.charpoly_transpose, h, Polynomial.map_prod] at e
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_prod,
    eval_sub, eval_X, eval_C] at e
  have e2 : Matrix.scalar (Fin n) c + Aᵀ.map C = -(Matrix.scalar (Fin n) (-c) - Aᵀ.map C) := by
    rw [map_neg]
    abel
  rw [e2, Matrix.det_neg, ← e, Fintype.card_fin,
    show ((-1 : K[X]) ^ n) = ∏ _j : Fin n, (-1 : K[X]) by simp, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  ring

lemma charpoly_adMat {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (ev : Fin n → K)
    (h : A.charpoly = ∏ i, (X - C (ev i))) :
    (adMat A).charpoly = ∏ i, ∏ j, (X - C (ev i - ev j)) := by
  let g : K[X] →+* Matrix (Fin n) (Fin n) K[X] :=
    (Polynomial.aeval (R := K) (Matrix.scalar (Fin n) X + Aᵀ.map C)).toRingHom
  have gX : g X = Matrix.scalar (Fin n) X + Aᵀ.map C := by
    simp [g]
  have gC : ∀ a : K, g (C a) = Matrix.scalar (Fin n) (C a) := by
    intro a
    ext i j
    simp [g, Matrix.algebraMap_matrix_apply, Matrix.diagonal_apply]
  have h1 : (adMat A).charmatrix = Matrix.comp _ _ _ _ _ ((charmatrix A).map g) := by
    refine Matrix.ext fun p q => ?_
    obtain ⟨i, j⟩ := p
    obtain ⟨k, l⟩ := q
    show charmatrix (adMat A) (i, j) (k, l) = g (charmatrix A i k) j l
    rw [charmatrix_apply, charmatrix_apply, map_sub, gC]
    by_cases hik : i = k
    · subst hik
      rw [Matrix.diagonal_apply_eq, gX]
      by_cases hjl : j = l
      · subst hjl
        simp [adMat]
        ring
      · simp [adMat, hjl]
    · rw [Matrix.diagonal_apply_ne _ hik, map_zero]
      by_cases hjl : j = l
      · subst hjl
        simp [adMat, hik]
      · simp [adMat, hik, hjl]
  have h2 : (g (charmatrix A).det).det = (((charmatrix A).map g).comp _ _ _ _ K[X]).det :=
    Matrix.det_det _ g
  have h3 : (g (charmatrix A).det).det = ∏ i, (g (X - C (ev i))).det := by
    have hc : (charmatrix A).det = ∏ i, (X - C (ev i)) := h
    rw [hc]
    exact map_prod ((Matrix.detMonoidHom).comp (g : K[X] →* Matrix (Fin n) (Fin n) K[X])) _ _
  have h5 : ∀ i, g (X - C (ev i)) = Matrix.scalar (Fin n) (X - C (ev i)) + Aᵀ.map C := by
    intro i
    rw [map_sub, gX, gC, map_sub]
    abel
  have h4 : ∀ i, (Matrix.scalar (Fin n) (X - C (ev i)) + Aᵀ.map C).det
      = ∏ j, (X - C (ev i - ev j)) := by
    intro i
    rw [det_scalar_add A ev h]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [map_sub]
    ring
  have h6 : (adMat A).charpoly = (charmatrix (adMat A)).det := rfl
  rw [h6, h1, ← h2, h3]
  exact Finset.prod_congr rfl fun i _ => by rw [h5, h4]

end OMA.P_mo_482481

open OMA.P_mo_482481 in
theorem OMA.solution : type_of% @OMA.S_mo_482481.main := by
  intro F K _ _ _ n A ev h
  have hK : (LinearMap.toMatrix (Matrix.stdBasis F (Fin n) (Fin n)) (Matrix.stdBasis F (Fin n) (Fin n))
      (LinearMap.mulLeft F A - LinearMap.mulRight F A)).map (algebraMap F K)
      = adMat (A.map (algebraMap F K)) := by
    refine Matrix.ext fun p q => ?_
    obtain ⟨i, j⟩ := p
    obtain ⟨k, l⟩ := q
    rw [Matrix.map_apply, LinearMap.toMatrix_apply, std_repr, Matrix.stdBasis_eq_single]
    simp only [LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      Matrix.sub_apply, map_sub, adMat, Matrix.of_apply, Matrix.map_apply]
    congr 1
    · by_cases hjl : j = l
      · subst hjl
        simp
      · simp [hjl, Ne.symm hjl, Matrix.mul_apply]
    · by_cases hik : i = k
      · subst hik
        simp
      · simp [hik, Ne.symm hik, Matrix.mul_apply]
  rw [← LinearMap.charpoly_toMatrix _ (Matrix.stdBasis F (Fin n) (Fin n)), ← Matrix.charpoly_map, hK]
  apply charpoly_adMat
  rw [Matrix.charpoly_map]
  exact h
