import OMAStatements.S_mo_407314
import Mathlib

/-!
Disproof of the statement mo-407314. For the linear action of GL_2(R) on the punctured plane no
family of norms with a uniform constant C exists: the matrix g = diag(1, C + 1) fixes the point
x = (1, 0), its derivative at x is g itself, and g maps eta = (0, 1) to (C + 1) eta, so the bound
would give (C + 1) * N x eta ≤ C * N x eta with N x eta > 0.

The lemma `transitive` is not used in the disproof; it records that the action is transitive.
-/

namespace OMA.P_mo_407314

lemma fderiv_mulVec (A : Matrix (Fin 2) (Fin 2) ℝ) (x η : Fin 2 → ℝ) :
    fderiv ℝ (fun z : Fin 2 → ℝ => Matrix.mulVec A z) x η = Matrix.mulVec A η := by
  have h : (fun z : Fin 2 → ℝ => Matrix.mulVec A z)
      = ⇑(LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)) := by
    funext z
    simp
  rw [h, ContinuousLinearMap.fderiv]
  simp

lemma exists_gl (v : Fin 2 → ℝ) (hv : v ≠ 0) :
    ∃ g : Matrix.GeneralLinearGroup (Fin 2) ℝ, Matrix.mulVec g.1 ![1, 0] = v := by
  have hd : (!![v 0, -v 1; v 1, v 0] : Matrix (Fin 2) (Fin 2) ℝ).det = v 0 ^ 2 + v 1 ^ 2 := by
    rw [Matrix.det_fin_two]
    simp
    ring
  have hdet : IsUnit (!![v 0, -v 1; v 1, v 0] : Matrix (Fin 2) (Fin 2) ℝ).det := by
    rw [isUnit_iff_ne_zero, hd]
    intro h0
    apply hv
    have h1 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have h2 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    ext i
    fin_cases i <;> simp [h1, h2]
  refine ⟨Matrix.nonsingInvUnit _ hdet, ?_⟩
  change Matrix.mulVec (!![v 0, -v 1; v 1, v 0] : Matrix (Fin 2) (Fin 2) ℝ) ![1, 0] = v
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Not needed for the disproof: the action of the general linear group on the punctured plane
is transitive, so the example is one of the kind the question is about. -/
lemma transitive (x y : Fin 2 → ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ g : Matrix.GeneralLinearGroup (Fin 2) ℝ, Matrix.mulVec g.1 x = y := by
  obtain ⟨a, ha⟩ := exists_gl x hx
  obtain ⟨b, hb⟩ := exists_gl y hy
  subst ha
  subst hb
  refine ⟨b * a⁻¹, ?_⟩
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel_right]

end OMA.P_mo_407314

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_407314.main) := by
  rintro ⟨N, hN, C, hC, h⟩
  have e1 : (![1, 0] : Fin 2 → ℝ) ≠ 0 := by
    intro h0
    have := congrFun h0 0
    simp at this
  have e2 : (![0, 1] : Fin 2 → ℝ) ≠ 0 := by
    intro h0
    have := congrFun h0 1
    simp at this
  have hdet : IsUnit (!![1, 0; 0, C + 1] : Matrix (Fin 2) (Fin 2) ℝ).det := by
    rw [isUnit_iff_ne_zero, Matrix.det_fin_two]
    simp
    positivity
  have hfix : (![1, 0] : Fin 2 → ℝ)
      = Matrix.mulVec (!![1, 0; 0, C + 1] : Matrix (Fin 2) (Fin 2) ℝ) ![1, 0] := by
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hmove : Matrix.mulVec (!![1, 0; 0, C + 1] : Matrix (Fin 2) (Fin 2) ℝ) ![0, 1]
      = (C + 1) • (![0, 1] : Fin 2 → ℝ) := by
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have key := h (Matrix.nonsingInvUnit _ hdet) ⟨![1, 0], e1⟩ ⟨![1, 0], e1⟩ hfix ![0, 1]
  rw [OMA.P_mo_407314.fderiv_mulVec] at key
  change N ⟨![1, 0], e1⟩ (Matrix.mulVec (!![1, 0; 0, C + 1] : Matrix (Fin 2) (Fin 2) ℝ) ![0, 1])
    ≤ C * N ⟨![1, 0], e1⟩ ![0, 1] at key
  rw [hmove, map_smul_eq_mul, Real.norm_of_nonneg (by positivity)] at key
  have hpos : 0 < N ⟨![1, 0], e1⟩ ![0, 1] := by
    rcases (apply_nonneg (N ⟨![1, 0], e1⟩) ![0, 1]).lt_or_eq with hlt | heq
    · exact hlt
    · exact absurd (hN _ _ heq.symm) e2
  nlinarith
