import OMAStatements.S_mo_41808
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_41808.main := by
  open Matrix Unitary in
  intro n M hM
  dsimp only
  let h := hM.isHermitian
  let U := h.eigenvectorUnitary
  let V : Matrix (Fin n) (Fin n) ℝ := U
  let D : Matrix (Fin n) (Fin n) ℝ := diagonal (Real.sqrt ∘ h.eigenvalues)
  let E := diagonal h.eigenvalues
  have hD : D.PosSemidef := posSemidef_diagonal_iff.2 fun _ => Real.sqrt_nonneg _
  have hDD : D * D = E := by
    simp only [D,E,diagonal_mul_diagonal]
    congr 1
    funext i
    exact Real.mul_self_sqrt (hM.eigenvalues_nonneg i)
  have hDt : D.transpose = D := by simp [D]
  have hUt : V.transpose = star V := by
    ext i j
    simp [Matrix.conjTranspose_apply]
  have hU : star V * V = 1 :=
    coe_star_mul_self U
  have hM' : M = V * E * star V := by
    simpa [conjStarAlgAut_apply,U,V,E] using h.spectral_theorem
  change (V * D) * (V * D).transpose = M ∧
    (V * D * star V).PosSemidef ∧ (V * D * star V) * (V * D * star V) = M
  refine ⟨?_,?_,?_⟩
  · rw [transpose_mul,hDt,hUt,mul_assoc,← mul_assoc D,hDD,← mul_assoc,← hM']
  · have hh := hD.mul_mul_conjTranspose_same V
    simpa [Matrix.star_eq_conjTranspose,mul_assoc] using hh
  · simp only [mul_assoc]
    rw [← mul_assoc (star V) V,hU,one_mul,← mul_assoc D D,hDD,← mul_assoc,← hM']
