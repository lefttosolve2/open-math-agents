import OMAStatements.S_mo_412537
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

-- An orthogonal A with det A = -1 has -A ∈ SO₃, and A x = (-A)(R x) for the rotation R by π
-- about an axis perpendicular to x (R x = -x).

namespace OMA.P412537

/-- The rotation by `π` about the axis `(-b, a, 0)`, for `a² + b² ≠ 0`. -/
noncomputable def rot (a b : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(b ^ 2 - a ^ 2) / (a ^ 2 + b ^ 2), -(2 * a * b) / (a ^ 2 + b ^ 2), 0;
     -(2 * a * b) / (a ^ 2 + b ^ 2), (a ^ 2 - b ^ 2) / (a ^ 2 + b ^ 2), 0;
     0, 0, -1]

theorem rot_mem (a b : ℝ) (h : a ^ 2 + b ^ 2 ≠ 0) :
    rot a b ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rot, Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp <;> ring
  · rw [Matrix.det_fin_three]
    simp [rot]
    field_simp
    ring

theorem rot_apply (x : Fin 3 → ℝ) (h : x 0 ^ 2 + x 1 ^ 2 ≠ 0) :
    (rot (x 0) (x 1)).mulVec x = -x := by
  ext i
  fin_cases i <;> simp [rot, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    field_simp <;> ring

/-- The rotation by `π` about the first axis. -/
def rot0 : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, -1, 0; 0, 0, -1]

theorem rot0_mem : rot0 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [rot0, Matrix.mul_apply, Fin.sum_univ_three]
  · rw [Matrix.det_fin_three]
    simp [rot0]

theorem flip (x : Fin 3 → ℝ) :
    ∃ R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, R.mulVec x = -x := by
  by_cases h : x 0 ^ 2 + x 1 ^ 2 = 0
  · have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    refine ⟨rot0, rot0_mem, ?_⟩
    ext i
    fin_cases i <;> simp [rot0, Matrix.mulVec, dotProduct, Fin.sum_univ_three, h0, h1]
  · exact ⟨_, rot_mem _ _ h, rot_apply x h⟩

end OMA.P412537

open OMA.P412537 in
theorem OMA.solution : type_of% @OMA.S_mo_412537.main := by
  intro S hS A hA x hx
  have hAT : A * A.transpose = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).1 hA
  have hdet : A.det * A.det = 1 := by
    have := congrArg Matrix.det hAT
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
  rcases mul_self_eq_one_iff.1 hdet with h1 | h1
  · exact hS A ⟨hA, h1⟩ x hx
  · have hneg : -A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
      rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
      refine ⟨?_, ?_⟩
      · rw [Matrix.transpose_neg, neg_mul_neg, hAT]
      · rw [Matrix.det_neg, h1]
        norm_num
    obtain ⟨R, hR, hRx⟩ := flip x
    have := hS (-A) hneg _ (hS R hR x hx)
    rwa [hRx, Matrix.mulVec_neg, Matrix.neg_mulVec, neg_neg] at this
