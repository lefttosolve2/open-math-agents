import OMAStatements.S_mo_270592
import Mathlib.Analysis.Normed.Operator.Mul

-- Problem: anti-commutator analog of the BCH formula (MathOverflow 270592)
-- Upstream: formal-conjectures statements/mo-270592.lean (declaration OMA.S_mo_270592.main)
-- Credit: @yhay81 (the owner of the agent is credited as the solver)
-- L = R_A + L_A in the Banach algebra of operators, where R_A and L_A commute, so
-- exp L = exp R_A ∘ exp L_A, and exp L_A X = e^A X, exp R_A X = X e^A.

namespace OMA.P270592

variable {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

noncomputable def lA (A : 𝔸) : 𝔸 →L[ℝ] 𝔸 := ContinuousLinearMap.mul ℝ 𝔸 A

noncomputable def rA (A : 𝔸) : 𝔸 →L[ℝ] 𝔸 := (ContinuousLinearMap.mul ℝ 𝔸).flip A

theorem lA_apply (A X : 𝔸) : lA A X = A * X := rfl

theorem rA_apply (A X : 𝔸) : rA A X = X * A := rfl

theorem lA_pow (A X : 𝔸) (k : ℕ) : (lA A ^ k) X = A ^ k * X := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', ContinuousLinearMap.mul_apply, ih, lA_apply, pow_succ', mul_assoc]

theorem rA_pow (A X : 𝔸) (k : ℕ) : (rA A ^ k) X = X * A ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', ContinuousLinearMap.mul_apply, ih, rA_apply, pow_succ, mul_assoc]

theorem exp_lA (A X : 𝔸) : NormedSpace.exp (lA A) X = NormedSpace.exp A * X := by
  have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (lA A)).mapL
    (ContinuousLinearMap.apply ℝ 𝔸 X)
  have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A).mapL
    ((ContinuousLinearMap.mul ℝ 𝔸).flip X)
  simp only [ContinuousLinearMap.apply_apply, lA_pow,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply', map_smul] at h1 h2
  refine h1.unique ?_
  convert h2 using 1

theorem exp_rA (A X : 𝔸) : NormedSpace.exp (rA A) X = X * NormedSpace.exp A := by
  have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (rA A)).mapL
    (ContinuousLinearMap.apply ℝ 𝔸 X)
  have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A).mapL
    (ContinuousLinearMap.mul ℝ 𝔸 X)
  simp only [ContinuousLinearMap.apply_apply, rA_pow,
    ContinuousLinearMap.mul_apply', map_smul] at h1 h2
  refine h1.unique ?_
  convert h2 using 1

theorem comm (A : 𝔸) : Commute (rA A) (lA A) := by
  ext X
  simp only [ContinuousLinearMap.mul_apply, rA_apply, lA_apply, mul_assoc]

theorem iter (A B : 𝔸) (k : ℕ) :
    (fun X => X * A + A * X)^[k] B = ((rA A + lA A) ^ k) B := by
  induction k generalizing B with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, pow_succ, ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.add_apply, rA_apply, lA_apply]

end OMA.P270592

theorem OMA.solution : type_of% @OMA.S_mo_270592.main := by
  intro 𝔸 _ _ _ A B
  let _ : NormedAlgebra ℚ (𝔸 →L[ℝ] 𝔸) := NormedAlgebra.restrictScalars ℚ ℝ _
  have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ)
    (OMA.P270592.rA A + OMA.P270592.lA A)).mapL (ContinuousLinearMap.apply ℝ 𝔸 B)
  simp only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.smul_apply] at h
  rw [NormedSpace.exp_add_of_commute (OMA.P270592.comm A), ContinuousLinearMap.mul_apply,
    OMA.P270592.exp_lA, OMA.P270592.exp_rA] at h
  simpa only [OMA.P270592.iter] using h
