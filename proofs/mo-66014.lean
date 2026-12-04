import OMAStatements.S_mo_66014
import Mathlib

namespace OMA.X_mo_66014

open OMA.S_mo_66014 Finset
open scoped InnerProductSpace

lemma coordinate_norm (d : ℕ) (i : Fin d) : ‖coordinateBasis d i‖ = 1 :=
  (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.norm_eq_one i

lemma sum_abs_coordinates (d : ℕ) (x : Space d) :
    ∑ i : Fin d, |(coordinateBasis d).repr x i| ≤ Real.sqrt d * ‖x‖ := by
  have h₁ : (∑ i : Fin d, |(coordinateBasis d).repr x i| ^ 2) = ‖x‖ ^ 2 := by
    change (∑ i : Fin d, |(EuclideanSpace.basisFun (Fin d) ℝ).repr x i| ^ 2) = ‖x‖ ^ 2
    simpa only [OrthonormalBasis.repr_apply_apply, Real.norm_eq_abs] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_sq_norm_inner_right x
  have h₂ := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin d))
    (fun i => |(coordinateBasis d).repr x i|) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, h₁] at h₂
  apply (sq_le_sq₀ (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), mul_comm]
  exact h₂

lemma basis_op_bound {d : ℕ} (A : Space d →L[ℝ] Space d) (ε : ℝ) (hε : 0 ≤ ε)
    (hb : ∀ i, ‖A (coordinateBasis d i)‖ ≤ ε) : ‖A‖ ≤ Real.sqrt d * ε := by
  apply A.opNorm_le_bound (by positivity)
  intro x
  have hsum : A x = ∑ i : Fin d, (coordinateBasis d).repr x i • A (coordinateBasis d i) := by
    calc
      _ = A (∑ i : Fin d, (coordinateBasis d).repr x i • coordinateBasis d i) :=
        congrArg A ((coordinateBasis d).sum_repr x).symm
      _ = _ := by simp only [map_sum, map_smul]
  calc
    ‖A x‖ ≤ ∑ i : Fin d, ‖(coordinateBasis d).repr x i • A (coordinateBasis d i)‖ := by
      rw [hsum]
      exact norm_sum_le _ _
    _ ≤ ∑ i : Fin d, |(coordinateBasis d).repr x i| * ε := by
      apply sum_le_sum
      intro i _
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hb i) (abs_nonneg _)
    _ = (∑ i : Fin d, |(coordinateBasis d).repr x i|) * ε := (sum_mul _ _ _).symm
    _ ≤ (Real.sqrt d * ‖x‖) * ε := mul_le_mul_of_nonneg_right (sum_abs_coordinates d x) hε
    _ = (Real.sqrt d * ε) * ‖x‖ := mul_right_comm _ _ _

lemma interpolate_apply {d : ℕ} (obs : Fin d → Space d) (i : Fin d) :
    interpolate obs (coordinateBasis d i) = obs i := by
  unfold interpolate
  exact (coordinateBasis d).constr_basis ℝ obs i

end OMA.X_mo_66014

open OMA.S_mo_66014 OMA.X_mo_66014 ContinuousLinearMap

theorem OMA.solution : type_of% @OMA.S_mo_66014.main := by
  intro d ε T f hε hT _ hf
  let A := interpolate (fun i => f (coordinateBasis d i))
  let B := A - T
  have hb : ∀ i, ‖B (coordinateBasis d i)‖ ≤ ε := by
    intro i
    change ‖A (coordinateBasis d i) - T (coordinateBasis d i)‖ ≤ ε
    rw [show A (coordinateBasis d i) = f (coordinateBasis d i) from interpolate_apply _ _,
      norm_sub_rev]
    simpa only [coordinate_norm, mul_one] using hf (coordinateBasis d i)
  have hbound := basis_op_bound B ε hε hb
  change adjoint ((1 / 2 : ℝ) • (A + adjoint A)) = (1 / 2 : ℝ) • (A + adjoint A) ∧
    ‖(1 / 2 : ℝ) • (A + adjoint A) - T‖ ≤ Real.sqrt d * ε
  constructor
  · simp [add_comm]
  · have he : (1 / 2 : ℝ) • (A + adjoint A) - T = (1 / 2 : ℝ) • (B + adjoint B) := by
      simp only [B, map_sub, hT]
      module
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
    have ht := norm_add_le B (adjoint B)
    rw [LinearIsometryEquiv.norm_map] at ht
    linarith
