import OMAStatements.S_mo_66014
import Mathlib

open OMA.S_mo_66014

lemma OMA.aux_basis_norm (d : ℕ) (i : Fin d) : ‖coordinateBasis d i‖ = 1 := by
  unfold coordinateBasis
  rw [OrthonormalBasis.coe_toBasis]
  exact (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 i

lemma OMA.aux_interp (d : ℕ) (obs : Fin d → Space d) (i : Fin d) :
    interpolate obs (coordinateBasis d i) = obs i := by
  unfold interpolate
  rw [LinearMap.coe_toContinuousLinearMap']
  exact Module.Basis.constr_basis _ _ _ _

lemma OMA.aux_sum (d : ℕ) (v : Space d) : (∑ i, |v i|) ≤ Real.sqrt d * ‖v‖ := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_mul (by positivity)]
  apply Real.le_sqrt_of_sq_le
  have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d))) (f := fun i => |v i|)
  simpa [Real.norm_eq_abs] using h

lemma OMA.aux_repr (d : ℕ) (v : Space d) : v = ∑ i, v i • coordinateBasis d i := by
  have h := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v
  simp only [EuclideanSpace.basisFun_repr] at h
  unfold coordinateBasis
  rw [OrthonormalBasis.coe_toBasis]
  exact h.symm

lemma OMA.aux_bound (d : ℕ) (ε : ℝ) (hε : 0 ≤ ε) (D : Space d →L[ℝ] Space d)
    (hD : ∀ i, ‖D (coordinateBasis d i)‖ ≤ ε) : ‖D‖ ≤ Real.sqrt d * ε := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => ?_)
  have hv : D v = ∑ i, v i • D (coordinateBasis d i) := by
    conv_lhs => rw [OMA.aux_repr d v]
    simp only [map_sum, map_smul]
  rw [hv]
  calc ‖∑ i, v i • D (coordinateBasis d i)‖
      ≤ ∑ i, ‖v i • D (coordinateBasis d i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, |v i| * ε := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hD i) (abs_nonneg _)
    _ = (∑ i, |v i|) * ε := by rw [Finset.sum_mul]
    _ ≤ (Real.sqrt d * ‖v‖) * ε := mul_le_mul_of_nonneg_right (OMA.aux_sum d v) hε
    _ = Real.sqrt d * ε * ‖v‖ := by ring

theorem OMA.solution : type_of% @OMA.S_mo_66014.main := by
  intro d ε T f hε hT _ hf S
  have hS : S = (1 / 2 : ℝ) • (interpolate (fun i => f (coordinateBasis d i))
      + (interpolate (fun i => f (coordinateBasis d i))).adjoint) := rfl
  have hD : ‖interpolate (fun i => f (coordinateBasis d i)) - T‖ ≤ Real.sqrt d * ε := by
    apply OMA.aux_bound d ε hε
    intro i
    rw [ContinuousLinearMap.sub_apply, OMA.aux_interp]
    have h := hf (coordinateBasis d i)
    rw [OMA.aux_basis_norm, mul_one] at h
    rwa [norm_sub_rev]
  generalize interpolate (fun i => f (coordinateBasis d i)) = E at hS hD
  refine ⟨?_, ?_⟩
  · rw [hS]
    simp [map_add, add_comm]
  · have hST : S - T = (1 / 2 : ℝ) • ((E - T) + ContinuousLinearMap.adjoint (E - T)) := by
      rw [hS, map_sub, hT]
      module
    rw [hST, norm_smul]
    calc ‖(1 / 2 : ℝ)‖ * ‖(E - T) + ContinuousLinearMap.adjoint (E - T)‖
        ≤ (1 / 2) * (‖E - T‖ + ‖ContinuousLinearMap.adjoint (E - T)‖) := by
          rw [Real.norm_of_nonneg (by norm_num)]
          exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
      _ = ‖E - T‖ := by
          rw [LinearIsometryEquiv.norm_map]
          ring
      _ ≤ Real.sqrt d * ε := hD
