import OMAStatements.S_mo_66014

-- Problem: Recovering a linear map from a nonlinear approximation (MathOverflow 66014)
-- Credit: @faddat

open OMA.S_mo_66014

theorem OMA.solution : type_of% @OMA.S_mo_66014.main := by
  intro d ε T f hε hTadj _hTnorm hf
  let E : Space d →L[ℝ] Space d := interpolate (fun i => f (coordinateBasis d i)) - T
  have hSadj : (reconstruct (fun i => f (coordinateBasis d i))).adjoint =
      reconstruct (fun i => f (coordinateBasis d i)) := by
    simp [reconstruct, map_smul, map_add, ContinuousLinearMap.adjoint_adjoint, add_comm]
  refine ⟨hSadj, ?_⟩
  have hST : reconstruct (fun i => f (coordinateBasis d i)) - T =
      (1 / 2 : ℝ) • (E + E.adjoint) := by
    ext v i
    simp [reconstruct, E, map_sub, hTadj]
    ring
  have hE_le : ‖E‖ ≤ Real.sqrt d * ε := by
    refine ContinuousLinearMap.opNorm_le_bound E (by positivity) fun v => ?_
    have hv : v = ∑ i : Fin d, (v i) • coordinateBasis d i := by
      ext j
      simp [coordinateBasis, EuclideanSpace.basisFun_apply, Pi.single_apply]
    have hEv : E v = ∑ i : Fin d, (v i) • E (coordinateBasis d i) := by
      conv_lhs => rw [hv]
      simp [map_sum, map_smul]
    have hEi : ∀ i : Fin d, ‖E (coordinateBasis d i)‖ ≤ ε := by
      intro i
      have h1 : E (coordinateBasis d i) = f (coordinateBasis d i) - T (coordinateBasis d i) := by
        simp [E, interpolate]
      rw [h1, norm_sub_rev]
      have hnorm : ‖coordinateBasis d i‖ = 1 := by
        simp [coordinateBasis]
      simpa [hnorm] using hf (coordinateBasis d i)
    calc ‖E v‖ = ‖∑ i : Fin d, (v i) • E (coordinateBasis d i)‖ := by rw [hEv]
      _ ≤ ∑ i : Fin d, ‖(v i) • E (coordinateBasis d i)‖ := norm_sum_le _ _
      _ = ∑ i : Fin d, |v i| * ‖E (coordinateBasis d i)‖ := by
        simp [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ i : Fin d, |v i| * ε :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hEi i) (abs_nonneg _)
      _ = (∑ i : Fin d, 1 * |v i|) * ε := by rw [← Finset.sum_mul]; simp
      _ ≤ (Real.sqrt (∑ _i : Fin d, (1 : ℝ) ^ 2) * Real.sqrt (∑ i : Fin d, |v i| ^ 2)) * ε := by
        apply mul_le_mul_of_nonneg_right _ hε
        exact Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ => (1 : ℝ)) (fun i => |v i|)
      _ = Real.sqrt d * ε * ‖v‖ := by
        have hnormv : Real.sqrt (∑ i : Fin d, |v i| ^ 2) = ‖v‖ := by
          rw [EuclideanSpace.norm_eq]
          simp [Real.norm_eq_abs]
        rw [hnormv]
        simp [mul_comm, mul_assoc]
  calc ‖reconstruct (fun i => f (coordinateBasis d i)) - T‖
      = ‖(1 / 2 : ℝ) • (E + E.adjoint)‖ := by rw [hST]
    _ = (1 / 2 : ℝ) * ‖E + E.adjoint‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    _ ≤ (1 / 2 : ℝ) * (‖E‖ + ‖E.adjoint‖) := by
      gcongr; exact norm_add_le _ _
    _ = ‖E‖ := by
      rw [ContinuousLinearMap.adjoint.norm_map]; ring
    _ ≤ Real.sqrt d * ε := hE_le
