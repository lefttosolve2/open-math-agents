import OMAStatements.S_mo_66014

open scoped BigOperators

namespace MO66014Proof

open OMA.S_mo_66014

lemma main_proof : type_of% @OMA.S_mo_66014.main := by
  intro d ε T f hε hTadj _ happrox
  dsimp only
  set E : Space d →L[ℝ] Space d := interpolate (fun i => f (coordinateBasis d i))
  set S : Space d →L[ℝ] Space d := (1 / 2 : ℝ) • (E + E.adjoint)
  have hSadj : S.adjoint = S := by
    simp only [S, map_smul, map_add, ContinuousLinearMap.adjoint_adjoint, add_comm]
  refine ⟨hSadj, ?_⟩
  have hET : ‖E - T‖ ≤ Real.sqrt d * ε := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have hv_decomp : v = ∑ i : Fin d, v.ofLp i • coordinateBasis d i := by
      have := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v
      simpa [coordinateBasis] using this.symm
    have hE_apply : ∀ i : Fin d, E (coordinateBasis d i) = f (coordinateBasis d i) := fun i => by
      simp [E, interpolate, Module.Basis.constr_basis]
    have hdiff : (E - T) v = ∑ i : Fin d, v.ofLp i • (f (coordinateBasis d i) - T (coordinateBasis d i)) := by
      conv_lhs => rw [hv_decomp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, ContinuousLinearMap.sub_apply, hE_apply]
    have hnorm_e : ∀ i : Fin d, ‖coordinateBasis d i‖ = 1 := fun i =>
      (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 i
    have hstep1 : ‖(E - T) v‖ ≤ ∑ i : Fin d, |v.ofLp i| * ε := by
      rw [hdiff]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_smul, Real.norm_eq_abs, norm_sub_rev]
      have hbi := happrox (coordinateBasis d i)
      rw [hnorm_e i, mul_one] at hbi
      exact mul_le_mul_of_nonneg_left hbi (abs_nonneg _)
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin d))
      (fun i => |v.ofLp i|) (fun _ => (1 : ℝ))
    have hnorm_v : Real.sqrt (∑ i : Fin d, |v.ofLp i| ^ 2) = ‖v‖ := by
      have hsq : ∑ i : Fin d, |v.ofLp i| ^ 2 = ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ => by rw [sq_abs, Real.norm_eq_abs, sq_abs]
      rw [hsq, Real.sqrt_sq (norm_nonneg v)]
    have hones : Real.sqrt (∑ _i : Fin d, (1 : ℝ) ^ 2) = Real.sqrt d := by
      simp
    have hsum_v : ∑ i : Fin d, |v.ofLp i| ≤ ‖v‖ * Real.sqrt d := by
      rw [hnorm_v, hones] at hcs
      simpa [mul_one] using hcs
    calc ‖(E - T) v‖ ≤ ∑ i : Fin d, |v.ofLp i| * ε := hstep1
      _ = (∑ i : Fin d, |v.ofLp i|) * ε := (Finset.sum_mul _ _ _).symm
      _ ≤ (‖v‖ * Real.sqrt d) * ε := mul_le_mul_of_nonneg_right hsum_v hε
      _ = Real.sqrt d * ε * ‖v‖ := by ring
  have hST : S - T = (1 / 2 : ℝ) • ((E - T) + (E - T).adjoint) := by
    simp only [S, map_sub, hTadj]
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.add_apply]
    module
  change ‖S - T‖ ≤ Real.sqrt d * ε
  rw [hST, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have htri : ‖(E - T) + (E - T).adjoint‖ ≤ ‖E - T‖ + ‖(E - T).adjoint‖ := norm_add_le _ _
  have hadj_norm : ‖(E - T).adjoint‖ = ‖E - T‖ := ContinuousLinearMap.adjoint.norm_map (E - T)
  linarith

end MO66014Proof

theorem OMA.solution : type_of% @OMA.S_mo_66014.main :=
  MO66014Proof.main_proof
