import OMAStatements.S_mo_66014
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_66014.main := by
  intro d ε T f hε hT hT1 hf S
  have hbasis : ∀ i, OMA.S_mo_66014.coordinateBasis d i = EuclideanSpace.basisFun (Fin d) ℝ i := by
    intro i
    simp [OMA.S_mo_66014.coordinateBasis]
  have hnorm : ∀ i, ‖OMA.S_mo_66014.coordinateBasis d i‖ = 1 := by
    intro i
    rw [hbasis]
    exact (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 i
  obtain ⟨E, hE⟩ : ∃ E : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
      E = OMA.S_mo_66014.interpolate (fun i => f (OMA.S_mo_66014.coordinateBasis d i)) :=
    ⟨_, rfl⟩
  have hEi : ∀ i, E (OMA.S_mo_66014.coordinateBasis d i)
      = f (OMA.S_mo_66014.coordinateBasis d i) := by
    intro i
    rw [hE]
    simp [OMA.S_mo_66014.interpolate]
  have hS : S = (1/2 : ℝ) • (E + ContinuousLinearMap.adjoint E) := by
    rw [hE]
    rfl
  have hDe : ∀ i, ‖(E - T) (OMA.S_mo_66014.coordinateBasis d i)‖ ≤ ε := by
    intro i
    rw [ContinuousLinearMap.sub_apply, hEi, ← norm_neg, neg_sub]
    have h := hf (OMA.S_mo_66014.coordinateBasis d i)
    rwa [hnorm, mul_one] at h
  have hD : ‖E - T‖ ≤ Real.sqrt d * ε := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => ?_)
    have h2 : ∀ i, (OMA.S_mo_66014.coordinateBasis d).repr v i = v i := by
      intro i
      simp [OMA.S_mo_66014.coordinateBasis]
    have hv : ∑ i, v i • OMA.S_mo_66014.coordinateBasis d i = v := by
      have h1 := (OMA.S_mo_66014.coordinateBasis d).sum_repr v
      rw [← h1]
      exact Finset.sum_congr rfl (fun i _ => by rw [h1, h2 i])
    have h3 : ‖(E - T) (∑ i, v i • OMA.S_mo_66014.coordinateBasis d i)‖ ≤ ∑ i, |v i| * ε := by
      rw [map_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
      rw [map_smul, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hDe i) (abs_nonneg _)
    rw [hv] at h3
    have h4 : ∑ i, |v i| ≤ Real.sqrt d * ‖v‖ := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |v i|) (fun _ => (1:ℝ))
      simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, sq_abs] at hcs
      have hn : ‖v‖ ^ 2 = ∑ i, (v i)^2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
        exact Finset.sum_congr rfl (fun i _ => by rw [Real.norm_eq_abs, sq_abs])
      have h5 : (∑ i, |v i|)^2 ≤ (Real.sqrt d * ‖v‖)^2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), hn, mul_comm]
        exact hcs
      have h6 := Real.sqrt_le_sqrt h5
      rwa [Real.sqrt_sq (Finset.sum_nonneg fun i _ => abs_nonneg _),
        Real.sqrt_sq (by positivity)] at h6
    calc ‖(E - T) v‖ ≤ ∑ i, |v i| * ε := h3
      _ = (∑ i, |v i|) * ε := by rw [Finset.sum_mul]
      _ ≤ (Real.sqrt d * ‖v‖) * ε := mul_le_mul_of_nonneg_right h4 hε
      _ = Real.sqrt d * ε * ‖v‖ := by ring
  refine ⟨?_, ?_⟩
  · rw [hS, map_smulₛₗ, map_add, ContinuousLinearMap.adjoint_adjoint, add_comm]
    simp
  · have e : S - T = (1/2 : ℝ) • ((E - T) + ContinuousLinearMap.adjoint (E - T)) := by
      rw [hS, map_sub, hT]
      module
    rw [e]
    calc ‖(1/2 : ℝ) • ((E - T) + ContinuousLinearMap.adjoint (E - T))‖
        = 1/2 * ‖(E - T) + ContinuousLinearMap.adjoint (E - T)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      _ ≤ 1/2 * (‖E - T‖ + ‖ContinuousLinearMap.adjoint (E - T)‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
      _ = ‖E - T‖ := by
          rw [LinearIsometryEquiv.norm_map]
          ring
      _ ≤ Real.sqrt d * ε := hD
