import OMAStatements.S_mo_66014
import Mathlib

/-!
# Proof for mo-66014: Recovering a symmetric linear map from a nonlinear approximation

Let `E` be the linear interpolation mapping each coordinate basis vector `e_i` to `f (e_i)`.
For any `v = ∑ i, v_i e_i` in `EuclideanSpace ℝ (Fin d)`, Cauchy-Schwarz gives
`∑ i, |v_i| ≤ √d * ‖v‖`, and since `‖f (e_i) - T (e_i)‖ ≤ ε * ‖e_i‖ = ε`, we obtain
`‖E - T‖ ≤ √d * ε`. Symmetrizing `S = (1 / 2) • (E + E†)` preserves self-adjointness and
satisfies `S - T = (1 / 2) • ((E - T) + (E - T)†)` because `T† = T`, whence
`‖S - T‖ ≤ ‖E - T‖ ≤ √d * ε`.
-/

namespace OMA.P_mo_66014

open OMA.S_mo_66014

lemma estimate_sub_norm_le (d : ℕ) (ε : ℝ) (T : Space d →L[ℝ] Space d)
    (f : Space d → Space d) (hε : 0 ≤ ε)
    (hf : ∀ v, ‖T v - f v‖ ≤ ε * ‖v‖) :
    ‖interpolate (fun i => f (coordinateBasis d i)) - T‖ ≤ Real.sqrt d * ε := by
  set E := interpolate (fun i => f (coordinateBasis d i))
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Real.sqrt_nonneg _) hε) fun v => ?_
  have hE_basis : ∀ i : Fin d, E (coordinateBasis d i) = f (coordinateBasis d i) := fun i => by
    change ((coordinateBasis d).constr ℝ (fun i => f (coordinateBasis d i))) (coordinateBasis d i) = _
    exact (coordinateBasis d).constr_basis ℝ _ i
  have hv_repr : ∑ i : Fin d, v i • coordinateBasis d i = v :=
    (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v
  have h_apply :
      (E - T) v = ∑ i : Fin d, v i • (f (coordinateBasis d i) - T (coordinateBasis d i)) := by
    conv_lhs => rw [← hv_repr]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, ContinuousLinearMap.coe_sub', Pi.sub_apply, hE_basis i]
  have h_pt : ∀ i : Fin d, ‖f (coordinateBasis d i) - T (coordinateBasis d i)‖ ≤ ε := fun i => by
    have hnorm : ‖coordinateBasis d i‖ = 1 := (EuclideanSpace.basisFun (Fin d) ℝ).norm_eq_one i
    rw [norm_sub_rev]
    simpa [hnorm] using hf (coordinateBasis d i)
  have h_cs : (∑ i : Fin d, |v i|) ^ 2 ≤ (d : ℝ) * ‖v‖ ^ 2 := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
      (fun _ => (1 : ℝ)) (fun i => |v i|)
    simpa [EuclideanSpace.real_norm_sq_eq, sq_abs] using hsq
  have h_sum_abs : ∑ i : Fin d, |v i| ≤ Real.sqrt d * ‖v‖ := by
    have h1 : ∑ i : Fin d, |v i| ≤ Real.sqrt ((d : ℝ) * ‖v‖ ^ 2) :=
      Real.le_sqrt_of_sq_le h_cs
    rwa [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (norm_nonneg v)] at h1
  calc
    ‖(E - T) v‖
        = ‖∑ i : Fin d, v i • (f (coordinateBasis d i) - T (coordinateBasis d i))‖ := by
          rw [h_apply]
    _ ≤ ∑ i : Fin d, ‖v i • (f (coordinateBasis d i) - T (coordinateBasis d i))‖ :=
          norm_sum_le _ _
    _ = ∑ i : Fin d, |v i| * ‖f (coordinateBasis d i) - T (coordinateBasis d i)‖ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ i : Fin d, |v i| * ε := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact mul_le_mul_of_nonneg_left (h_pt i) (abs_nonneg _)
    _ = (∑ i : Fin d, |v i|) * ε := (Finset.sum_mul _ _ _).symm
    _ ≤ (Real.sqrt d * ‖v‖) * ε :=
          mul_le_mul_of_nonneg_right h_sum_abs hε
    _ = Real.sqrt d * ε * ‖v‖ := by ring

end OMA.P_mo_66014

theorem OMA.solution : type_of% @OMA.S_mo_66014.main := by
  intro d ε T f hε hT_adj _hT_norm hf
  dsimp only
  set E := OMA.S_mo_66014.interpolate (fun i => f (OMA.S_mo_66014.coordinateBasis d i))
  set S := OMA.S_mo_66014.reconstruct (fun i => f (OMA.S_mo_66014.coordinateBasis d i))
  have hS_adj : S.adjoint = S := by
    change ((1 / 2 : ℝ) • (E + E.adjoint)).adjoint = (1 / 2 : ℝ) • (E + E.adjoint)
    rw [map_smulₛₗ, starRingEnd_apply, star_trivial, map_add,
      ContinuousLinearMap.adjoint_adjoint, add_comm]
  refine ⟨hS_adj, ?_⟩
  have hS_sub : S - T = (1 / 2 : ℝ) • ((E - T) + (E - T).adjoint) := by
    change (1 / 2 : ℝ) • (E + E.adjoint) - T = (1 / 2 : ℝ) • ((E - T) + (E - T).adjoint)
    rw [map_sub, hT_adj]
    module
  have hE_bound : ‖E - T‖ ≤ Real.sqrt d * ε :=
    OMA.P_mo_66014.estimate_sub_norm_le d ε T f hε hf
  calc
    ‖S - T‖ = ‖(1 / 2 : ℝ) • ((E - T) + (E - T).adjoint)‖ := by rw [hS_sub]
    _ = (1 / 2 : ℝ) * ‖(E - T) + (E - T).adjoint‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    _ ≤ (1 / 2 : ℝ) * (‖E - T‖ + ‖(E - T).adjoint‖) := by
          gcongr
          exact norm_add_le _ _
    _ = ‖E - T‖ := by
          rw [LinearIsometryEquiv.norm_map]
          ring
    _ ≤ Real.sqrt d * ε := hE_bound
