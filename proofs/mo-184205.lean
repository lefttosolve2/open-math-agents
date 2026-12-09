import OMAStatements.S_mo_184205

open OMA.S_mo_184205
open MeasureTheory InnerProductSpace Laplacian
open scoped ContDiff

namespace OMA.P_mo_184205

lemma directional {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (hf : ContDiff ℝ ∞ f) (v : EuclideanSpace ℝ (Fin m)) :
    iteratedFDeriv ℝ 2 f 0 ![v,v] =
      iteratedDeriv 2 (fun t : ℝ => f (t • v)) 0 := by
  let g : ℝ →L[ℝ] EuclideanSpace ℝ (Fin m) := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have hcomp : (fun t : ℝ => f (t • v)) = f ∘ g := by
    ext t
    rfl
  rw [hcomp, iteratedDeriv_eq_iteratedFDeriv,
    g.iteratedFDeriv_comp_right hf 0 (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)]
  simp only [map_zero, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  ext j
  fin_cases j <;> simp [g]

end OMA.P_mo_184205

open OMA.P_mo_184205

theorem OMA.solution : type_of% @OMA.S_mo_184205.main := by
  intro m hm r hr
  rintro ⟨C,hC⟩
  let E := EuclideanSpace ℝ (Fin m)
  let f : E → ℝ := fun x => (‖x‖ ^ 2)^2 - r^2 * ‖x‖^2
  have hs : ContDiff ℝ ∞ (fun x : E => ‖x‖^2) := contDiff_norm_sq ℝ
  have hf : ContDiff ℝ ∞ f := (hs.pow 2).sub (contDiff_const.mul hs)
  have h := hC f hf
  have hz : (fun u : Metric.sphere (0 : E) 1 => f (r • (u : E)) - f 0) =
      fun _ => (0 : ℝ) := by
    funext u
    have hu : ‖(u : E)‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
    simp [f, norm_smul, Real.norm_of_nonneg hr.le, hu]
    ring
  rw [hz, integral_zero, mul_zero] at h
  let b := EuclideanSpace.basisFun (Fin m) ℝ
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f b] at h
  change (∑ i : Fin m, iteratedFDeriv ℝ 2 f 0 ![b i,b i]) = 0 at h
  have hterm (i : Fin m) : iteratedFDeriv ℝ 2 f 0 ![b i,b i] = -(r^2 * 2) := by
    rw [directional f hf]
    have hpoly : (fun t : ℝ => f (t • b i)) = fun t : ℝ => t^4 - r^2 * t^2 := by
      funext t
      simp [f, norm_smul, b.norm_eq_one, Real.norm_eq_abs]
      ring
    rw [hpoly, iteratedDeriv_fun_sub (by fun_prop) (by fun_prop),
      iteratedDeriv_const_mul_field]
    norm_num [iteratedDeriv_fun_pow_zero]
  simp_rw [hterm] at h
  simp at h
  rcases h with h | h
  · exact (Nat.ne_of_gt hm) h
  · exact (ne_of_gt hr) h
