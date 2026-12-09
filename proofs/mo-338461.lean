import OMAStatements.S_mo_338461
namespace OMA.S_mo_338461

theorem ext_of_sphere {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (S : Set E) (c : E) (r : ℝ)
    (hS : S ⊆ Metric.sphere c r) : (convexHull ℝ S).extremePoints ℝ = S := by
  apply le_antisymm extremePoints_convexHull_subset
  intro x hx
  rw [mem_extremePoints]
  have hball : convexHull ℝ S ⊆ Metric.closedBall c r :=
    convexHull_min (hS.trans Metric.sphere_subset_closedBall) (convex_closedBall c r)
  refine ⟨subset_convexHull ℝ S hx, fun y hy z hz hxyz => ?_⟩
  by_cases hyz : y = z
  · subst hyz
    rw [openSegment_same] at hxyz
    exact ⟨hxyz.symm, hxyz.symm⟩
  · exfalso
    have h1 := (strictConvex_closedBall ℝ c r).openSegment_subset (hball hy) (hball hz) hyz hxyz
    have hr : r ≠ 0 := by
      rintro rfl
      exact hyz (by have ay := hball hy; have az := hball hz; simp_all)
    rw [interior_closedBall c hr] at h1
    exact (Metric.mem_ball.mp h1).ne (Metric.mem_sphere.mp (hS hx))

end OMA.S_mo_338461

open OMA.S_mo_338461 in
theorem OMA.solution : type_of% @OMA.S_mo_338461.main := by
  intro ι 𝕜 E _ _ _ _ _ _ α lam
  have hsub : X (𝕜 := 𝕜) α lam ⊆ Metric.sphere (-rho (𝕜 := 𝕜) α) ‖lam + rho (𝕜 := 𝕜) α‖ := by
    intro y hy
    rw [Metric.mem_sphere, dist_eq_norm, sub_neg_eq_add]
    induction hy with
    | refl => rfl
    | tail _ hbc ih =>
      obtain ⟨⟨i, rfl⟩, -, -⟩ := hbc
      rw [← ih]
      unfold dot
      rw [sub_add_cancel, LinearIsometryEquiv.norm_map]
  exact ⟨hsub, ext_of_sphere _ _ _ hsub⟩
