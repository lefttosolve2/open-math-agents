import OMAStatements.S_mo_376462

-- Reduction mo-376462.R1 of Minimum number of distinct triangles for tesselating the sphere
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_376462_R1

open OMA.S_mo_376462
open Set Metric
open scoped RealInnerProductSpace Topology

/-- Find finite vertex sets whose directional support reaches the inner sphere, with a
uniform bound on the number of triangular facet shapes. -/
def H1 : Prop := ∃ k : ℕ, ∀ ε : ℝ, 0 < ε → ε < 1 →
  ∃ S : Finset E3,
    (∀ v ∈ S, ‖v‖ ≤ 1 + ε) ∧
    (∀ u : E3, ‖u‖ = 1 → ∃ v ∈ S, 1 - ε ≤ ⟪u, v⟫) ∧
    (∀ F : Set E3, IsFacet (convexHull ℝ (S : Set E3)) F → IsTriangleSet F) ∧
    ∃ T : Finset (Set E3), T.card ≤ k ∧
      ∀ F : Set E3, IsFacet (convexHull ℝ (S : Set E3)) F →
        ∃ G ∈ T, ∃ f : E3 ≃ᵢ E3, f '' F = G

/-- Radial control of both sides of the Hausdorff distance for a convex body. -/
def H2 : Prop := ∀ (K : Set E3) (ε : ℝ), 0 ≤ ε → ε < 1 →
  IsCompact K → Convex ℝ K →
  closedBall 0 (1 - ε) ⊆ K → K ⊆ closedBall 0 (1 + ε) →
  hausdorffDist (frontier K) (sphere 0 1) ≤ ε

private theorem radial_norm {x : E3} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg x)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private theorem dist_same_ray {u : E3} (hu : ‖u‖ = 1) (a b : ℝ) :
    dist (a • u) (b • u) = |a - b| := by
  rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, hu, mul_one]

private theorem ray_frontier {K : Set E3} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hK₀ : K ∈ 𝓝 (0 : E3)) {u : E3} (hu : u ≠ 0) :
    0 < gauge K u ∧ (gauge K u)⁻¹ • u ∈ frontier K := by
  have habs : Absorbent ℝ K := absorbent_nhds_zero hK₀
  have hb := NormedSpace.isVonNBounded_of_isBounded ℝ hK.isBounded
  have hpos : 0 < gauge K u := (gauge_pos habs hb).mpr hu
  refine ⟨hpos, (gauge_eq_one_iff_mem_frontier hconv hK₀).mp ?_⟩
  rw [gauge_smul_of_nonneg (inv_nonneg.mpr hpos.le), smul_eq_mul, inv_mul_cancel₀ hpos.ne']

theorem radial_bound : H2 := by
  intro K ε hε hε₁ hK hconv hinner houter
  have hr : 0 < 1 - ε := sub_pos.mpr hε₁
  have hin : ball (0 : E3) (1 - ε) ⊆ interior K :=
    interior_maximal (ball_subset_closedBall.trans hinner) isOpen_ball
  have hK₀ : K ∈ 𝓝 (0 : E3) :=
    Filter.mem_of_superset (ball_mem_nhds 0 hr) (ball_subset_closedBall.trans hinner)
  have hnorm : ∀ x ∈ frontier K, 1 - ε ≤ ‖x‖ ∧ ‖x‖ ≤ 1 + ε := by
    intro x hx
    refine ⟨le_of_not_gt (fun hn => hx.2 (hin (mem_ball_zero_iff.mpr hn))), ?_⟩
    exact mem_closedBall_zero_iff.mp (houter (hK.isClosed.closure_eq ▸ hx.1))
  apply hausdorffDist_le_of_mem_dist hε
  · intro x hx
    obtain ⟨hxlow, hxhigh⟩ := hnorm x hx
    have hpos : 0 < ‖x‖ := hr.trans_le hxlow
    let u : E3 := ‖x‖⁻¹ • x
    have hu : ‖u‖ = 1 := radial_norm (norm_pos_iff.mp hpos)
    have hxu : ‖x‖ • u = x := by
      dsimp [u]
      rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    refine ⟨u, mem_sphere_zero_iff_norm.mpr hu, ?_⟩
    have hdist : dist x u = |‖x‖ - 1| := by
      simpa only [hxu, one_smul] using dist_same_ray hu ‖x‖ 1
    rw [hdist]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro u hu
    have hu₁ := mem_sphere_zero_iff_norm.mp hu
    have hu₀ : u ≠ 0 := by
      intro hzero
      simp [hzero] at hu₁
    obtain ⟨hpos, hx⟩ := ray_frontier hK hconv hK₀ hu₀
    let t : ℝ := (gauge K u)⁻¹
    have ht : 0 ≤ t := inv_nonneg.mpr hpos.le
    have htu : ‖t • u‖ = t := by rw [norm_smul_of_nonneg ht, hu₁, mul_one]
    obtain ⟨hlo, hhi⟩ := hnorm (t • u) hx
    rw [htu] at hlo hhi
    refine ⟨t • u, hx, ?_⟩
    have hdist : dist u (t • u) = |1 - t| := by
      simpa only [one_smul] using dist_same_ray hu₁ 1 t
    rw [hdist]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem inner_ball_of_support (S : Finset E3) {r : ℝ}
    (hs : ∀ u : E3, ‖u‖ = 1 → ∃ v ∈ S, r ≤ ⟪u, v⟫) :
    closedBall (0 : E3) r ⊆ convexHull ℝ (S : Set E3) := by
  intro x hx
  have hK := S.finite_toSet.isCompact_convexHull ℝ
  have hnormx := mem_closedBall_zero_iff.mp hx
  by_contra hnot
  obtain ⟨l, a, hlt, hax⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hK.isClosed hnot
  let y : E3 := (InnerProductSpace.toDual ℝ E3).symm l
  have hly (z : E3) : ⟪y, z⟫ = l z := InnerProductSpace.toDual_symm_apply
  have hey : y ≠ 0 := by
    intro hy
    obtain ⟨u, hu⟩ := (NormedSpace.sphere_nonempty (x := (0 : E3)) (r := 1)).mpr zero_le_one
    obtain ⟨v, hv, _⟩ := hs u (mem_sphere_zero_iff_norm.mp hu)
    have hlv := hlt v (subset_convexHull ℝ (S : Set E3) hv)
    rw [← hly, hy, inner_zero_left] at hlv hax
    exact (lt_asymm hlv hax)
  have hny : 0 < ‖y‖ := norm_pos_iff.mpr hey
  obtain ⟨v, hv, huv⟩ := hs (‖y‖⁻¹ • y) (radial_norm hey)
  rw [real_inner_smul_left, hly, ← div_eq_inv_mul] at huv
  have hlv := hlt v (subset_convexHull ℝ (S : Set E3) hv)
  have hupper : l x ≤ r * ‖y‖ := by
    rw [← hly, mul_comm]
    exact (real_inner_le_norm y x).trans (mul_le_mul_of_nonneg_left hnormx hny.le)
  exact (not_lt_of_ge ((le_div_iff₀ hny).mp huv)) ((hlv.trans hax).trans_le hupper)

theorem main : H1 → H2 → type_of% @OMA.S_mo_376462.main := by
  intro h₁ h₂
  obtain ⟨k, hk⟩ := h₁
  refine ⟨k, fun ε hε => ?_⟩
  let δ : ℝ := min ε (1 / 2)
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have hδ₁ : δ < 1 := (min_le_right ε (1 / 2 : ℝ)).trans_lt (by norm_num)
  obtain ⟨S, hnorm, hs, hf, hT⟩ := hk δ hδ hδ₁
  have hc := convex_convexHull ℝ (S : Set E3)
  have hK := S.finite_toSet.isCompact_convexHull ℝ
  have hin := inner_ball_of_support S hs
  have hout : convexHull ℝ (S : Set E3) ⊆ closedBall 0 (1 + δ) :=
    convexHull_min (fun x hx => mem_closedBall_zero_iff.mpr (hnorm x hx)) (convex_closedBall ..)
  have hne : (interior (convexHull ℝ (S : Set E3))).Nonempty :=
    (nonempty_ball.mpr (sub_pos.mpr hδ₁)).mono
      (interior_maximal (ball_subset_closedBall.trans hin) isOpen_ball)
  exact ⟨S, hne, hf, (h₂ _ _ hδ.le hδ₁ hK hc hin hout).trans (min_le_left _ _), hT⟩

/-- On finite convex hulls, the directional inequalities exactly characterize boundary
approximation at a tolerance below one. -/
theorem vertex_support_iff (S : Finset E3) {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε < 1)
    (hne : (interior (convexHull ℝ (S : Set E3))).Nonempty) :
    hausdorffDist (frontier (convexHull ℝ (S : Set E3))) (sphere 0 1) ≤ ε ↔
      (∀ v ∈ S, ‖v‖ ≤ 1 + ε) ∧
      (∀ u : E3, ‖u‖ = 1 → ∃ v ∈ S, 1 - ε ≤ ⟪u, v⟫) := by
  let K := convexHull ℝ (S : Set E3)
  change hausdorffDist (frontier K) (sphere 0 1) ≤ ε ↔ _
  have hc : Convex ℝ K := convex_convexHull ℝ _
  have hK : IsCompact K := S.finite_toSet.isCompact_convexHull ℝ
  constructor
  · intro hHD
    have hUniv : K ≠ univ := by
      obtain ⟨b, hb⟩ := hK.isBounded.subset_closedBall (0 : E3)
      obtain ⟨x, hx⟩ := (NormedSpace.sphere_nonempty (x := (0 : E3))
        (r := max b 0 + 1)).mpr (by positivity)
      intro heq
      have hxK : x ∈ K := heq ▸ mem_univ x
      have hnorm := mem_sphere_zero_iff_norm.mp hx
      have hnorm' := mem_closedBall_zero_iff.mp (hb hxK)
      linarith [le_max_left b 0]
    have hFsub : frontier K ⊆ K := by
      simpa only [hK.isClosed.closure_eq] using (frontier_subset_closure : frontier K ⊆ closure K)
    have hF := hK.of_isClosed_subset isClosed_frontier hFsub
    have hFne := nonempty_frontier_iff.mpr ⟨hne.mono interior_subset, hUniv⟩
    have hU := isCompact_sphere (0 : E3) 1
    have hUne := (NormedSpace.sphere_nonempty (x := (0 : E3)) (r := 1)).mpr zero_le_one
    have hfin := hausdorffEDist_ne_top_of_nonempty_of_bounded hFne hUne hF.isBounded hU.isBounded
    have hSne : S.Nonempty := by
      by_contra h
      have he := Finset.not_nonempty_iff_eq_empty.mp h
      simp [he] at hne
    have hs : ∀ u : E3, ‖u‖ = 1 → ∃ v ∈ S, 1 - ε ≤ ⟪u, v⟫ := by
      intro u hu
      have hu' := mem_sphere_zero_iff_norm.mpr hu
      obtain ⟨x, hx, hdist⟩ := hF.exists_infDist_eq_dist hFne u
      have hfin' : hausdorffEDist (sphere 0 1) (frontier K) ≠ ⊤ := by
        rwa [hausdorffEDist_comm]
      have hclose := (infDist_le_hausdorffDist_of_mem hu' hfin').trans
        (hausdorffDist_comm.trans_le hHD)
      rw [hdist] at hclose
      have hproj : ⟪u, u - x⟫ ≤ dist u x := by
        simpa only [hu, one_mul, dist_eq_norm] using real_inner_le_norm u (u - x)
      rw [inner_sub_right, real_inner_self_eq_norm_sq, hu] at hproj
      obtain ⟨v, hv, hvmax⟩ := S.exists_max_image (fun y => ⟪u, y⟫) hSne
      have hhull : K ⊆ {y : E3 | ⟪u, y⟫ ≤ ⟪u, v⟫} := by
        apply convexHull_min hvmax
        exact convex_halfSpace_le (innerSL ℝ u).toLinearMap.isLinear _
      refine ⟨v, hv, ?_⟩
      have hvx : ⟪u, x⟫ ≤ ⟪u, v⟫ := hhull (hFsub hx)
      linarith
    refine ⟨?_, hs⟩
    have hinner := inner_ball_of_support S hs
    have hK₀ : K ∈ 𝓝 (0 : E3) := Filter.mem_of_superset (ball_mem_nhds 0 (sub_pos.mpr hε₁))
      (ball_subset_closedBall.trans hinner)
    intro v hv
    by_cases hv₀ : v = 0
    · simp [hv₀]
      linarith
    obtain ⟨hpos, hx⟩ := ray_frontier hK hc hK₀ hv₀
    let x : E3 := (gauge K v)⁻¹ • v
    obtain ⟨u, hu, hdist⟩ := hU.exists_infDist_eq_dist hUne x
    have hclose := (infDist_le_hausdorffDist_of_mem hx hfin).trans hHD
    change infDist x (sphere 0 1) ≤ ε at hclose
    rw [hdist] at hclose
    have hdiff : ‖x‖ - 1 ≤ dist x u := by
      rw [dist_eq_norm, ← mem_sphere_zero_iff_norm.mp hu]
      exact norm_sub_norm_le _ _
    have hnorm : ‖x‖ ≤ 1 + ε := by linarith
    have hgle : gauge K v ≤ 1 := gauge_le_one_of_mem (subset_convexHull ℝ (S : Set E3) hv)
    have hscale : 1 ≤ (gauge K v)⁻¹ := by
      rw [← one_div, le_div_iff₀ hpos, one_mul]
      exact hgle
    have hvx : ‖v‖ ≤ ‖x‖ := by
      dsimp [x]
      rw [norm_smul_of_nonneg (inv_nonneg.mpr hpos.le)]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hscale (norm_nonneg v)
    exact hvx.trans hnorm
  · rintro ⟨hnorm, hs⟩
    apply radial_bound K ε hε hε₁ hK hc (inner_ball_of_support S hs)
    exact convexHull_min (fun x hx => mem_closedBall_zero_iff.mpr (hnorm x hx)) (convex_closedBall ..)

theorem support_criterion : (type_of% @OMA.S_mo_376462.main) ↔ H1 := by
  refine ⟨?_, fun h => main h radial_bound⟩
  rintro ⟨k, hk⟩
  refine ⟨k, fun ε hε hε₁ => ?_⟩
  obtain ⟨S, hne, hf, hHD, hT⟩ := hk ε hε
  obtain ⟨hnorm, hs⟩ := (vertex_support_iff S hε.le hε₁ hne).mp hHD
  exact ⟨S, hnorm, hs, hf, hT⟩

end OMA.R_mo_376462_R1
