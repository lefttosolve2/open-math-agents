import OMAStatements.S_mo_453030

-- Reduction mo-453030.R1 of The trajectory of the midpoint of perimeter-bisecting pair of points of a closed convex curve and its area
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_453030_R1

open Set MeasureTheory Metric
open OMA.S_mo_453030
open scoped Pointwise ContinuousMap ENNReal

private theorem simplyConnected_of_leftInverse {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [SimplyConnectedSpace X] (i : C(Y, X)) (r : C(X, Y))
    (hri : Function.LeftInverse r i) : SimplyConnectedSpace Y := by
  refine simply_connected_iff_paths_homotopic'.mpr ⟨?_, ?_⟩
  · exact hri.surjective.pathConnectedSpace r.continuous
  · intro x y p q
    have hpq := (SimplyConnectedSpace.paths_homotopic (p.map i.continuous) (q.map i.continuous)).map r
    have hp (a : Path x y) : ((a.map i.continuous).map r.continuous).cast (hri x).symm (hri y).symm = a := by
      ext t
      exact hri (a t)
    simpa only [hp] using hpq.pathCast (hri x).symm (hri y).symm

private theorem circle_not_simplyConnected : ¬ SimplyConnectedSpace Circle := by
  intro h
  let cov := Circle.isCoveringMap_exp
  let : LocallyPathConnectedSpace Circle := (cov.isQuotientMap Circle.exp_surjective).locallyPathConnectedSpace
  obtain ⟨g, ⟨hg0, hg⟩, _⟩ := cov.existsUnique_continuousMap_lifts
    (ContinuousMap.id Circle) (Circle.exp 0) 0 rfl
  have hcomp : Circle.exp ∘ (g ∘ Circle.exp) = Circle.exp ∘ id := by
    funext x
    exact congrFun hg (Circle.exp x)
  have hleft : g ∘ Circle.exp = id :=
    cov.eq_of_comp_eq (g.continuous.comp cov.continuous) continuous_id hcomp 0 hg0
  have ha : g (Circle.exp (2 * Real.pi)) = 2 * Real.pi := congrFun hleft _
  rw [Circle.exp_two_pi, ← Circle.exp_zero, hg0] at ha
  exact (mul_pos (by norm_num) Real.pi_pos).ne' ha.symm

private theorem sphere_not_simplyConnected : ¬ SimplyConnectedSpace (sphere (0 : E) 1) := by
  intro h
  let b := Complex.orthonormalBasisOneI.repr
  let i : C(Circle, sphere (0 : E) 1) :=
    ⟨fun z => ⟨b z, mem_sphere_zero_iff_norm.mpr ((b.norm_map (z : ℂ)).trans z.norm_coe)⟩,
      (b.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let r : C(sphere (0 : E) 1, Circle) :=
    ⟨fun z => ⟨b.symm z, mem_sphere_zero_iff_norm.mpr
        ((b.symm.norm_map (z : E)).trans (mem_sphere_zero_iff_norm.mp z.property))⟩,
      (b.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  exact circle_not_simplyConnected (simplyConnected_of_leftInverse i r (fun z => Subtype.ext (b.symm_apply_apply z)))

private theorem sphere_model {K : Set E} (hK : Convex ℝ K) (hKb : Bornology.IsBounded K)
    {x : E} (hx : x ∈ interior K) :
    ∃ e : E ≃ₜ E, e x = 0 ∧ e '' frontier K = sphere 0 1 := by
  let T := -x +ᵥ K
  let B : Set E := ball 0 1
  have hT : Convex ℝ T := hK.vadd _
  have hT0 : T ∈ nhds 0 := by
    rw [← mem_interior_iff_mem_nhds, show T = -x +ᵥ K from rfl, interior_vadd]
    exact ⟨x, hx, neg_add_cancel x⟩
  have hTb : Bornology.IsBounded T := hKb.vadd _
  have hB0 : B ∈ nhds 0 := ball_mem_nhds _ zero_lt_one
  let g := gaugeRescaleHomeomorph T B hT hT0 (NormedSpace.isVonNBounded_of_isBounded _ hTb)
    (convex_ball 0 1) hB0 (NormedSpace.isVonNBounded_ball _ _ _)
  let e := (Homeomorph.addLeft (-x)).trans g
  refine ⟨e, ?_, ?_⟩
  · change g (-x + x) = 0
    rw [neg_add_cancel]
    exact gaugeRescale_zero T B
  · have hT' : (Homeomorph.addLeft (-x)) '' K = T := rfl
    have hfr : g '' frontier T = sphere (0 : E) 1 := by
      rw [frontier, Set.image_sdiff g.injective, image_gaugeRescaleHomeomorph_closure,
        image_gaugeRescaleHomeomorph_interior, ← frontier]
      exact frontier_ball _ one_ne_zero
    rw [show e '' frontier K = g '' ((Homeomorph.addLeft (-x)) '' frontier K) by
      rw [Set.image_image]; rfl, Homeomorph.image_frontier, hT', hfr]

/-- Any simply connected set containing the frontier of a planar convex body
also contains the body. -/
theorem convex_body_subset_of_frontier_subset
    {K S : Set E} (hK : Convex ℝ K) (hcompact : IsCompact K)
    (hS : SimplyConnectedSpace S) (hfrontier : frontier K ⊆ S) : K ⊆ S := by
  intro x hx
  by_contra hxs
  have hxi : x ∈ interior K := by
    by_contra hi
    exact hxs (hfrontier ⟨subset_closure hx, hi⟩)
  obtain ⟨e, he0, he⟩ := sphere_model hK hcompact.isBounded hxi
  let i : C(sphere (0 : E) 1, S) :=
    ⟨fun y => ⟨e.symm y, hfrontier (by
        have hy : (y : E) ∈ e '' frontier K := by rw [he]; exact y.property
        obtain ⟨z, hz, hzy⟩ := hy
        have hze : z = e.symm y := e.injective (hzy.trans (e.apply_symm_apply _).symm)
        simpa only [← hze] using hz)⟩,
      (e.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hnz (y : S) : e y ≠ 0 := fun h => hxs (e.injective (he0.trans h.symm) ▸ y.property)
  have hc : Continuous (fun y : S => NormedSpace.normalize (e y)) := by
    unfold NormedSpace.normalize
    have h := e.continuous.comp (continuous_subtype_val : Continuous (Subtype.val : S → E))
    exact (h.norm.inv₀ fun y => norm_ne_zero_iff.mpr (hnz y)).smul h
  let r : C(S, sphere (0 : E) 1) :=
    ⟨fun y => ⟨NormedSpace.normalize (e y), mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize (hnz y))⟩,
      hc.subtype_mk _⟩
  apply sphere_not_simplyConnected (simplyConnected_of_leftInverse i r ?_)
  intro y
  apply Subtype.ext
  change NormedSpace.normalize (e (e.symm (y : E))) = y
  rw [e.apply_symm_apply, NormedSpace.normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp y.property)]

/-- The infimum defining curve area equals the volume of the convex filling. -/
theorem curveArea_frontier_of_convex_body
    {K : Set E} (hK : Convex ℝ K) (hcompact : IsCompact K) (hne : K.Nonempty) :
    curveArea (frontier K) = volume K := by
  refine le_antisymm ?_ ?_
  · let : ContractibleSpace K := hK.contractibleSpace hne
    have hsub : frontier K ⊆ K := by
      simpa only [hcompact.isClosed.closure_eq] using (frontier_subset_closure : frontier K ⊆ closure K)
    exact iInf_le_of_le K (iInf_le_of_le hsub (iInf_le _ (inferInstance : SimplyConnectedSpace K)))
  · apply le_iInf
    intro S
    apply le_iInf
    intro hs
    apply le_iInf
    intro hsc
    exact measure_mono (convex_body_subset_of_frontier_subset hK hcompact hsc hs)

private theorem volume_quarter (c : E) (K : Set E) :
    16 * volume (c +ᵥ ((1 / 4 : ℝ) • K)) = volume K := by
  rw [measure_vadd, Measure.addHaar_smul_of_nonneg volume (by norm_num), finrank_euclideanSpace_fin]
  have hfactor : (16 : ℝ≥0∞) * ENNReal.ofReal ((1 / 4 : ℝ) ^ 2) = 1 := by
    rw [← ENNReal.ofReal_ofNat 16, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 16)]
    norm_num
  rw [← mul_assoc, hfactor, one_mul]

/-- The inequality for general planar convex bodies. -/
def H1 : Prop :=
  ∀ K : Set E, IsConvexBody K → 16 * curveArea (midCurve K) ≤ volume K

/-- The midpoint locus for the unit equilateral triangle is the boundary of
its quarter-scale copy translated toward the centroid. -/
def H2 : Prop :=
  midCurve triangle = frontier (!₂[3 / 8, Real.sqrt 3 / 8] +ᵥ ((1 / 4 : ℝ) • triangle))

theorem main : H1 → H2 → type_of% @OMA.S_mo_453030.main := by
  intro hbound hlocus
  refine ⟨hbound, ?_⟩
  let c : E := !₂[3 / 8, Real.sqrt 3 / 8]
  let K := c +ᵥ ((1 / 4 : ℝ) • triangle)
  have htriangle : IsCompact triangle := by
    unfold triangle
    exact ((finite_singleton _).insert _ |>.insert _).isCompact_convexHull ℝ
  have hcompact : IsCompact K := (htriangle.smul _).vadd _
  have hconv : Convex ℝ K := ((convex_convexHull ℝ _).smul _).vadd _
  have htri_ne : triangle.Nonempty := ⟨!₂[0, 0], subset_convexHull ℝ _ (by simp)⟩
  have hne : K.Nonempty := htri_ne.smul_set.vadd_set
  change midCurve triangle = frontier K at hlocus
  rw [hlocus, curveArea_frontier_of_convex_body hconv hcompact hne]
  exact volume_quarter c triangle

end OMA.R_mo_453030_R1
