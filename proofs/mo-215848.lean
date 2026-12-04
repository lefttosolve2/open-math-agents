import OMAStatements.S_mo_215848

namespace OMA.X_mo_215848

open OMA.S_mo_215848 MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Space := EuclideanSpace ℝ (Fin 3)

def point2 (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]
def point3 (x y z : ℝ) : Space := WithLp.toLp 2 ![x, y, z]

@[simp] lemma point2_first (x y : ℝ) : point2 x y 0 = x := rfl
@[simp] lemma point2_second (x y : ℝ) : point2 x y 1 = y := rfl
@[simp] lemma point3_first (x y z : ℝ) : point3 x y z 0 = x := rfl
@[simp] lemma point3_second (x y z : ℝ) : point3 x y z 1 = y := rfl
@[simp] lemma point3_third (x y z : ℝ) : point3 x y z 2 = z := rfl

lemma norm2 (q : Plane) : ‖q‖ = Real.sqrt (q 0 ^ 2 + q 1 ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg q), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

lemma norm3 (q : Space) : ‖q‖ = Real.sqrt (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg q), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

lemma vector3_of_coord (q : Space) : point3 (q 0) (q 1) (q 2) = q := by
  ext i
  fin_cases i <;> rfl

def corners : Fin 4 → Plane := ![point2 1 0, point2 0 2, point2 (-1) 0, point2 0 (-2)]

@[simp] lemma corners_zero : corners 0 = point2 1 0 := rfl
@[simp] lemma corners_one : corners 1 = point2 0 2 := rfl
@[simp] lemma corners_two : corners 2 = point2 (-1) 0 := rfl
@[simp] lemma corners_three : corners 3 = point2 0 (-2) := rfl

def heights : Fin 4 → ℝ := ![0, 15, 0, 15]

noncomputable def boundaryPoint (i : Fin 4) : Space := lift (corners i) (heights i)

noncomputable def apex (h : ℝ) : Space := lift (0 : Plane) h

lemma boundary_values : boundaryPoint 0 = point3 1 0 0 ∧ boundaryPoint 1 = point3 0 2 15 ∧
    boundaryPoint 2 = point3 (-1) 0 0 ∧ boundaryPoint 3 = point3 0 (-2) 15 :=
  ⟨rfl, rfl, rfl, rfl⟩

@[simp] lemma boundary_zero : boundaryPoint 0 = point3 1 0 0 := boundary_values.1
@[simp] lemma boundary_one : boundaryPoint 1 = point3 0 2 15 := boundary_values.2.1
@[simp] lemma boundary_two : boundaryPoint 2 = point3 (-1) 0 0 := boundary_values.2.2.1
@[simp] lemma boundary_three : boundaryPoint 3 = point3 0 (-2) 15 := boundary_values.2.2.2

lemma apex_eq (h : ℝ) : apex h = point3 0 0 h := rfl

lemma rotate_zero : finRotate 4 (0 : Fin 4) = 1 := by decide
lemma rotate_one : finRotate 4 (1 : Fin 4) = 2 := by decide
lemma rotate_two : finRotate 4 (2 : Fin 4) = 3 := by decide
lemma rotate_three : finRotate 4 (3 : Fin 4) = 0 := by decide

lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide

lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide

lemma polygon_convex : IsConvexPolygon 4 corners := by
  intro i j h₁ h₂
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    simp only [rotate_zero, rotate_one, rotate_two, rotate_three] at h₂ ⊢ <;>
    norm_num [orient] at *

lemma origin_interior : (0 : Plane) ∈ interior (convexHull ℝ (range corners)) := by
  apply mem_interior_iff_mem_nhds.mpr
  refine Filter.mem_of_superset (Metric.ball_mem_nhds (0 : Plane) (by norm_num : (0 : ℝ) < 1 / 2)) ?_
  intro x hx
  have hx' : ‖x‖ < 1 / 2 := by simpa [Metric.mem_ball] using hx
  have h0 : |x 0| < 1 / 2 := (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x 0 : |x 0| ≤ ‖x‖).trans_lt hx'
  have h1 : |x 1| < 1 / 2 := (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x 1 : |x 1| ≤ ‖x‖).trans_lt hx'
  rw [convexHull_range_eq_exists_affineCombination]
  let w : Fin 4 → ℝ := ![1 / 4 + x 0 / 2, 1 / 4 + x 1 / 4, 1 / 4 - x 0 / 2, 1 / 4 - x 1 / 4]
  have hw : ∑ i, w i = 1 := by simp [w, Fin.sum_univ_four]; ring
  refine ⟨Finset.univ, w, fun i _ => ?_, hw, ?_⟩
  · rw [abs_lt] at h0 h1
    fin_cases i <;> simp [w] <;> linarith
  · rw [Finset.affineCombination_eq_linear_combination _ _ _ hw]
    ext i
    fin_cases i <;> simp [w, corners, Fin.sum_univ_four] <;> ring

lemma boundary_noncoplanar : ¬ Coplanar ℝ (range boundaryPoint) := by
  let V := vectorSpan ℝ (range boundaryPoint)
  have hsub (i j : Fin 4) : boundaryPoint i - boundaryPoint j ∈ V :=
    vsub_mem_vectorSpan ℝ (mem_range_self i) (mem_range_self j)
  have h0 : point3 1 0 0 ∈ V := by
    convert V.smul_mem (1 / 2 : ℝ) (hsub 0 2) using 1
    ext i
    rcases fin3_cases i with rfl | rfl | rfl <;> norm_num
  have h1 : point3 0 1 0 ∈ V := by
    convert V.smul_mem (1 / 4 : ℝ) (hsub 1 3) using 1
    ext i
    rcases fin3_cases i with rfl | rfl | rfl <;> norm_num
  have h2 : point3 0 0 1 ∈ V := by
    convert V.smul_mem (1 / 15 : ℝ)
      (V.sub_mem (V.add_mem (hsub 1 0) h0) (V.smul_mem (2 : ℝ) h1)) using 1
    ext i
    rcases fin3_cases i with rfl | rfl | rfl <;> norm_num
  have hV : V = ⊤ := by
    apply top_unique
    intro q _
    have hq := V.add_mem (V.add_mem (V.smul_mem (q 0) h0) (V.smul_mem (q 1) h1))
      (V.smul_mem (q 2) h2)
    convert hq using 1
    ext i
    fin_cases i <;> simp
  intro h
  change Module.rank ℝ V ≤ 2 at h
  rw [hV, rank_top, ← Module.finrank_eq_rank] at h
  norm_num at h

def baseTriangle : Set Plane := convexHull ℝ {0, point2 1 0, point2 0 1}

noncomputable def triangle (i : Fin 4) (h : ℝ) : Set Space :=
  convexHull ℝ {apex h, boundaryPoint i, boundaryPoint (finRotate 4 i)}

noncomputable def edgeMap (i : Fin 4) (h : ℝ) : Plane →ₗ[ℝ] Space where
  toFun x := x 0 • (boundaryPoint i - apex h) +
    x 1 • (boundaryPoint (finRotate 4 i) - apex h)
  map_add' x y := by simp only [PiLp.add_apply, add_smul]; abel
  map_smul' c x := by simp [smul_add, mul_smul]

lemma edgeMap_val (i : Fin 4) (h : ℝ) (x : Plane) :
    edgeMap i h x = x 0 • (boundaryPoint i - apex h) +
      x 1 • (boundaryPoint (finRotate 4 i) - apex h) := rfl

lemma image_triangle (i : Fin 4) (h : ℝ) :
    (AffineIsometryEquiv.constVAdd ℝ Space (apex h)) '' (edgeMap i h '' baseTriangle) =
      triangle i h := by
  rw [baseTriangle, LinearMap.image_convexHull]
  change (AffineEquiv.constVAdd ℝ Space (apex h)).toAffineMap '' _ = _
  rw [AffineMap.image_convexHull]
  simp [triangle, edgeMap_val, Set.image_insert_eq, Set.image_singleton, add_sub_cancel,
    add_comm]

lemma edge_basis₀ (i : Fin 4) (h : ℝ) :
    edgeMap i h (EuclideanSpace.basisFun (Fin 2) ℝ 0) =
      boundaryPoint i - apex h := by
  rw [edgeMap_val, EuclideanSpace.basisFun_apply]
  norm_num [PiLp.single_apply]

lemma edge_basis₁ (i : Fin 4) (h : ℝ) :
    edgeMap i h (EuclideanSpace.basisFun (Fin 2) ℝ 1) =
      boundaryPoint (finRotate 4 i) - apex h := by
  rw [edgeMap_val, EuclideanSpace.basisFun_apply]
  norm_num [PiLp.single_apply]

lemma normDet_sq (i : Fin 4) (h : ℝ) : (edgeMap i h).normDet ^ 2 =
    4 + 4 * h ^ 2 + (15 - h) ^ 2 := by
  have hd := (edgeMap i h).normDet_sq_eq_det_gram (EuclideanSpace.basisFun (Fin 2) ℝ)
  change ((edgeMap i h).normDet ^ 2 : ℝ) = _ at hd
  rw [Matrix.det_fin_two] at hd
  simp only [Matrix.gram_apply, edge_basis₀, edge_basis₁] at hd
  rcases fin4_cases i with rfl | rfl | rfl | rfl
  all_goals
    simp only [apex_eq, rotate_zero, rotate_one, rotate_two, rotate_three, boundary_zero,
      boundary_one, boundary_two, boundary_three, PiLp.inner_apply,
      Fin.sum_univ_three, RCLike.inner_apply] at hd
    rw [hd]
    simp
    ring

lemma triangle_area (i : Fin 4) (h : ℝ) :
    μHE[2] (triangle i h) =
      ENNReal.ofReal (Real.sqrt (4 + 4 * h ^ 2 + (15 - h) ^ 2)) * μHE[2] baseTriangle := by
  have htr := (AffineIsometryEquiv.constVAdd ℝ Space (apex h)).isometry.euclideanHausdorffMeasure_image
    (d := 2) (edgeMap i h '' baseTriangle)
  rw [← image_triangle, htr]
  have ha := (edgeMap i h).euclideanHausdorffMeasure_image baseTriangle
  simp only [finrank_euclideanSpace_fin] at ha
  rw [ha]
  congr 2
  rw [← normDet_sq i h, Real.sqrt_sq (edgeMap i h).normDet_nonneg]

lemma base_inequalities {q : Plane} (hq : q ∈ baseTriangle) :
    0 ≤ q 0 ∧ 0 ≤ q 1 ∧ q 0 + q 1 ≤ 1 := by
  change q ∈ {q : Plane | 0 ≤ q 0 ∧ 0 ≤ q 1 ∧ q 0 + q 1 ≤ 1}
  apply convexHull_min _ _ hq
  · intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl <;> norm_num
  · intro x hx y hy a b ha hb hab
    obtain ⟨hx0, hx1, hxs⟩ := hx
    obtain ⟨hy0, hy1, hys⟩ := hy
    change 0 ≤ a * x 0 + b * y 0 ∧ 0 ≤ a * x 1 + b * y 1 ∧
      a * x 0 + b * y 0 + (a * x 1 + b * y 1) ≤ 1
    refine ⟨add_nonneg (mul_nonneg ha hx0) (mul_nonneg hb hy0),
      add_nonneg (mul_nonneg ha hx1) (mul_nonneg hb hy1), ?_⟩
    have h₁ := mul_le_mul_of_nonneg_left hxs ha
    have h₂ := mul_le_mul_of_nonneg_left hys hb
    linarith

lemma triangle_coordinates {i : Fin 4} {h : ℝ} {q : Space} (hq : q ∈ triangle i h) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ 1 ∧
      q = apex h + (a • (boundaryPoint i - apex h) +
        b • (boundaryPoint (finRotate 4 i) - apex h)) := by
  rw [← image_triangle] at hq
  obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hq
  obtain ⟨hz0, hz1, hzs⟩ := base_inequalities hz
  exact ⟨z 0, z 1, hz0, hz1, hzs, rfl⟩

lemma segment_area_zero (a b : Space) : μHE[2] (segment ℝ a b) = 0 := by
  have hdim : dimH (segment ℝ a b) < (2 : ℝ≥0) := by
    by_cases h : a = b
    · subst b
      simp [segment_same]
    · rw [Real.dimH_segment h]
      norm_num
  have hm : μH[(2 : ℕ)] (segment ℝ a b) = 0 := by
    simpa using hausdorffMeasure_of_dimH_lt hdim
  rw [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply, hm, smul_zero]

lemma boundary_of_triangle {i j : Fin 4} (hij : i ≠ j) {h : ℝ} {q : Space}
    (hi : q ∈ triangle i h) (hj : q ∈ triangle j h) :
    q ∈ segment ℝ (apex h) (boundaryPoint i) ∪
      segment ℝ (apex h) (boundaryPoint (finRotate 4 i)) := by
  obtain ⟨a, b, ha, hb, hab, hq⟩ := triangle_coordinates hi
  obtain ⟨c, d, hc, hd, _, hp⟩ := triangle_coordinates hj
  have hx₀ := congrArg (fun p : Space => p 0) (hq.symm.trans hp)
  have hx₁ := congrArg (fun p : Space => p 1) (hq.symm.trans hp)
  have hzero : a = 0 ∨ b = 0 := by
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
      simp only [rotate_zero, rotate_one, rotate_two, rotate_three] at hx₀ hx₁ <;>
      norm_num [apex_eq] at hx₀ hx₁ hij
    all_goals first | (left; linarith) | (right; linarith)
  rcases hzero with rfl | rfl
  · right
    rw [segment_eq_image_lineMap]
    refine ⟨b, ⟨hb, by linarith⟩, ?_⟩
    rw [hq, zero_smul, zero_add, AffineMap.lineMap_apply_module]
    module
  · left
    rw [segment_eq_image_lineMap]
    refine ⟨a, ⟨ha, by linarith⟩, ?_⟩
    rw [hq, zero_smul, add_zero, AffineMap.lineMap_apply_module]
    module

lemma triangles_ae_disjoint (h : ℝ) : Pairwise (fun i j : Fin 4 =>
    AEDisjoint μHE[2] (triangle i h) (triangle j h)) := by
  intro i j hij
  change μHE[2] (triangle i h ∩ triangle j h) = 0
  apply measure_mono_null (t := segment ℝ (apex h) (boundaryPoint i) ∪
    segment ℝ (apex h) (boundaryPoint (finRotate 4 i)))
  · intro q hq
    exact boundary_of_triangle hij hq.1 hq.2
  · exact measure_union_null (segment_area_zero _ _) (segment_area_zero _ _)

lemma fan_area (h : ℝ) :
    fanArea 4 corners heights 0 h =
      ∑ _i : Fin 4, ENNReal.ofReal (Real.sqrt (4 + 4 * h ^ 2 + (15 - h) ^ 2)) *
        μHE[2] baseTriangle := by
  change μHE[2] (⋃ i : Fin 4, triangle i h) = _
  rw [measure_iUnion₀ (triangles_ae_disjoint h), tsum_fintype]
  · simp only [triangle_area]
  · intro i
    apply MeasurableSet.nullMeasurableSet
    apply IsCompact.measurableSet
    exact (show ({apex h, boundaryPoint i, boundaryPoint (finRotate 4 i)} : Set Space).Finite by
      simp).isCompact_convexHull ℝ

lemma minimizer (h : ℝ) : fanArea 4 corners heights 0 3 ≤ fanArea 4 corners heights 0 h := by
  rw [fan_area, fan_area]
  have hq : 4 + 4 * (3 : ℝ) ^ 2 + (15 - 3) ^ 2 ≤ 4 + 4 * h ^ 2 + (15 - h) ^ 2 := by
    nlinarith [sq_nonneg (h - 3)]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hq)) le_rfl

lemma opposite_pair (q : Space) (x y z : ℝ) :
    2 * Real.sqrt (x ^ 2 + y ^ 2 + (q 2 - z) ^ 2) ≤
      dist q (point3 x y z) + dist q (point3 (-x) (-y) z) := by
  let a := point3 (x - q 0) (y - q 1) (q 2 - z)
  let b := point3 (x + q 0) (y + q 1) (q 2 - z)
  have ha : ‖a‖ = dist q (point3 x y z) := by
    rw [dist_eq_norm, norm3, norm3]
    congr 1
    simp [a]
    ring
  have hb : ‖b‖ = dist q (point3 (-x) (-y) z) := by
    rw [dist_eq_norm, norm3, norm3]
    congr 1
    simp [b]
    ring
  have he : a + b = (2 : ℝ) • point3 x y (q 2 - z) := by
    ext i
    rcases fin3_cases i with rfl | rfl | rfl <;> simp [a, b] <;> ring
  have ht := norm_add_le a b
  rw [he, norm_smul, ha, hb, norm3 (point3 x y (q 2 - z)), Real.norm_eq_abs] at ht
  simpa using ht

lemma axis_cost (h : ℝ) :
    ∑ i : Fin 4, dist (apex h) (boundaryPoint i) =
      2 * Real.sqrt (1 + h ^ 2) + 2 * Real.sqrt (4 + (h - 15) ^ 2) := by
  simp only [Fin.sum_univ_four, boundary_zero, boundary_one, boundary_two, boundary_three,
    dist_eq_norm, norm3, apex_eq]
  norm_num
  ring

lemma sqrt_scaled (x c : ℝ) (hc : 0 ≤ c) :
    Real.sqrt (c ^ 2 * x) = c * Real.sqrt x := by
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

lemma median_cost : ∑ i : Fin 4, dist (apex 5) (boundaryPoint i) = 6 * Real.sqrt 26 := by
  rw [axis_cost]
  norm_num
  rw [show (104 : ℝ) = 2 ^ 2 * 26 by norm_num, sqrt_scaled 26 2 (by norm_num)]
  ring

lemma central_lower (h : ℝ) :
    3 * Real.sqrt 26 ≤ Real.sqrt (1 + h ^ 2) + Real.sqrt (4 + (h - 15) ^ 2) := by
  have he : point2 1 h + point2 2 (15 - h) = point2 3 15 := by
    ext i
    fin_cases i <;> simp <;> ring
  have hn := norm_add_le (point2 1 h) (point2 2 (15 - h))
  rw [he, norm2, norm2, norm2] at hn
  norm_num at hn
  rw [show (234 : ℝ) = 3 ^ 2 * 26 by norm_num, sqrt_scaled 26 3 (by norm_num)] at hn
  convert hn using 1
  congr 2
  ring

lemma geometric_median : IsGeometricMedian boundaryPoint (apex 5) := by
  intro q
  have h₁ := opposite_pair q 1 0 0
  have h₂ := opposite_pair q 0 2 15
  norm_num at h₁ h₂
  rw [median_cost, Fin.sum_univ_four, boundary_zero, boundary_one, boundary_two, boundary_three]
  linarith [central_lower (q 2)]

lemma not_geometric_median : ¬ IsGeometricMedian boundaryPoint (apex 3) := by
  intro h
  have hcost := h (apex 5)
  rw [axis_cost 3, median_cost] at hcost
  norm_num at hcost
  rw [show (148 : ℝ) = 2 ^ 2 * 37 by norm_num, sqrt_scaled 37 2 (by norm_num)] at hcost
  have hc : 19 < Real.sqrt (10 * 37) := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 10)] at hc
  have hsmall : Real.sqrt 10 + 2 * Real.sqrt 37 ≤ 3 * Real.sqrt 26 := by linarith
  have hsq := pow_le_pow_left₀ (show 0 ≤ Real.sqrt 10 + 2 * Real.sqrt 37 by positivity) hsmall 2
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 10 by norm_num),
    Real.sq_sqrt (show (0 : ℝ) ≤ 37 by norm_num),
    Real.sq_sqrt (show (0 : ℝ) ≤ 26 by norm_num)]

end OMA.X_mo_215848

open OMA.X_mo_215848 OMA.S_mo_215848

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_215848.main) := by
  intro h
  exact not_geometric_median (h 4 corners heights 0 (by norm_num) polygon_convex origin_interior
    boundary_noncoplanar ⟨5, geometric_median⟩ 3 minimizer)
