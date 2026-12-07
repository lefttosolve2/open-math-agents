import OMAStatements.S_mo_408288
import Mathlib




namespace OMA.Mo408288

open MeasureTheory Set
abbrev DeterminantPlane := EuclideanSpace ℝ (Fin 2)
open scoped ENNReal BigOperators Pointwise

def det (u v : DeterminantPlane) : ℝ := u 0 * v 1 - u 1 * v 0

private def coordMap (u v : DeterminantPlane) : DeterminantPlane →ₗ[ℝ] DeterminantPlane where
  toFun x := x 0 • u + x 1 • v
  map_add' x y := by
    simp only [PiLp.add_apply, add_smul]
    abel
  map_smul' t x := by simp [PiLp.smul_apply, smul_add, mul_smul]

private noncomputable def planeBasis := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis

private lemma planeBasis_apply (i j : Fin 2) :
    planeBasis i j = if j = i then 1 else 0 := by
  classical
  simp [planeBasis, EuclideanSpace.basisFun_apply]

private lemma det_coordMap (u v : DeterminantPlane) : LinearMap.det (coordMap u v) = det u v := by
  rw [← LinearMap.det_toMatrix planeBasis, Matrix.det_fin_two]
  have h (i j : Fin 2) :
      LinearMap.toMatrix planeBasis planeBasis (coordMap u v) i j =
        (coordMap u v (planeBasis j)) i := by
    rw [LinearMap.toMatrix_apply]
    rfl
  simp only [h]
  simp [coordMap, planeBasis_apply, det, mul_comm]

private lemma volume_add_image (p : DeterminantPlane) (s : Set DeterminantPlane) :
    volume ((fun x => p + x) '' s) = volume s := by
  rw [image_add_left, measure_preimage_add]

private lemma volume_sub_image (p : DeterminantPlane) (s : Set DeterminantPlane) :
    volume ((fun x => p - x) '' s) = volume s := by
  have h : (fun x : DeterminantPlane => p - x) '' s =
      (fun x : DeterminantPlane => p + x) '' ((fun x : DeterminantPlane => (-1 : ℝ) • x) '' s) := by
    rw [image_image]
    simp [sub_eq_add_neg]
  rw [h, volume_add_image, Set.image_smul, Measure.addHaar_smul]
  simp

private def standardTri : Set DeterminantPlane := {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1}

private lemma standardTri_measurable : MeasurableSet standardTri := by
  exact (isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0)).measurableSet.inter
    ((isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1)).measurableSet.inter
     (isClosed_le ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).add (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1))
       continuous_const).measurableSet)

private lemma standardTri_eq_hull :
    standardTri = convexHull ℝ ({0, planeBasis 0, planeBasis 1} : Set DeterminantPlane) := by
  apply Subset.antisymm
  · intro x hx
    rcases hx with ⟨h0, h1, hsum⟩
    let w : Fin 3 → ℝ := ![1 - (x 0 + x 1), x 0, x 1]
    let z : Fin 3 → DeterminantPlane := ![0, planeBasis 0, planeBasis 1]
    apply mem_convexHull_of_exists_fintype w z
    · intro i
      fin_cases i <;> simp [w, h0, h1, sub_nonneg.mpr hsum]
    · simp [Fin.sum_univ_succ, w]
    · intro i
      fin_cases i <;> simp [z]
    · apply PiLp.ext
      intro i
      fin_cases i <;> simp [Fin.sum_univ_succ, w, z, PiLp.add_apply, PiLp.smul_apply, planeBasis_apply]
  · apply convexHull_min
    · simp [standardTri, insert_subset_iff, planeBasis_apply]
    · intro x hx y hy t s ht hs hsum
      rcases hx with ⟨hx0, hx1, hxsum⟩
      rcases hy with ⟨hy0, hy1, hysum⟩
      change 0 ≤ (t • x + s • y) 0 ∧ 0 ≤ (t • x + s • y) 1 ∧
        (t • x + s • y) 0 + (t • x + s • y) 1 ≤ 1
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact ⟨by positivity, by positivity, by
        nlinarith [mul_le_mul_of_nonneg_left hxsum ht, mul_le_mul_of_nonneg_left hysum hs]⟩

private def onePlane : DeterminantPlane := WithLp.toLp 2 1

private lemma onePlane_apply (i : Fin 2) : onePlane i = 1 := rfl

private lemma volume_square : volume ((WithLp.ofLp ⁻¹' Icc (0 : Fin 2 → ℝ) 1 : Set DeterminantPlane)) = 1 := by
  have hm : MeasurableSet (Icc (0 : Fin 2 → ℝ) 1) := measurableSet_Icc
  rw [(PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage hm.nullMeasurableSet,
    Real.volume_Icc_pi]
  simp

private lemma volume_antiDiagonal :
    volume {x : DeterminantPlane | x 0 + x 1 = 1} = 0 := by
  let u := planeBasis 0 - planeBasis 1
  let f := coordMap u 0
  have hdet : LinearMap.det f = 0 := by simp [f, det_coordMap, det]
  apply measure_mono_null (t := (fun x : DeterminantPlane => planeBasis 1 + x) '' (f '' univ))
  · intro x hx
    change x 0 + x 1 = 1 at hx
    refine ⟨f (x 0 • planeBasis 0), ⟨_, mem_univ _, rfl⟩, ?_⟩
    apply PiLp.ext
    intro i
    fin_cases i <;>
      simp [u, f, coordMap, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, planeBasis_apply] <;>
      linarith
  · rw [volume_add_image, Measure.addHaar_image_linearMap, hdet]
    simp

private lemma volume_standardTri : volume standardTri = ENNReal.ofReal (1/2 : ℝ) := by
  let reflected := (fun x : DeterminantPlane => onePlane - x) '' standardTri
  have hm (x : DeterminantPlane) : x ∈ reflected ↔ onePlane - x ∈ standardTri := by
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hx
      exact ⟨_, hx, by abel⟩
  have hI : standardTri ∪ reflected = (WithLp.ofLp ⁻¹' Icc (0 : Fin 2 → ℝ) 1 : Set DeterminantPlane) := by
    ext x
    rw [mem_union, hm]
    change ((0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1) ∨
      (0 ≤ (onePlane - x) 0 ∧ 0 ≤ (onePlane - x) 1 ∧
        (onePlane - x) 0 + (onePlane - x) 1 ≤ 1)) ↔
      (∀ i, 0 ≤ x i) ∧ (∀ i, x i ≤ onePlane i)
    simp only [Fin.forall_fin_two, PiLp.sub_apply, onePlane_apply]
    constructor
    · rintro (⟨h0, h1, hsum⟩ | ⟨h0, h1, hsum⟩) <;>
        exact ⟨⟨by linarith, by linarith⟩, by constructor <;> linarith⟩
    · rintro ⟨⟨h0, h1⟩, h0', h1'⟩
      by_cases hs : x 0 + x 1 ≤ 1
      · exact Or.inl ⟨h0, h1, hs⟩
      · exact Or.inr ⟨by linarith, by linarith, by linarith⟩
  have hnull : volume (reflected ∩ standardTri) = 0 := by
    apply measure_mono_null _ volume_antiDiagonal
    intro x hx
    rcases hx with ⟨hx, _, _, hs⟩
    rw [hm] at hx
    rcases hx with ⟨_, _, hs'⟩
    change (onePlane - x) 0 + (onePlane - x) 1 ≤ 1 at hs'
    simp only [PiLp.sub_apply, onePlane_apply] at hs'
    exact le_antisymm hs (by linarith)
  have heq := measure_union_add_inter (μ := (volume : Measure DeterminantPlane)) reflected standardTri_measurable
  rw [union_comm, hI, volume_square, hnull, add_zero, volume_sub_image] at heq
  have hfin : volume standardTri ≠ ∞ := by
    intro h
    simp [h] at heq
  have hre := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_add hfin hfin, ENNReal.toReal_one] at hre
  rw [← ENNReal.ofReal_toReal hfin]
  congr 1
  linarith

theorem volume_triangle (a b c : DeterminantPlane) :
    volume (convexHull ℝ ({a, b, c} : Set DeterminantPlane)) =
      ENNReal.ofReal (|det (b - a) (c - a)| / 2) := by
  let f := coordMap (b - a) (c - a)
  have himage : (fun x : DeterminantPlane => a + x) '' (f '' standardTri) =
      convexHull ℝ ({a, b, c} : Set DeterminantPlane) := by
    change (AffineEquiv.constVAdd ℝ DeterminantPlane a).toAffineMap '' (f '' standardTri) = _
    rw [standardTri_eq_hull, f.image_convexHull, AffineMap.image_convexHull]
    simp only [Set.image_insert_eq, Set.image_singleton, map_zero]
    congr 1
    change ({a + 0, a + f (planeBasis 0), a + f (planeBasis 1)} : Set DeterminantPlane) = _
    simp [f, coordMap, planeBasis_apply, add_sub_cancel]
  rw [← himage, volume_add_image, Measure.addHaar_image_linearMap, det_coordMap,
    volume_standardTri, ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  ring






private def detLinear (u : DeterminantPlane) : DeterminantPlane →ₗ[ℝ] ℝ where
  toFun := det u
  map_add' x y := by simp only [det, PiLp.add_apply]; ring
  map_smul' t x := by simp only [det, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private lemma det_combination (a u x y : DeterminantPlane) (t s : ℝ) (hts : t + s = 1) :
    det u (t • x + s • y - a) = t * det u (x - a) + s * det u (y - a) := by
  have h : t • x + s • y - a = t • (x - a) + s • (y - a) := by
    simp only [smul_sub]
    have haa : t • a + s • a = a := by rw [← add_smul, hts, one_smul]
    calc
      _ = (t • x + s • y) - (t • a + s • a) := by rw [haa]
      _ = _ := by abel
  rw [h]
  exact (detLinear u).map_add _ _ |>.trans (by
    rw [(detLinear u).map_smul, (detLinear u).map_smul]
    rfl)

private lemma volume_det_zero (a b : DeterminantPlane) (hab : a ≠ b) :
    volume {x : DeterminantPlane | det (b - a) (x - a) = 0} = 0 := by
  let L := detLinear (b - a)
  have hker : L.ker ≠ ⊤ := by
    intro h
    have htest (i : Fin 2) : det (b - a) (planeBasis i) = 0 :=
      LinearMap.mem_ker.mp (show planeBasis i ∈ L.ker by simp [h])
    have h0 := htest 0
    have h1 := htest 1
    simp [det, planeBasis_apply, PiLp.sub_apply] at h0 h1
    exact hab (by
      apply PiLp.ext
      intro i
      fin_cases i
      · change a 0 = b 0
        linarith
      · change a 1 = b 1
        linarith)
  have heq : {x : DeterminantPlane | det (b - a) (x - a) = 0} =
      (fun x : DeterminantPlane => a + x) '' (L.ker : Set DeterminantPlane) := by
    ext x
    constructor
    · intro hx
      exact ⟨x - a, LinearMap.mem_ker.mpr hx, by abel⟩
    · rintro ⟨y, hy, rfl⟩
      change det (b - a) (a + y - a) = 0
      have hy' := LinearMap.mem_ker.mp hy
      change det (b - a) y = 0 at hy'
      simpa [add_comm a y] using hy'
  rw [heq, volume_add_image, Measure.addHaar_submodule _ _ hker]

private lemma det_triangle_bounds (a b c x : DeterminantPlane)
    (hx : x ∈ convexHull ℝ ({a, b, c} : Set DeterminantPlane)) :
    det (b - a) (x - a) ∈ Icc (min 0 (det (b - a) (c - a))) (max 0 (det (b - a) (c - a))) := by
  let lo := min 0 (det (b - a) (c - a))
  let hi := max 0 (det (b - a) (c - a))
  have hs : Convex ℝ {x : DeterminantPlane | det (b - a) (x - a) ∈ Icc lo hi} := by
    intro x hx y hy t s ht hs hts
    change det (b - a) (t • x + s • y - a) ∈ Icc lo hi
    rw [det_combination a (b - a) x y t s hts]
    exact (convex_Icc lo hi) hx hy ht hs hts
  apply convexHull_min _ hs hx
  have hzero : (0 : ℝ) ∈ Icc lo hi := ⟨min_le_left _ _, le_max_left _ _⟩
  have hc : det (b - a) (c - a) ∈ Icc lo hi := ⟨min_le_right _ _, le_max_right _ _⟩
  have hz (u : DeterminantPlane) : det u u = 0 := by simp [det, mul_comm]
  simpa only [insert_subset_iff, singleton_subset_iff, mem_ofPred_eq, sub_self,
    show ∀ u : DeterminantPlane, det u 0 = 0 by intro u; simp [det], hz] using ⟨hzero, hzero, hc⟩

private lemma volume_triangles_union (a b c d : DeterminantPlane)
    (hsign : det (b - a) (c - a) ≤ 0 ∧ 0 ≤ det (b - a) (d - a) ∨
      0 ≤ det (b - a) (c - a) ∧ det (b - a) (d - a) ≤ 0) :
    volume (convexHull ℝ ({a, b, c} : Set DeterminantPlane) ∪ convexHull ℝ ({a, b, d} : Set DeterminantPlane)) =
      ENNReal.ofReal (|det (b - a) (d - c)| / 2) := by
  let S := convexHull ℝ ({a, b, c} : Set DeterminantPlane)
  let T := convexHull ℝ ({a, b, d} : Set DeterminantPlane)
  change volume (S ∪ T) = _
  by_cases hab : a = b
  · subst b
    have hs : volume S = 0 := by
      change volume (convexHull ℝ ({a, a, c} : Set DeterminantPlane)) = _
      rw [volume_triangle]
      simp [det]
    have ht : volume T = 0 := by
      change volume (convexHull ℝ ({a, a, d} : Set DeterminantPlane)) = _
      rw [volume_triangle]
      simp [det]
    simp only [sub_self, det, PiLp.zero_apply, zero_mul, abs_zero, zero_div, ENNReal.ofReal_zero]
    have h := measure_union_le (μ := volume) S T
    simp only [hs, ht, add_zero] at h
    exact le_antisymm h bot_le
  have hnull : volume (S ∩ T) = 0 := by
    apply measure_mono_null _ (volume_det_zero a b hab)
    intro x hx
    have hc := det_triangle_bounds a b c x hx.1
    have hd := det_triangle_bounds a b d x hx.2
    rcases hsign with (⟨hc', hd'⟩ | ⟨hc', hd'⟩)
    · exact le_antisymm (by simpa [max_eq_left hc'] using hc.2)
        (by simpa [min_eq_left hd'] using hd.1)
    · exact le_antisymm (by simpa [max_eq_left hd'] using hd.2)
        (by simpa [min_eq_left hc'] using hc.1)
  have ht : MeasurableSet T :=
    (((Set.finite_singleton d).insert b).insert a).isClosed_convexHull ℝ |>.measurableSet
  have hsum := measure_union_add_inter (μ := (volume : Measure DeterminantPlane)) S ht
  rw [hnull, add_zero] at hsum
  rw [hsum]
  change volume (convexHull ℝ ({a, b, c} : Set DeterminantPlane)) +
      volume (convexHull ℝ ({a, b, d} : Set DeterminantPlane)) = _
  rw [volume_triangle, volume_triangle, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hdiff : det (b - a) (d - c) = det (b - a) (d - a) - det (b - a) (c - a) := by
    simp only [det, PiLp.sub_apply]
    ring
  rw [hdiff]
  congr 1
  rcases hsign with (⟨hc, hd⟩ | ⟨hc, hd⟩)
  · rw [abs_of_nonpos hc, abs_of_nonneg hd, abs_of_nonneg (sub_nonneg.mpr (hc.trans hd))]
    ring
  · rw [abs_of_nonneg hc, abs_of_nonpos hd, abs_of_nonpos (sub_nonpos.mpr (hd.trans hc))]
    ring

theorem le_volume_quad (a b c d : DeterminantPlane) :
    ENNReal.ofReal (|det (b - a) (d - c)| / 2) ≤
      volume (convexHull ℝ ({a, b, c, d} : Set DeterminantPlane)) := by
  have hS : convexHull ℝ ({a, b, c} : Set DeterminantPlane) ⊆ convexHull ℝ ({a, b, c, d} : Set DeterminantPlane) :=
    convexHull_mono (by simp [insert_subset_iff])
  have hT : convexHull ℝ ({a, b, d} : Set DeterminantPlane) ⊆ convexHull ℝ ({a, b, c, d} : Set DeterminantPlane) :=
    convexHull_mono (by simp [insert_subset_iff])
  by_cases hs : det (b - a) (c - a) ≤ 0 ∧ 0 ≤ det (b - a) (d - a) ∨
      0 ≤ det (b - a) (c - a) ∧ det (b - a) (d - a) ≤ 0
  · rw [← volume_triangles_union a b c d hs]
    exact measure_mono (union_subset hS hT)
  have hdiff : det (b - a) (d - c) = det (b - a) (d - a) - det (b - a) (c - a) := by
    simp only [det, PiLp.sub_apply]
    ring
  rcases le_total |det (b - a) (c - a)| |det (b - a) (d - a)| with h | h
  · refine le_trans ?_ (measure_mono hT)
    rw [volume_triangle, hdiff]
    apply ENNReal.ofReal_le_ofReal
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [abs_le]
    rcases le_total (det (b - a) (c - a)) 0 with hc | hc
    · have hd : det (b - a) (d - a) ≤ 0 := le_of_not_ge (fun hd => hs (Or.inl ⟨hc, hd⟩))
      rw [abs_of_nonpos hc, abs_of_nonpos hd] at h
      rw [abs_of_nonpos hd]
      constructor <;> linarith
    · have hd : 0 ≤ det (b - a) (d - a) := le_of_not_ge (fun hd => hs (Or.inr ⟨hc, hd⟩))
      rw [abs_of_nonneg hc, abs_of_nonneg hd] at h
      rw [abs_of_nonneg hd]
      constructor <;> linarith
  · refine le_trans ?_ (measure_mono hS)
    rw [volume_triangle, hdiff]
    apply ENNReal.ofReal_le_ofReal
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [abs_le]
    rcases le_total (det (b - a) (c - a)) 0 with hc | hc
    · have hd : det (b - a) (d - a) ≤ 0 := le_of_not_ge (fun hd => hs (Or.inl ⟨hc, hd⟩))
      rw [abs_of_nonpos hc, abs_of_nonpos hd] at h
      rw [abs_of_nonpos hc]
      constructor <;> linarith
    · have hd : 0 ≤ det (b - a) (d - a) := le_of_not_ge (fun hd => hs (Or.inr ⟨hc, hd⟩))
      rw [abs_of_nonneg hc, abs_of_nonneg hd] at h
      rw [abs_of_nonneg hc]
      constructor <;> linarith

private lemma segment_split_at (a b p : DeterminantPlane) (hp : p ∈ segment ℝ a b) :
    segment ℝ a b = segment ℝ a p ∪ segment ℝ p b := by
  refine (subset_antisymm ?_ (union_subset
    ((convex_segment a b).segment_subset (left_mem_segment _ _ _) hp)
    ((convex_segment a b).segment_subset hp (right_mem_segment _ _ _))))
  have hp' : p ∈ range (AffineMap.lineMap a b : ℝ → DeterminantPlane) := by
    rw [segment_eq_image_lineMap] at hp
    obtain ⟨t, _, rfl⟩ := hp
    exact mem_range_self t
  rw [← insert_endpoints_openSegment, insert_subset_iff, insert_subset_iff]
  refine ⟨Or.inl (left_mem_segment _ _ _), Or.inr (right_mem_segment _ _ _), ?_⟩
  exact (openSegment_subset_union a b hp').trans
    ((insert_subset_iff.mpr ⟨Or.inl (right_mem_segment _ _ _),
      union_subset ((openSegment_subset_segment _ _ _).trans subset_union_left)
        ((openSegment_subset_segment _ _ _).trans subset_union_right)⟩))

theorem volume_quad_of_cross (a b c d : DeterminantPlane)
    (h : (segment ℝ a b ∩ segment ℝ c d).Nonempty) :
    volume (convexHull ℝ ({a, b, c, d} : Set DeterminantPlane)) =
      ENNReal.ofReal (|det (b - a) (d - c)| / 2) := by
  obtain ⟨p, hp, hp'⟩ := h
  have hl : ∀ q ∈ segment ℝ a b, det (b - a) (q - a) = 0 := by
    intro q hq
    obtain ⟨r, s, hr, hs, hrs, rfl⟩ := hq
    rw [det_combination _ _ _ _ _ _ hrs]
    simp [det, mul_comm]
  have hsign : det (b - a) (c - a) ≤ 0 ∧ 0 ≤ det (b - a) (d - a) ∨
      0 ≤ det (b - a) (c - a) ∧ det (b - a) (d - a) ≤ 0 := by
    have hzero := hl p hp
    obtain ⟨r, s, hr, hs, hrs, rfl⟩ := hp'
    rw [det_combination _ _ _ _ _ _ hrs] at hzero
    by_contra! hnot
    rcases lt_or_ge 0 (det (b - a) (c - a)) with hc | hc
    · have hd := (hnot.2 hc.le)
      have hp : 0 < r * det (b - a) (c - a) + s * det (b - a) (d - a) := by
        rcases hr.eq_or_lt with he | hlt
        · have h1 : s = 1 := by linarith
          simpa [← he, h1] using hd
        · exact add_pos_of_pos_of_nonneg (mul_pos hlt hc) (mul_nonneg hs hd.le)
      linarith
    · have hd := hnot.1 hc
      have hc' : det (b - a) (c - a) < 0 := lt_of_not_ge (fun h => not_lt_of_ge hd.le (hnot.2 h))
      have hp : r * det (b - a) (c - a) + s * det (b - a) (d - a) < 0 := by
        rcases hr.eq_or_lt with he | hlt
        · have h1 : s = 1 := by linarith
          simpa [← he, h1] using hd
        · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hlt hc')
            (mul_nonpos_of_nonneg_of_nonpos hs hd.le)
      linarith
  rw [← convexJoin_segments, segment_split_at c d p hp', convexJoin_union_right,
    ← volume_triangles_union a b c d hsign]
  congr 2
  · rw [← convexJoin_segment_singleton]
    apply Subset.antisymm
    · rw [convexJoin_segments, convexJoin_segment_singleton]
      apply convexHull_min ?_ (convex_convexHull ℝ _)
      simp only [insert_subset_iff, singleton_subset_iff]
      exact ⟨subset_convexHull _ _ (by simp), subset_convexHull _ _ (by simp),
        subset_convexHull _ _ (by simp),
        (convex_convexHull ℝ _).segment_subset (subset_convexHull _ _ (by simp))
          (subset_convexHull _ _ (by simp)) hp⟩
    · exact convexJoin_mono_right (by simpa using left_mem_segment ℝ c p)
  · rw [← convexJoin_segment_singleton]
    apply Subset.antisymm
    · rw [convexJoin_segments, convexJoin_segment_singleton]
      apply convexHull_min ?_ (convex_convexHull ℝ _)
      simp only [insert_subset_iff, singleton_subset_iff]
      exact ⟨subset_convexHull _ _ (by simp), subset_convexHull _ _ (by simp),
        (convex_convexHull ℝ _).segment_subset (subset_convexHull _ _ (by simp))
          (subset_convexHull _ _ (by simp)) hp, subset_convexHull _ _ (by simp)⟩
    · exact convexJoin_mono_right (by simpa using right_mem_segment ℝ p d)

theorem exists_diagonals (v : Fin 4 → DeterminantPlane) (hv : ConvexIndependent ℝ v) :
    ∃ a b c d : Fin 4, range v = ({v a, v b, v c, v d} : Set DeterminantPlane) ∧
      (segment ℝ (v a) (v b) ∩ segment ℝ (v c) (v d)).Nonempty := by
  classical
  have hdep : ¬ AffineIndependent ℝ v := by
    intro hi
    have hd := hi.card_le_finrank_succ
    have hb : Module.finrank ℝ (vectorSpan ℝ (range v)) ≤ Module.finrank ℝ DeterminantPlane :=
      Submodule.finrank_le _
    simp at hb
    simp at hd
    omega
  obtain ⟨I, p, hpI, hpJ⟩ := Convex.radon_partition hdep
  have atLeastTwo (S : Finset (Fin 4))
      (hpS : p ∈ convexHull ℝ (v '' (S : Set (Fin 4))))
      (hpSC : p ∈ convexHull ℝ (v '' (S : Set (Fin 4))ᶜ)) : 2 ≤ S.card := by
    by_contra! h
    rcases (show S.card = 0 ∨ S.card = 1 by omega) with h | h
    · simp [Finset.card_eq_zero.mp h] at hpS
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h
      have hp : p = v i := by simpa [hi] using hpS
      subst p
      have hiS : i ∈ (S : Set (Fin 4))ᶜ := (hv.mem_convexHull_iff _ _).mp hpSC
      simp [hi] at hiS
  let J := I.toFinset
  let K := (Iᶜ).toFinset
  have hI : 2 ≤ J.card :=
    atLeastTwo J (by simpa [J] using hpI) (by simpa [J] using hpJ)
  have hJ : 2 ≤ K.card :=
    atLeastTwo K (by simpa [K] using hpJ) (by simpa [K] using hpI)
  have hsum : J.card + K.card = 4 := by
    dsimp [J, K]
    rw [Set.toFinset_compl, Finset.card_add_card_compl]
    simp
  have hJcard : J.card = 2 := by omega
  have hKcard : K.card = 2 := by omega
  obtain ⟨a, b, _, hab⟩ := Finset.card_eq_two.mp hJcard
  obtain ⟨c, d, _, hcd⟩ := Finset.card_eq_two.mp hKcard
  have hIa : I = {a, b} := by
    have he := congrArg (fun s : Finset (Fin 4) => (s : Set (Fin 4))) hab
    simpa [J] using he
  have hJa : Iᶜ = {c, d} := by
    have he := congrArg (fun s : Finset (Fin 4) => (s : Set (Fin 4))) hcd
    simpa [K] using he
  refine ⟨a, b, c, d, ?_, p, ?_, ?_⟩
  · have ha' : v '' I = {v a, v b} := by rw [hIa, image_pair]
    have hb' : v '' Iᶜ = {v c, v d} := by rw [hJa, image_pair]
    rw [← image_univ, ← union_compl_self I, image_union, ha', hb']
    ext x
    simp [or_assoc, or_left_comm, or_comm]
  · simpa [hIa, image_pair, convexHull_pair] using hpI
  · simpa [hJa, image_pair, convexHull_pair] using hpJ

end OMA.Mo408288







open Set Filter MeasureTheory
open scoped Topology Interval

namespace OMA.Mo408288

private noncomputable def arc (x : ℝ) : ℝ := Real.sqrt (1 - x ^ 2)

private theorem arc_sq {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    arc x ^ 2 = 1 - x ^ 2 := by
  have h : 0 < 1 - x ^ 2 := by nlinarith [mul_pos hx.1 (sub_pos.mpr hx.2)]
  exact Real.sq_sqrt h.le

private theorem arc_mem {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : arc x ∈ Ioo (0 : ℝ) 1 := by
  have h := arc_sq hx
  have h₀ : 0 ≤ arc x := Real.sqrt_nonneg _
  exact ⟨by nlinarith [mul_pos hx.1 (sub_pos.mpr hx.2)], by nlinarith [sq_pos_of_pos hx.1]⟩

private theorem continuous_arc : Continuous arc := by
  unfold arc
  fun_prop

private theorem arc_deriv {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt arc (-x / arc x) x := by
  have h : 0 < 1 - x ^ 2 := by nlinarith [mul_pos hx.1 (sub_pos.mpr hx.2)]
  have hi : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * x) x := by
    have hh := ((hasDerivAt_id x).fun_pow 2).const_sub (1 : ℝ)
    norm_num [id] at hh
    simpa [neg_mul] using hh
  have hh := (Real.hasDerivAt_sqrt h.ne').comp x hi
  change HasDerivAt arc ((1 / (2 * arc x)) * (-2 * x)) x at hh
  convert hh using 1
  field_simp [(arc_mem hx).1.ne']
  <;> ring

private theorem contact {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Ioo 0 1)) (hg : ContinuousOn g (Ioo 0 1))
    (hfi : IntervalIntegrable f volume 0 1) (hgi : IntervalIntegrable g volume 0 1)
    (hbound : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, y * f x + x * g y ≤ 1)
    (harea : Real.pi / 2 ≤ ∫ x in (0 : ℝ)..1, (f x + g x)) :
    ∀ x ∈ Ioo (0 : ℝ) 1, arc x * f x + x * g (arc x) = 1 := by
  let a : ℝ := Real.pi / 2
  have ha : 0 < a := Real.pi_div_two_pos
  have hap : a < Real.pi := by dsimp [a]; linarith [Real.pi_pos]
  have hsin : MapsTo Real.sin (Icc 0 a) (Icc 0 1) := by
    intro t ht
    exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (ht.2.trans hap.le), Real.sin_le_one t⟩
  have hcos : MapsTo Real.cos (Icc 0 a) (Icc 0 1) := by
    intro t ht
    exact ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1], ht.2⟩, Real.cos_le_one t⟩
  have hsino : MapsTo Real.sin (Ioo 0 a) (Ioo 0 1) := by
    intro t ht
    refine ⟨Real.sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans hap), ?_⟩
    simpa [a] using Real.strictMonoOn_sin
      (show t ∈ Icc (-a) a from ⟨by linarith [ht.1], ht.2.le⟩)
      (show a ∈ Icc (-a) a from ⟨by linarith, le_rfl⟩) ht.2
  have hcoso : MapsTo Real.cos (Ioo 0 a) (Ioo 0 1) := by
    intro t ht
    refine ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], ht.2⟩, ?_⟩
    simpa using Real.strictAntiOn_cos
      (show (0 : ℝ) ∈ Icc 0 Real.pi from ⟨le_rfl, Real.pi_pos.le⟩)
      (show t ∈ Icc 0 Real.pi from ⟨ht.1.le, ht.2.le.trans hap.le⟩) ht.1
  have hsubsin {t : ℝ} (ht : t ∈ Ioo (min 0 a) (max 0 a)) : 0 ≤ Real.cos t := by
    have ht' : t ∈ Ioo 0 a := by simpa [min_eq_left ha.le, max_eq_right ha.le] using ht
    exact (hcoso ht').1.le
  have hsubcos {t : ℝ} (ht : t ∈ Ioo (min 0 a) (max 0 a)) : -Real.sin t ≤ 0 := by
    have ht' : t ∈ Ioo 0 a := by simpa [min_eq_left ha.le, max_eq_right ha.le] using ht
    exact neg_nonpos.mpr (hsino ht').1.le
  have hsinint : (∫ t in (0 : ℝ)..a, f (Real.sin t) * Real.cos t) = ∫ x in (0 : ℝ)..1, f x := by
    simpa [a] using (intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (g := f) Real.continuous_sin.continuousOn (fun t _ ↦ Real.hasDerivAt_sin t)
      (fun _ ht ↦ hsubsin ht))
  have hcosint : (∫ t in (0 : ℝ)..a, g (Real.cos t) * Real.sin t) = ∫ x in (0 : ℝ)..1, g x := by
    have H := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
      (g := g) Real.continuous_cos.continuousOn (fun t _ ↦ Real.hasDerivAt_cos t)
      (fun _ ht ↦ hsubcos ht)
    simp only [Function.comp_apply, mul_neg, intervalIntegral.integral_neg, a, Real.cos_zero,
      Real.cos_pi_div_two] at H
    rw [intervalIntegral.integral_symm (a := (0 : ℝ)) (b := 1)] at H
    exact neg_injective H
  have hsinfi : IntervalIntegrable (fun t ↦ f (Real.sin t) * Real.cos t) volume 0 a := by
    apply (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
      (g := f) Real.continuous_sin.continuousOn (fun t _ ↦ Real.hasDerivAt_sin t)
      (fun _ ht ↦ hsubsin ht)).2
    simpa [a] using hfi
  have hcosgi : IntervalIntegrable (fun t ↦ g (Real.cos t) * Real.sin t) volume 0 a := by
    have H := (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonpos
      (g := g) Real.continuous_cos.continuousOn (fun t _ ↦ Real.hasDerivAt_cos t)
      (fun _ ht ↦ hsubcos ht)).2 (by simpa [a] using hgi.symm)
    simpa [Function.comp_def, mul_neg] using
      (show IntervalIntegrable (fun t ↦ -((g ∘ Real.cos) t * -Real.sin t)) volume 0 a from H.neg)
  let F : ℝ → ℝ := fun t ↦ f (Real.sin t) * Real.cos t + g (Real.cos t) * Real.sin t
  have hF : ContinuousOn F (Ioo 0 a) :=
    ((hf.comp Real.continuous_sin.continuousOn hsino).mul Real.continuous_cos.continuousOn).add
    ((hg.comp Real.continuous_cos.continuousOn hcoso).mul Real.continuous_sin.continuousOn)
  have hFbound : ∀ t ∈ Icc (0 : ℝ) a, F t ≤ 1 := by
    intro t ht
    simpa [F, mul_comm] using hbound (Real.sin t) (hsin ht) (Real.cos t) (hcos ht)
  have hFint : (∫ t in (0 : ℝ)..a, F t) = ∫ x in (0 : ℝ)..1, (f x + g x) := by
    rw [intervalIntegral.integral_add hsinfi hcosgi, hsinint, hcosint, intervalIntegral.integral_add hfi hgi]
  let G : ℝ → ℝ := fun t ↦ 1 - F t
  have hGi : IntervalIntegrable G volume 0 a := intervalIntegrable_const.sub (hsinfi.add hcosgi)
  have hGnonneg : 0 ≤ᵐ[volume.restrict (Icc 0 a)] G := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact sub_nonneg.mpr (hFbound t ht)
  have hGzero : (∫ t in (0 : ℝ)..a, G t) = 0 := by
    refine le_antisymm ?_ (intervalIntegral.integral_nonneg_of_ae_restrict ha.le hGnonneg)
    change (∫ t in (0 : ℝ)..a, ((1 : ℝ) - F t)) ≤ 0
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hsinfi.add hcosgi), hFint]
    simpa [a] using sub_nonpos.mpr harea
  have hae := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae ha.le
    (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hGnonneg) hGi).1 hGzero
  have hEqOn : EqOn G 0 (Ioo 0 a) := Measure.eqOn_Ioo_of_ae_eq _
    (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self hae)
    (continuousOn_const.sub hF) continuousOn_const
  intro x hx
  have hat : Real.arcsin x ∈ Ioo 0 a :=
    ⟨Real.arcsin_pos.2 hx.1, Real.arcsin_lt_pi_div_two.2 hx.2⟩
  have h : F (Real.arcsin x) = 1 := by
    have hh : G (Real.arcsin x) = 0 := hEqOn hat
    exact (sub_eq_zero.mp hh).symm
  simpa [F, Real.sin_arcsin (by linarith [hx.1] : -1 ≤ x) hx.2.le, Real.cos_arcsin, arc,
    mul_comm] using h

/-- A continuous choice of slopes of supporting lines is the derivative. -/
theorem hasDerivAt_of_supportingSlopes {U : Set ℝ} {f p : ℝ → ℝ} (hU : IsOpen U)
    (hp : ContinuousOn p U)
    (hsupport : ∀ x ∈ U, ∀ y ∈ U, f y - f x ≤ (y - x) * p x)
    {x : ℝ} (hx : x ∈ U) : HasDerivAt f (p x) x := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hxN : U ∈ 𝓝 x := hU.mem_nhds hx
  have hcont : Tendsto p (𝓝[≠] x) (𝓝 (p x)) :=
    (hp.continuousAt hxN).tendsto.mono_left nhdsWithin_le_nhds
  have hc : Tendsto (fun _ : ℝ ↦ p x) (𝓝[≠] x) (𝓝 (p x)) := tendsto_const_nhds
  have hm : ∀ᶠ y in 𝓝[≠] x, min (p x) (p y) ≤ slope f x y ∧ slope f x y ≤ max (p x) (p y) := by
    filter_upwards [nhdsWithin_le_nhds hxN, self_mem_nhdsWithin] with y hy hne
    have hne' : y ≠ x := hne
    have hxy := hsupport x hx y hy
    have hyx := hsupport y hy x hx
    have hrev : (y - x) * p y ≤ f y - f x := by linarith only [hyx]
    rw [show slope f x y = (f y - f x) / (y - x) by simp [slope, div_eq_mul_inv, mul_comm] ]
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have hd : y - x < 0 := sub_neg.mpr hlt
      exact ⟨(min_le_left _ _).trans ((le_div_iff_of_neg hd).2 (by linarith only [hxy])),
        ((div_le_iff_of_neg hd).2 (by linarith only [hrev])).trans (le_max_right _ _)⟩
    · have hd : 0 < y - x := sub_pos.mpr hgt
      exact ⟨(min_le_right _ _).trans ((le_div_iff₀ hd).2 (by linarith only [hrev])),
        ((div_le_iff₀ hd).2 (by linarith only [hxy])).trans (le_max_left _ _)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using hc.min hcont) (by simpa using hc.max hcont)
    (hm.mono fun _ h ↦ h.1) (hm.mono fun _ h ↦ h.2)


private theorem arc_affine {f g : ℝ → ℝ} (hg : ContinuousOn g (Ioo 0 1))
    (hbound : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, y * f x + x * g y ≤ 1)
    (heq : ∀ x ∈ Ioo (0 : ℝ) 1, arc x * f x + x * g (arc x) = 1) :
    ∃ k : ℝ, ∀ x ∈ Ioo (0 : ℝ) 1, f x = arc x + k * x := by
  let p : ℝ → ℝ := fun x ↦ -g (arc x) / arc x
  have hp : ContinuousOn p (Ioo 0 1) := by
    refine ((hg.comp continuous_arc.continuousOn (fun _ hx ↦ arc_mem hx)).neg).div
      continuous_arc.continuousOn ?_
    · exact fun x hx ↦ (arc_mem hx).1.ne'
  have hsupport {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) :
      f y - f x ≤ (y - x) * p x := by
    have hb := hbound y (Ioo_subset_Icc_self hy) (arc x) (Ioo_subset_Icc_self (arc_mem hx))
    dsimp [p]
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (arc_mem hx).1).2
    nlinarith only [hb, heq x hx]
  have hfd {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : HasDerivAt f (p x) x :=
    hasDerivAt_of_supportingSlopes isOpen_Ioo hp (fun x hx y hy ↦ hsupport hx hy) hx
  let H : ℝ → ℝ := fun x ↦ (f x - arc x) / x
  have hHd {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : HasDerivAt H 0 x := by
    have hp' : p x - -x / arc x = (f x - arc x) / x := by
      dsimp [p]
      field_simp [hx.1.ne', (arc_mem hx).1.ne']
      nlinarith only [heq x hx, arc_sq hx]
    have hd := ((hfd hx).sub (arc_deriv hx)).div (hasDerivAt_id x) hx.1.ne'
    change HasDerivAt H (((p x - -x / arc x) * x - (f x - arc x) * 1) / x ^ 2) x at hd
    have he : ((p x - -x / arc x) * x - (f x - arc x) * 1) / x ^ 2 = 0 := by
      rw [hp']
      field_simp [hx.1.ne']
      <;> ring
    rwa [he] at hd
  obtain ⟨k, hk⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    (convex_Ioo (0 : ℝ) 1).isPreconnected
    (fun _ hx ↦ (hHd hx).differentiableAt.differentiableWithinAt)
    (fun _ hx ↦ (hHd hx).deriv)
  refine ⟨k, fun x hx ↦ ?_⟩
  have h := (div_eq_iff hx.1.ne').mp (hk x hx)
  linarith only [h]

private theorem arc_coefficient_nonpos {f : ℝ → ℝ} {k : ℝ}
    (hfu : ∀ x ∈ Icc (0 : ℝ) 1, f x ≤ 1)
    (hk : ∀ x ∈ Ioo (0 : ℝ) 1, f x = arc x + k * x) : k ≤ 0 := by
  by_contra! hkpos
  let x := min (k / 2) (1 / 2)
  have hx : x ∈ Ioo (0 : ℝ) 1 := ⟨lt_min (by linarith) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num)⟩
  have hxk : x < k := (min_le_left _ _).trans_lt (by linarith)
  have h₁ : 1 - x ^ 2 ≤ arc x := by
    have h₂ := (arc_mem hx).1
    have h₃ := (arc_mem hx).2
    nlinarith only [arc_sq hx, mul_nonneg h₂.le (sub_nonneg.mpr h₃.le)]
  have h₄ := hfu x (Ioo_subset_Icc_self hx)
  rw [hk x hx] at h₄
  nlinarith only [h₁, h₄, mul_pos hx.1 (sub_pos.mpr hxk)]

theorem slice_eq_sqrt {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Ioo 0 1)) (hg : ContinuousOn g (Ioo 0 1))
    (hfi : IntervalIntegrable f volume 0 1) (hgi : IntervalIntegrable g volume 0 1)
    (hfu : ∀ x ∈ Icc (0 : ℝ) 1, f x ≤ 1)
    (hgu : ∀ x ∈ Icc (0 : ℝ) 1, g x ≤ 1)
    (hbound : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, y * f x + x * g y ≤ 1)
    (harea : Real.pi / 2 ≤ ∫ x in (0 : ℝ)..1, (f x + g x)) :
    ∀ x ∈ Ioo (0 : ℝ) 1, f x = Real.sqrt (1 - x ^ 2) ∧ g x = Real.sqrt (1 - x ^ 2) := by
  have heq := contact hf hg hfi hgi hbound harea
  have hbound' : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, y * g x + x * f y ≤ 1 :=
    fun x hx y hy ↦ by simpa [add_comm] using hbound y hy x hx
  have harea' : Real.pi / 2 ≤ ∫ x in (0 : ℝ)..1, (g x + f x) := by
    simpa [add_comm] using harea
  obtain ⟨k, hk⟩ := arc_affine hg hbound heq
  obtain ⟨l, hl⟩ := arc_affine hf hbound' (contact hg hf hgi hfi hbound' harea')
  have hk₀ := arc_coefficient_nonpos hfu hk
  have hl₀ := arc_coefficient_nonpos hgu hl
  have hx : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hy := arc_mem hx
  have hswap : arc (arc (1 / 2)) = 1 / 2 := by
    change Real.sqrt (1 - arc (1 / 2) ^ 2) = 1 / 2
    rw [arc_sq hx, show (1 : ℝ) - (1 - (1 / 2) ^ 2) = (1 / 2) ^ 2 by ring,
      Real.sqrt_sq_eq_abs, abs_of_nonneg (by norm_num)]
  have h := heq (1 / 2) hx
  rw [hk _ hx, hl _ hy, hswap] at h
  have hs : k + l = 0 := by
    have hprod : (1 / 2 : ℝ) * arc (1 / 2) * (k + l) = 0 := by
      nlinarith only [h, arc_sq hx]
    exact (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero (by norm_num) hy.1.ne')
  have hkz : k = 0 := by linarith
  have hlz : l = 0 := by linarith
  intro x hx'
  simpa [hkz, hlz, arc] using And.intro (hk x hx') (hl x hx')

end OMA.Mo408288








open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace OMA.Mo408288

abbrev XY := ℝ × ℝ

def horizontalSlice (C : Set XY) (y : ℝ) : Set ℝ :=
  {x | (x, y) ∈ C}

noncomputable def leftEnd (C : Set XY) (y : ℝ) : ℝ :=
  sInf (horizontalSlice C y)

noncomputable def rightEnd (C : Set XY) (y : ℝ) : ℝ :=
  sSup (horizontalSlice C y)

def inBox (C : Set XY) : Prop :=
  C ⊆ Icc (-1) 1 ×ˢ Icc (-1) 1

lemma horizontalSlice_compact {C : Set XY} (hC : IsCompact C) (hBox : inBox C) (y : ℝ) :
    IsCompact (horizontalSlice C y) := by
  have hcont : Continuous (fun x : ℝ => (x, y)) := continuous_id.prodMk continuous_const
  have hc : IsClosed (horizontalSlice C y) := hC.isClosed.preimage hcont
  exact isCompact_Icc.of_isClosed_subset hc fun x hx => (hBox hx).1

lemma horizontalSlice_nonempty {C : Set XY} (hVert : ∀ y ∈ Icc (-1 : ℝ) 1, (0, y) ∈ C)
    {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) : (horizontalSlice C y).Nonempty :=
  ⟨0, hVert y hy⟩

lemma leftEnd_mem {C : Set XY} (hC : IsCompact C) (hBox : inBox C)
    (hVert : ∀ y ∈ Icc (-1 : ℝ) 1, (0, y) ∈ C) {y : ℝ}
    (hy : y ∈ Icc (-1 : ℝ) 1) : (leftEnd C y, y) ∈ C :=
  (horizontalSlice_compact hC hBox y).sInf_mem (horizontalSlice_nonempty hVert hy)

lemma rightEnd_mem {C : Set XY} (hC : IsCompact C) (hBox : inBox C)
    (hVert : ∀ y ∈ Icc (-1 : ℝ) 1, (0, y) ∈ C) {y : ℝ}
    (hy : y ∈ Icc (-1 : ℝ) 1) : (rightEnd C y, y) ∈ C :=
  (horizontalSlice_compact hC hBox y).sSup_mem (horizontalSlice_nonempty hVert hy)

lemma leftEnd_le {C : Set XY} (hC : IsCompact C) (hBox : inBox C) {x y : ℝ}
    (hxy : (x, y) ∈ C) : leftEnd C y ≤ x :=
  csInf_le (horizontalSlice_compact hC hBox y).bddBelow hxy

lemma le_rightEnd {C : Set XY} (hC : IsCompact C) (hBox : inBox C) {x y : ℝ}
    (hxy : (x, y) ∈ C) : x ≤ rightEnd C y :=
  le_csSup (horizontalSlice_compact hC hBox y).bddAbove hxy

lemma horizontalSlice_eq {C : Set XY} (hC : IsCompact C) (hCv : Convex ℝ C)
    (hBox : inBox C) (hVert : ∀ y ∈ Icc (-1 : ℝ) 1, (0, y) ∈ C) {y : ℝ}
    (hy : y ∈ Icc (-1 : ℝ) 1) :
    horizontalSlice C y = Icc (leftEnd C y) (rightEnd C y) := by
  have hc : Convex ℝ (horizontalSlice C y) := by
    intro x hx z hz a b ha hb hab
    change (a • x + b • z, y) ∈ C
    have hm := hCv hx hz ha hb hab
    change (a * x + b * z, a * y + b * y) ∈ C at hm
    simpa only [← add_mul, hab, one_mul, smul_eq_mul] using hm
  refine Subset.antisymm (fun x hx => ⟨leftEnd_le hC hBox hx, le_rightEnd hC hBox hx⟩) ?_
  rw [← segment_eq_Icc (le_trans (leftEnd_le hC hBox (hVert y hy))
    (le_rightEnd hC hBox (hVert y hy)))]
  exact hc.segment_subset (leftEnd_mem hC hBox hVert hy) (rightEnd_mem hC hBox hVert hy)

lemma concave_rightEnd {C : Set XY} (hC : IsCompact C) (hCv : Convex ℝ C)
    (hBox : inBox C) (hVert : ∀ y ∈ Icc (-1 : ℝ) 1, (0, y) ∈ C) :
    ConcaveOn ℝ (Icc (-1 : ℝ) 1) (rightEnd C) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro y hy z hz a b ha hb hab
  exact le_rightEnd hC hBox
    (hCv (rightEnd_mem hC hBox hVert hy) (rightEnd_mem hC hBox hVert hz) ha hb hab)

lemma convex_leftEnd {C : Set XY} (hC : IsCompact C) (hCv : Convex ℝ C)
    (hBox : inBox C) (hVert : ∀ y ∈ Icc (-1 : ℝ) 1, (0, y) ∈ C) :
    ConvexOn ℝ (Icc (-1 : ℝ) 1) (leftEnd C) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro y hy z hz a b ha hb hab
  exact leftEnd_le hC hBox
    (hCv (leftEnd_mem hC hBox hVert hy) (leftEnd_mem hC hBox hVert hz) ha hb hab)

noncomputable def chordEnd (C : Set XY) (y : ℝ) : ℝ :=
  (rightEnd C y - leftEnd C (-y)) / 2

def curvatureDet (p q : XY) : ℝ := p.1 * q.2 - p.2 * q.1

def boundedChords (C : Set XY) : Prop :=
  ∀ ⦃a b c d : XY⦄, a ∈ C → b ∈ C → c ∈ C → d ∈ C →
    |curvatureDet (a - b) (c - d)| ≤ 4

lemma segmentEnd_nonneg {C : Set XY} (hC : IsCompact C) (hBox : inBox C)
    (hVert : ∀ y ∈ Icc (-1 : ℝ) 1, (0, y) ∈ C) {y : ℝ}
    (hy : y ∈ Icc (-1 : ℝ) 1) : 0 ≤ chordEnd C y := by
  have hn : -y ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  unfold chordEnd
  linarith [leftEnd_le hC hBox (hVert (-y) hn), le_rightEnd hC hBox (hVert y hy)]

lemma segmentEnd_le_one {C : Set XY} (hC : IsCompact C) (hBox : inBox C)
    (hVert : ∀ y ∈ Icc (-1 : ℝ) 1, (0, y) ∈ C) {y : ℝ}
    (hy : y ∈ Icc (-1 : ℝ) 1) : chordEnd C y ≤ 1 := by
  have hn : -y ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  unfold chordEnd
  linarith [(hBox (rightEnd_mem hC hBox hVert hy)).1.2,
    (hBox (leftEnd_mem hC hBox hVert hn)).1.1]

lemma chordEnd_constraint {C : Set XY} (hC : IsCompact C) (hBox : inBox C)
    (hVert : ∀ y ∈ Icc (-1 : ℝ) 1, (0, y) ∈ C) (hDet : boundedChords C)
    {y v : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    v * chordEnd C y + y * chordEnd C (-v) ≤ 1 := by
  have hy' : y ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hy.1], hy.2⟩
  have hyn : -y ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hv' : v ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hv.1], hv.2⟩
  have hvn : -v ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have h := (abs_le.mp (hDet (rightEnd_mem hC hBox hVert hy')
    (leftEnd_mem hC hBox hVert hyn)
    (rightEnd_mem hC hBox hVert hvn)
    (leftEnd_mem hC hBox hVert hv'))).1
  simp only [curvatureDet, Prod.fst_sub, Prod.snd_sub] at h
  simp only [chordEnd, neg_neg]
  linarith only [h, show
    (rightEnd C y - leftEnd C (-y)) * (-v - v) -
      (y - -y) * (rightEnd C (-v) - leftEnd C v) =
      -4 * (v * ((rightEnd C y - leftEnd C (-y)) / 2) +
        y * ((rightEnd C (-v) - leftEnd C v) / 2)) by ring]

end OMA.Mo408288


namespace OMA.Mo408288

lemma rightEnd_cont {C : Set XY} (hC : IsCompact C) (hCv : Convex ℝ C)
    (hBox : inBox C) (hVert : ∀ y ∈ Icc (-1 : ℝ) 1, (0, y) ∈ C) :
    ContinuousOn (rightEnd C) (Ioo (-1) 1) := by
  simpa only [interior_Icc] using (concave_rightEnd hC hCv hBox hVert).continuousOn_interior

lemma leftEnd_cont {C : Set XY} (hC : IsCompact C) (hCv : Convex ℝ C)
    (hBox : inBox C) (hVert : ∀ y ∈ Icc (-1 : ℝ) 1, (0, y) ∈ C) :
    ContinuousOn (leftEnd C) (Ioo (-1) 1) := by
  simpa only [interior_Icc] using (convex_leftEnd hC hCv hBox hVert).continuousOn_interior

lemma cont_intervalIntegrable {f : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Ioo a b)) (hB : ∀ x ∈ Ioo a b, ‖f x‖ ≤ M) :
    IntervalIntegrable f volume a b := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
  rw [integrableOn_Icc_iff_integrableOn_Ioo]
  refine IntegrableOn.of_bound (by simp [Real.volume_Ioo]) (hf.aestronglyMeasurable measurableSet_Ioo)
    M ?_
  exact (ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall hB)

lemma chordEnd_cont {C : Set XY} (hC : IsCompact C) (hCv : Convex ℝ C)
    (hBox : inBox C) (hVert : ∀ y ∈ Icc (-1 : ℝ) 1, (0, y) ∈ C) :
    ContinuousOn (chordEnd C) (Ioo (-1) 1) := by
  apply ((rightEnd_cont hC hCv hBox hVert).sub
    ((leftEnd_cont hC hCv hBox hVert).comp continuous_neg.continuousOn ?_)).div_const
  exact fun y hy => ⟨by linarith [hy.2], by linarith [hy.1]⟩

lemma volume_eq_horizontalSlices {C : Set XY} (hC : IsCompact C) (hCv : Convex ℝ C)
    (hBox : inBox C) (hVert : ∀ y ∈ Icc (-1 : ℝ) 1, (0, y) ∈ C) :
    volume C = ENNReal.ofReal (2 * ∫ y in (0 : ℝ)..1, (chordEnd C y + chordEnd C (-y))) := by
  let w : ℝ → ℝ := fun y => rightEnd C y - leftEnd C y
  have hw_cont : ContinuousOn w (Ioo (-1 : ℝ) 1) :=
    (rightEnd_cont hC hCv hBox hVert).sub (leftEnd_cont hC hCv hBox hVert)
  have hw_bounds : ∀ y ∈ Icc (-1 : ℝ) 1, 0 ≤ w y ∧ w y ≤ 2 := by
    intro y hy
    constructor
    · dsimp [w]
      linarith [leftEnd_le hC hBox (hVert y hy), le_rightEnd hC hBox (hVert y hy)]
    · dsimp [w]
      linarith [(hBox (rightEnd_mem hC hBox hVert hy)).1.2,
        (hBox (leftEnd_mem hC hBox hVert hy)).1.1]
  have hw_int := cont_intervalIntegrable (by norm_num : (-1 : ℝ) ≤ 1) hw_cont
    (M := 2) fun y hy => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hw_bounds y (Ioo_subset_Icc_self hy)).1]
      exact (hw_bounds y (Ioo_subset_Icc_self hy)).2
  have hw_int₁ := hw_int.mono_set
    (uIcc_subset_uIcc (show (0 : ℝ) ∈ [[-1, 1]] by norm_num) right_mem_uIcc)
  have hw_int₂ := hw_int.mono_set
    (uIcc_subset_uIcc left_mem_uIcc (show (0 : ℝ) ∈ [[-1, 1]] by norm_num))
  have hneg : IntervalIntegrable (fun y => w (-y)) volume 0 1 :=
    cont_intervalIntegrable zero_le_one
      (hw_cont.comp continuous_neg.continuousOn fun y hy =>
        ⟨by linarith [hy.2], by linarith [hy.1]⟩) fun y hy => by
        have h : -y ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
        rw [Real.norm_eq_abs, abs_of_nonneg (hw_bounds (-y) h).1]
        exact (hw_bounds (-y) h).2
  have hcombine : (∫ y in (-1 : ℝ)..1, w y) =
      2 * ∫ y in (0 : ℝ)..1, (chordEnd C y + chordEnd C (-y)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hw_int₂ hw_int₁,
      ← show (∫ y in (0 : ℝ)..1, w (-y)) = ∫ y in (-1 : ℝ)..0, w y by
        simpa using intervalIntegral.integral_comp_neg (f := w) (a := (0 : ℝ)) (b := 1),
      ← intervalIntegral.integral_add hneg hw_int₁,
      ← intervalIntegral.integral_const_mul]
    congr 1 with y
    dsimp [w, chordEnd]
    rw [neg_neg]
    ring
  rw [← hcombine, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← integral_Icc_eq_integral_Ioc]
  rw [ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp hw_int)
    ((ae_restrict_iff' measurableSet_Icc).mpr (.of_forall fun y hy => (hw_bounds y hy).1))]
  change ((volume : Measure ℝ).prod (volume : Measure ℝ)) C = _
  rw [Measure.prod_apply_symm hC.isClosed.measurableSet, ← lintegral_indicator measurableSet_Icc]
  apply lintegral_congr
  intro y
  change volume (horizontalSlice C y) = (Icc (-1 : ℝ) 1).indicator (fun y => ENNReal.ofReal (w y)) y
  by_cases hy : y ∈ Icc (-1 : ℝ) 1
  · rw [indicator_of_mem hy, horizontalSlice_eq hC hCv hBox hVert hy, Real.volume_Icc]
  · rw [indicator_of_notMem hy]
    have he : horizontalSlice C y = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => hy (hBox hx).2
    rw [he, measure_empty]

end OMA.Mo408288





namespace OMA.Mo408288

noncomputable def circleWidth (y : ℝ) : ℝ := Real.sqrt (1 - y ^ 2)

lemma circleWidth_pos {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) : 0 < circleWidth y :=
  Real.sqrt_pos.2 (by nlinarith [mul_pos (sub_pos.mpr hy.2) (add_pos_of_pos_of_nonneg
    (show 0 < 1 + y by linarith [hy.1]) (show (0 : ℝ) ≤ 0 by rfl))])

lemma circleWidth_sq {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) :
    circleWidth y ^ 2 = 1 - y ^ 2 := by
  apply Real.sq_sqrt
  nlinarith [mul_pos (sub_pos.mpr hy.2) (show 0 < 1 + y by linarith [hy.1])]

lemma circleWidth_deriv {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt circleWidth (-y / circleWidth y) y := by
  have hp : 0 < 1 - y ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hy.2) (show 0 < 1 + y by linarith [hy.1])]
  have hd : HasDerivAt (fun z : ℝ => 1 - z ^ 2) (0 - 2 * y ^ 1 * 1) y :=
    (hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_id y).pow 2)
  have h : HasDerivAt circleWidth (1 / (2 * circleWidth y) * (0 - 2 * y ^ 1 * 1)) y :=
    (Real.hasDerivAt_sqrt hp.ne').comp y hd
  rw [show 1 / (2 * circleWidth y) * (0 - 2 * y ^ 1 * 1) = -y / circleWidth y by
    field_simp [(circleWidth_pos hy).ne']
    <;> ring] at h
  exact h

lemma rightEnd_support {C : Set XY} (hC : IsCompact C)
    (hBox : inBox C) (hVert : ∀ y ∈ Icc (-1 : ℝ) 1, (0, y) ∈ C)
    (hDet : boundedChords C)
    (hChord : ∀ y ∈ Ioo (-1 : ℝ) 1, chordEnd C y = circleWidth y)
    {y t : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) (ht : t ∈ Ioo (-1 : ℝ) 1) :
    rightEnd C t - rightEnd C y ≤ (t - y) * (-y / circleWidth y) := by
  have ht' := Ioo_subset_Icc_self ht
  have hyn : -y ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have left := leftEnd_mem hC hBox hVert (Ioo_subset_Icc_self hyn)
  have right := rightEnd_mem hC hBox hVert ht'
  by_cases hz : y = 0
  · subst y
    have hb := (abs_le.mp (hDet right left (hVert 1 (by norm_num)) (hVert (-1) (by norm_num)))).2
    simp only [neg_zero, zero_div, mul_zero, curvatureDet, Prod.fst_sub, Prod.snd_sub,
      sub_self, mul_zero, sub_zero] at hb ⊢
    have hc := hChord 0 (by norm_num)
    norm_num [chordEnd, circleWidth] at hc
    linarith
  let v := circleWidth y
  have hv : 0 < v := circleWidth_pos hy
  have hvsq : v ^ 2 = 1 - y ^ 2 := circleWidth_sq hy
  have hv1 : v < 1 := by nlinarith [sq_pos_of_ne_zero hz]
  have hvi : v ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, hv1⟩
  have hvn : -v ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hsv : circleWidth v = |y| := by
    unfold circleWidth
    rw [show 1 - v ^ 2 = y ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  have hsv' : circleWidth (-v) = |y| := by
    simpa only [circleWidth, neg_sq] using hsv
  have hdiff := hChord y hy
  change (rightEnd C y - leftEnd C (-y)) / 2 = v at hdiff
  have hdiff' : rightEnd C y - leftEnd C (-y) = 2 * v := by linarith
  rw [← mul_div_assoc, le_div_iff₀ hv]
  rcases lt_or_gt_of_ne hz with hy0 | hy0
  · have hcross := (abs_le.mp (hDet right left
        (rightEnd_mem hC hBox hVert (Ioo_subset_Icc_self hvi))
        (leftEnd_mem hC hBox hVert (Ioo_subset_Icc_self hvn)))).2
    have hcoord := hChord v hvi
    rw [hsv, abs_of_neg hy0] at hcoord
    unfold chordEnd at hcoord
    have hcoord' : rightEnd C v - leftEnd C (-v) = -2 * y := by linarith
    simp only [curvatureDet, Prod.fst_sub, Prod.snd_sub] at hcross
    rw [hcoord'] at hcross
    nlinarith only [hcross, hvsq, congr_arg (fun q => q * v) hdiff']
  · have hcross := (abs_le.mp (hDet right left
        (leftEnd_mem hC hBox hVert (Ioo_subset_Icc_self hvi))
        (rightEnd_mem hC hBox hVert (Ioo_subset_Icc_self hvn)))).2
    have hcoord := hChord (-v) hvn
    rw [hsv', abs_of_pos hy0] at hcoord
    simp only [chordEnd, neg_neg] at hcoord
    have hcoord' : leftEnd C v - rightEnd C (-v) = -2 * y := by linarith
    simp only [curvatureDet, Prod.fst_sub, Prod.snd_sub] at hcross
    rw [hcoord'] at hcross
    nlinarith only [hcross, hvsq, congr_arg (fun q => q * v) hdiff']

lemma rightEnd_eq_circleWidth {C : Set XY} (hC : IsCompact C)
    (hBox : inBox C) (hVert : ∀ y ∈ Icc (-1 : ℝ) 1, (0, y) ∈ C)
    (hEast : (1, 0) ∈ C) (hDet : boundedChords C)
    (hChord : ∀ y ∈ Ioo (-1 : ℝ) 1, chordEnd C y = circleWidth y)
    {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) : rightEnd C y = circleWidth y := by
  have hcont : ContinuousOn (fun y : ℝ => -y / circleWidth y) (Ioo (-1 : ℝ) 1) :=
    continuous_neg.continuousOn.div ((by unfold circleWidth; fun_prop :
      Continuous circleWidth).continuousOn) (fun t ht => (circleWidth_pos ht).ne')
  have hd : ∀ y ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt (fun t => rightEnd C t - circleWidth t) 0 y := by
    intro z hz
    have hr := hasDerivAt_of_supportingSlopes isOpen_Ioo hcont
      (fun y hy t ht => rightEnd_support hC hBox hVert hDet hChord hy ht) hz
    change HasDerivAt (rightEnd C - circleWidth) 0 z
    rw [← sub_self (-z / circleWidth z)]
    exact hr.sub (circleWidth_deriv hz)
  have heq := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo _ _).isPreconnected
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).deriv) hy (show (0 : ℝ) ∈ Ioo (-1) 1 by norm_num)
  have hzero : rightEnd C 0 = 1 :=
    le_antisymm (hBox (rightEnd_mem hC hBox hVert (by norm_num))).1.2
      (le_rightEnd hC hBox hEast)
  norm_num [hzero, circleWidth] at heq
  simpa [circleWidth, sub_eq_zero] using heq

def unitQuadraticDisk : Set XY := {p | p.1 ^ 2 + p.2 ^ 2 ≤ 1}

lemma eq_unitQuadraticDisk_of_chords {C : Set XY} (hC : IsCompact C) (hCv : Convex ℝ C)
    (hBox : inBox C) (hVert : ∀ y ∈ Icc (-1 : ℝ) 1, (0, y) ∈ C)
    (hEast : (1, 0) ∈ C) (hDet : boundedChords C)
    (hChord : ∀ y ∈ Ioo (-1 : ℝ) 1, chordEnd C y = circleWidth y) :
    C = unitQuadraticDisk := by
  have hs : ∀ y ∈ Ioo (-1 : ℝ) 1, horizontalSlice C y = Icc (-circleWidth y) (circleWidth y) := by
    intro y hy
    have hneg : -y ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hr := rightEnd_eq_circleWidth hC hBox hVert hEast hDet hChord hy
    have hr' := rightEnd_eq_circleWidth hC hBox hVert hEast hDet hChord hneg
    have hl := hChord (-y) hneg
    simp only [chordEnd, neg_neg] at hl
    rw [hr'] at hl
    have hneg_width : circleWidth (-y) = circleWidth y := by simp [circleWidth]
    rw [hneg_width] at hl
    have hl' : leftEnd C y = -circleWidth y := by linarith
    rw [horizontalSlice_eq hC hCv hBox hVert (Ioo_subset_Icc_self hy), hr, hl']
  have hm : ∀ x y : ℝ, y ∈ Ioo (-1 : ℝ) 1 → ((x, y) ∈ C ↔ (x, y) ∈ unitQuadraticDisk) := by
    intro x y hy
    change x ∈ horizontalSlice C y ↔ x ^ 2 + y ^ 2 ≤ 1
    rw [hs y hy, mem_Icc, ← abs_le]
    have hsq := circleWidth_sq hy
    have hp := circleWidth_pos hy
    constructor
    · intro h
      have hb := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ circleWidth y + |x| by positivity)
      nlinarith [sq_abs x]
    · intro h
      by_contra! hn
      have hb := mul_pos (sub_pos.mpr hn) (show 0 < |x| + circleWidth y by positivity)
      nlinarith [sq_abs x]
  have hDiskClosed : IsClosed unitQuadraticDisk := isClosed_le (by fun_prop) continuous_const
  have hZero : (0 : XY) ∈ C := hVert 0 (by norm_num)
  ext p
  have extend {A B : Set XY} (hAB : ∀ x y : ℝ, y ∈ Ioo (-1 : ℝ) 1 → ((x, y) ∈ A → (x, y) ∈ B))
      (hAc : Convex ℝ A) (h0 : (0 : XY) ∈ A) (hB : IsClosed B)
      (hp : p ∈ A) (hY : p.2 ∈ Icc (-1 : ℝ) 1) : p ∈ B := by
    apply closure_minimal ?_ hB
      (segment_subset_closure_openSegment (right_mem_segment ℝ (0 : XY) p))
    intro q hq
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hq
    have hb1 : b < 1 := by linarith
    have hqY : (a • (0 : XY) + b • p).2 ∈ Ioo (-1 : ℝ) 1 := by
      change a * 0 + b * p.2 ∈ Ioo (-1 : ℝ) 1
      constructor <;> nlinarith only [mul_nonneg hb.le (by linarith [hY.1] : 0 ≤ p.2 + 1),
        mul_nonneg hb.le (by linarith [hY.2] : 0 ≤ 1 - p.2), hb1]
    exact hAB _ _ hqY (hAc h0 hp ha.le hb.le hab)
  constructor
  · intro hp
    exact extend (fun x y hy => (hm x y hy).mp) hCv hZero hDiskClosed hp (hBox hp).2
  · intro hp
    have hy : p.2 ∈ Icc (-1 : ℝ) 1 := by
      change p.1 ^ 2 + p.2 ^ 2 ≤ 1 at hp
      constructor <;> nlinarith [sq_nonneg p.1]
    by_cases hi : p.2 ∈ Ioo (-1 : ℝ) 1
    · exact (hm p.1 p.2 hi).mpr hp
    · obtain ⟨x, y⟩ := p
      have hy' : y = -1 ∨ y = 1 := by
        simp only [mem_Ioo, not_and_or, not_lt] at hi
        rcases hi with h | h
        · exact Or.inl (le_antisymm h hy.1)
        · exact Or.inr (le_antisymm hy.2 h)
      change x ^ 2 + y ^ 2 ≤ 1 at hp
      have hx : x = 0 := by rcases hy' with h | h <;> rw [h] at hp <;> nlinarith
      subst x
      exact hVert y hy

end OMA.Mo408288







open Set MeasureTheory
open scoped ENNReal

namespace OMA.Mo408288

open OMA.S_mo_408288

private noncomputable def planeCoordinates : Plane ≃L[ℝ] (ℝ × ℝ) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).trans
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)

private theorem planeCoordinates_measurePreserving : MeasurePreserving planeCoordinates :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

private theorem volume_planeCoordinates_image {C : Set Plane} (h : IsCompact C) :
    volume (planeCoordinates '' C) = volume C := by
  have himage : MeasurableSet (planeCoordinates '' C) :=
    (h.image planeCoordinates.continuous).measurableSet
  have he := planeCoordinates_measurePreserving.measure_preimage himage.nullMeasurableSet
  rw [Set.preimage_image_eq _ planeCoordinates.injective] at he
  exact he.symm

private noncomputable def halfFirst : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) where
  toFun p := (p.1 / 2, p.2)
  invFun p := (2 * p.1, p.2)
  left_inv p := Prod.ext (by dsimp; ring) rfl
  right_inv p := Prod.ext (by dsimp; ring) rfl
  map_add' p q := Prod.ext (by change (p.1 + q.1) / 2 = p.1 / 2 + q.1 / 2; ring) rfl
  map_smul' r p := Prod.ext (by change (r * p.1) / 2 = r * (p.1 / 2); ring) rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

noncomputable def normalizedCoordinates : Plane ≃L[ℝ] (ℝ × ℝ) :=
  planeCoordinates.trans halfFirst

@[simp] theorem normalizedCoordinates_apply (p : Plane) :
    normalizedCoordinates p = (p 0 / 2, p 1) := rfl

@[simp] theorem normalizedCoordinates_symm_apply_zero (q : ℝ × ℝ) :
    normalizedCoordinates.symm q 0 = 2 * q.1 := by
  have h := congrArg Prod.fst (normalizedCoordinates.apply_symm_apply q)
  simp only [normalizedCoordinates_apply] at h
  linarith

@[simp] theorem normalizedCoordinates_symm_apply_one (q : ℝ × ℝ) :
    normalizedCoordinates.symm q 1 = q.2 := by
  have h := congrArg Prod.snd (normalizedCoordinates.apply_symm_apply q)
  simpa only [normalizedCoordinates_apply] using h

private theorem volume_halfFirst_image {C : Set (ℝ × ℝ)} (h : IsCompact C) :
    volume (halfFirst '' C) = (1 / 2 : ℝ≥0∞) * volume C := by
  have himage : MeasurableSet (halfFirst '' C) :=
    (h.image halfFirst.continuous).measurableSet
  have hfiber (y : ℝ) :
      (fun x : ℝ => (x, y)) ⁻¹' (halfFirst '' C) =
        (fun x : ℝ => 2 * x) ⁻¹' ((fun x : ℝ => (x, y)) ⁻¹' C) := by
    rw [halfFirst.image_eq_preimage_symm]
    rfl
  have hfactor : ENNReal.ofReal |(2 : ℝ)⁻¹| = (1 / 2 : ℝ≥0∞) := by
    rw [abs_of_pos (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num)]
    simp [one_div]
  have hfinite : (1 / 2 : ℝ≥0∞) ≠ ∞ := by
    rw [← hfactor]
    exact ENNReal.ofReal_ne_top
  change (volume.prod volume) (halfFirst '' C) = (1 / 2 : ℝ≥0∞) * (volume.prod volume) C
  rw [Measure.prod_apply_symm himage, Measure.prod_apply_symm h.measurableSet]
  simp_rw [hfiber, Real.volume_preimage_mul_left (by norm_num : (2 : ℝ) ≠ 0), hfactor]
  rw [lintegral_const_mul' _ _ hfinite]

theorem volume_normalizedCoordinates_image {C : Set Plane} (h : IsCompact C) :
    volume (normalizedCoordinates '' C) = (1 / 2 : ℝ≥0∞) * volume C := by
  change volume ((halfFirst ∘ planeCoordinates) '' C) = _
  rw [Set.image_comp halfFirst planeCoordinates C, volume_halfFirst_image (h.image planeCoordinates.continuous),
    volume_planeCoordinates_image h]

private theorem planeCoordinates_image_closedBall :
    planeCoordinates '' Metric.closedBall (0 : Plane) 1 =
      {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ 1} := by
  have hnorm (p : Plane) : ‖p‖ ^ 2 = (p 0)^2 + (p 1)^2 := by
    rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 => ℝ)]
    simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  rw [planeCoordinates.image_eq_preimage_symm]
  ext q
  let p := planeCoordinates.symm q
  change p ∈ Metric.closedBall (0 : Plane) 1 ↔ q.1 ^ 2 + q.2 ^ 2 ≤ 1
  rw [Metric.mem_closedBall, dist_zero_right]
  have heq : planeCoordinates p = q := planeCoordinates.apply_symm_apply q
  have hx : p 0 = q.1 := congrArg Prod.fst heq
  have hy : p 1 = q.2 := congrArg Prod.snd heq
  rw [← hx, ← hy, ← hnorm p]
  simpa only [one_pow] using
    (sq_le_sq₀ (norm_nonneg p) (zero_le_one : (0 : ℝ) ≤ 1)).symm

theorem isCompact_unitQuadraticDisk :
    IsCompact {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ 1} := by
  rw [← planeCoordinates_image_closedBall]
  exact (isCompact_closedBall _ _).image planeCoordinates.continuous

theorem convex_unitQuadraticDisk :
    Convex ℝ {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ 1} := by
  rw [← planeCoordinates_image_closedBall]
  exact (convex_closedBall _ _).linear_image planeCoordinates.toLinearEquiv.toLinearMap

theorem volume_unitQuadraticDisk :
    volume {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ 1} = ENNReal.ofReal Real.pi := by
  rw [← planeCoordinates_image_closedBall, volume_planeCoordinates_image (isCompact_closedBall _ _)]
  simp

theorem normalizedCoordinates_preimage_unitQuadraticDisk :
    normalizedCoordinates ⁻¹' {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ 1} =
      {p : Plane | (p 0)^2 / 4 + (p 1)^2 ≤ 1} := by
  ext p
  change (p 0 / 2)^2 + (p 1)^2 ≤ 1 ↔ (p 0)^2 / 4 + (p 1)^2 ≤ 1
  rw [show (p 0 / 2)^2 = (p 0)^2 / 4 by ring]

end OMA.Mo408288



namespace OMA.Mo408288

open OMA.S_mo_408288
open Set Polynomial
open scoped BigOperators

private lemma boundary_dist_sum
    (foci : Fin 3 → Plane) (bound : ℝ)
    (hshape : {p : Plane | (p 0)^2 / 4 + (p 1)^2 ≤ 1} =
      {p | ∑ i, dist p (foci i) ≤ bound})
    (p : Plane) (hp : (p 0)^2 / 4 + (p 1)^2 = 1) :
    ∑ i, dist p (foci i) = bound := by
  let F : ℝ → ℝ := fun s => ∑ i, dist (s • p) (foci i)
  have hF : Continuous F := by
    apply continuous_finsetSum
    intro i _
    exact (continuous_id.smul continuous_const).dist continuous_const
  have hmem : p ∈ {q : Plane | (q 0)^2 / 4 + (q 1)^2 ≤ 1} := hp.le
  rw [hshape] at hmem
  have hle : ∑ i, dist p (foci i) ≤ bound := hmem
  apply le_antisymm hle
  by_contra! hlt
  have hstrict : F 1 < bound := by simpa [F] using hlt
  obtain ⟨ε, hε, hball⟩ :=
    Metric.isOpen_iff.mp (isOpen_lt hF continuous_const) 1 hstrict
  let s : ℝ := 1 + ε / 2
  have hs : s ∈ Metric.ball (1 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg]
    · dsimp [s]
      linarith
    · dsimp [s]
      linarith
  have hsum : F s < bound := hball hs
  have hscaled : s • p ∈ {q : Plane | ∑ i, dist q (foci i) ≤ bound} := hsum.le
  rw [← hshape] at hscaled
  change ((s • p) 0)^2 / 4 + ((s • p) 1)^2 ≤ 1 at hscaled
  simp only [PiLp.smul_apply, smul_eq_mul, mul_pow] at hscaled
  have hs_sq : 1 < s^2 := by
    dsimp [s]
    nlinarith [sq_nonneg (ε / 2)]
  have heq : (s^2 * (p 0)^2) / 4 + s^2 * (p 1)^2 = s^2 := by
    calc
      _ = s^2 * ((p 0)^2 / 4 + (p 1)^2) := by ring
      _ = _ := by rw [hp, mul_one]
  linarith

private lemma eliminate_distances (u v w b : ℝ) (hb : b = u + v + w) :
    let E := b^2 + w^2 - u^2 - v^2
    let L := E^2 + 4*b^2*w^2 - 4*u^2*v^2
    L^2 - 16*E^2*b^2*w^2 = 0 := by
  intro E L
  -- Eliminate w from the squared relation for b - w.
  have hL : L = 4 * E * b * w := by
    dsimp [L, E]
    rw [hb]
    ring
  rw [hL]
  ring

theorem stretched_disk_not_three_ellipse :
    ¬ IsFilledThreeEllipse {p : Plane | (p 0)^2 / 4 + (p 1)^2 ≤ 1} := by
  rintro ⟨foci, bound, -, -, hshape⟩
  let p : ℝ → Plane := fun t =>
    WithLp.toLp 2 ![2 * (1 - t^2) / (1 + t^2), 2 * t / (1 + t^2)]
  have hp (t : ℝ) : (p t 0)^2 / 4 + (p t 1)^2 = 1 := by
    change (2 * (1 - t^2) / (1 + t^2))^2 / 4 + (2 * t / (1 + t^2))^2 = 1
    have hden : (1 + t^2) ≠ 0 := by positivity
    field_simp [hden]
    ring
  -- Clear the common denominator in the rational parametrization.
  let T : ℝ[X] := 1 + X^2
  let A (i : Fin 3) : ℝ[X] :=
    (2 * (1 - X^2) - C (foci i 0) * T)^2 + (2 * X - C (foci i 1) * T)^2
  let B : ℝ[X] := (C bound * T)^2
  let E : ℝ[X] := B + A 2 - A 0 - A 1
  let L : ℝ[X] := E^2 + 4*B*A 2 - 4*A 0*A 1
  let P : ℝ[X] := L^2 - 16*E^2*B*A 2
  have hroot (t : ℝ) : P.IsRoot t := by
    let u (i : Fin 3) : ℝ := (1 + t^2) * dist (p t) (foci i)
    let b : ℝ := bound * (1 + t^2)
    have hu : b = u 0 + u 1 + u 2 := by
      have h := boundary_dist_sum foci bound hshape (p t) (hp t)
      rw [Fin.sum_univ_three] at h
      dsimp [u, b]
      linear_combination -(1 + t^2) * h
    have hA (i : Fin 3) : (A i).eval t = (u i)^2 := by
      have hden : (1 + t^2) ≠ 0 := by positivity
      have h0 : (1 + t^2) * (p t 0 - foci i 0) =
          2 * (1 - t^2) - foci i 0 * (1 + t^2) := by
        change (1 + t^2) * (2 * (1 - t^2) / (1 + t^2) - foci i 0) = _
        field_simp [hden]
      have h1 : (1 + t^2) * (p t 1 - foci i 1) =
          2 * t - foci i 1 * (1 + t^2) := by
        change (1 + t^2) * (2 * t / (1 + t^2) - foci i 1) = _
        field_simp [hden]
      simp only [A, T, eval_add, eval_sub, eval_mul, eval_pow, eval_one,
        eval_ofNat, eval_X, eval_C]
      rw [← h0, ← h1]
      dsimp [u]
      simp only [mul_pow]
      rw [PiLp.dist_sq_eq_of_L2]
      simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs]
      ring
    have hB : B.eval t = b^2 := by simp [B, T, b]
    simpa only [Polynomial.IsRoot, P, L, E, eval_sub, eval_add, eval_mul, eval_ofNat, eval_pow, hA, hB,
      mul_assoc] using eliminate_distances (u 0) (u 1) (u 2) b hu
  have hP : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P
    (Set.infinite_univ.mono fun t _ => hroot t)
  -- The denominator vanishes at I and removes every focus-dependent term.
  let ev := Polynomial.eval₂ Complex.ofRealHom Complex.I
  have hT : T.eval₂ Complex.ofRealHom Complex.I = 0 := by
    simp [T, Complex.I_sq]
  have hA (i : Fin 3) : (A i).eval₂ Complex.ofRealHom Complex.I = 12 := by
    norm_num [A, hT, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_mul,
      mul_pow, Complex.I_sq]
  have hB : B.eval₂ Complex.ofRealHom Complex.I = 0 := by
    simp [B, hT, Polynomial.eval₂_pow, Polynomial.eval₂_mul]
  have hev := congrArg ev hP
  change P.eval₂ Complex.ofRealHom Complex.I = (0 : ℝ[X]).eval₂ Complex.ofRealHom Complex.I at hev
  norm_num [P, L, E, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_mul,
    hA, hB] at hev

end OMA.Mo408288



open Set MeasureTheory
open scoped ENNReal
namespace OMA.Mo408288

lemma convexIndependent_of_scores {v : Fin 4 → OMA.S_mo_408288.Plane}
    (score : Fin 4 → OMA.S_mo_408288.Plane →ₗ[ℝ] ℝ)
    (h : ∀ i j : Fin 4, j ≠ i → score i (v j) < score i (v i)) :
    ConvexIndependent ℝ v := by
  rw [convexIndependent_iff_notMem_convexHull_sdiff]
  intro i s hi
  have hsub : v '' (s \ {i}) ⊆ {p | score i p < score i (v i)} := by
    rintro _ ⟨j, hj, rfl⟩
    exact h i j (by simpa using hj.2)
  have hlt := convexHull_min hsub (convex_halfSpace_lt ⟨(score i).map_add, (score i).map_smul⟩ _) hi
  change score i (v i) < score i (v i) at hlt
  exact lt_irrefl _ hlt

lemma triangle_volume_le_four {C : Set OMA.S_mo_408288.Plane}
    (hCv : Convex ℝ C)
    (hQuad : ∀ v : Fin 4 → OMA.S_mo_408288.Plane, ConvexIndependent ℝ v →
      (∀ i, v i ∈ C) → volume (convexHull ℝ (range v)) ≤ 4)
    {a b c : OMA.S_mo_408288.Plane} (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C) :
    volume (convexHull ℝ ({a, b, c} : Set OMA.S_mo_408288.Plane)) ≤ 4 := by
  rw [volume_triangle]
  let Δ := det (b - a) (c - a)
  change ENNReal.ofReal (|Δ| / 2) ≤ 4
  by_cases hd : Δ = 0
  · simp [hd]
  have hsquare : 0 < Δ ^ 2 := sq_pos_of_ne_zero hd
  have hbound : ∀ t ∈ Ioo (0 : ℝ) 1, (1 - t ^ 2) * |Δ| / 2 ≤ 4 := by
    intro t ht
    let db := (1 - t) • c + t • b
    let da := (1 - t) • c + t • a
    let v : Fin 4 → OMA.S_mo_408288.Plane := ![a, b, db, da]
    let px : OMA.S_mo_408288.Plane →ₗ[ℝ] ℝ := EuclideanSpace.projₗ 0
    let py : OMA.S_mo_408288.Plane →ₗ[ℝ] ℝ := EuclideanSpace.projₗ 1
    let X := Δ • ((c 1 - a 1) • px - (c 0 - a 0) • py)
    let Y := Δ • ((b 0 - a 0) • py - (b 1 - a 1) • px)
    let score : Fin 4 → OMA.S_mo_408288.Plane →ₗ[ℝ] ℝ :=
      ![-X-Y, X-Y, X+2 • Y, -X+Y]
    have hx : ∀ i, X (v i) = X a + Δ ^ 2 * (![0, 1, t, 0] : Fin 4 → ℝ) i := by
      intro i
      fin_cases i <;>
        simp [X, v, px, py, db, da, PiLp.projₗ_apply, Δ, det] <;> ring_nf <;> simp
    have hy : ∀ i, Y (v i) = Y a + Δ ^ 2 * (![0, 0, 1-t, 1-t] : Fin 4 → ℝ) i := by
      intro i
      fin_cases i <;>
        simp [Y, v, px, py, db, da, PiLp.projₗ_apply, Δ, det] <;> ring_nf <;> simp
    have hvi : ConvexIndependent ℝ v := by
      apply convexIndependent_of_scores score
      intro i j hij
      have hpos := mul_pos hsquare ht.1
      have hone := mul_pos hsquare (sub_pos.mpr ht.2)
      fin_cases i <;> fin_cases j
      all_goals first | exact (hij rfl).elim | norm_num [score, hx, hy] <;> nlinarith only [hsquare, hpos, hone]
    have hmem : ∀ i, v i ∈ C := by
      have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le
      have hsum : (1 - t) + t = 1 := by ring
      intro i
      fin_cases i
      · exact ha
      · exact hb
      · exact hCv hc hb h1 ht.1.le hsum
      · exact hCv hc ha h1 ht.1.le hsum
    have harea := hQuad v hvi hmem
    have hr : range v = ({a, db, b, da} : Set OMA.S_mo_408288.Plane) := by
      ext p
      simp [v, Matrix.range_cons, or_comm, or_left_comm, or_assoc]
    rw [hr] at harea
    have hl := le_trans (le_volume_quad a db b da) harea
    have hproduct : det (db - a) (da - b) = (1 - t ^ 2) * Δ := by
      simp [db, da, Δ, det]
      ring
    rw [hproduct, abs_mul, abs_of_nonneg (by nlinarith [mul_pos ht.1 (sub_pos.mpr ht.2)]),
      ← ENNReal.ofReal_ofNat (n := 4)] at hl
    exact (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 4)).mp hl
  have hclosed : IsClosed {t : ℝ | (1 - t ^ 2) * |Δ| / 2 ≤ 4} :=
    isClosed_le (by fun_prop) continuous_const
  have hzero : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    norm_num
  have h := closure_minimal (fun t ht => hbound t ht) hclosed hzero
  change (1 - (0 : ℝ) ^ 2) * |Δ| / 2 ≤ 4 at h
  exact ENNReal.ofReal_le_ofReal (by simpa using h) |>.trans_eq (by norm_num)

lemma hullFour_le_four {C : Set OMA.S_mo_408288.Plane}
    (hCv : Convex ℝ C)
    (hQuad : ∀ v : Fin 4 → OMA.S_mo_408288.Plane, ConvexIndependent ℝ v →
      (∀ i, v i ∈ C) → volume (convexHull ℝ (range v)) ≤ 4)
    (v : Fin 4 → OMA.S_mo_408288.Plane) (hv : ∀ i, v i ∈ C) :
    volume (convexHull ℝ (range v)) ≤ 4 := by
  classical
  by_cases hvi : ConvexIndependent ℝ v
  · exact hQuad v hvi hv
  rw [convexIndependent_iff_notMem_convexHull_sdiff] at hvi
  push Not at hvi
  obtain ⟨i, s, hi⟩ := hvi
  let w : Fin 3 → OMA.S_mo_408288.Plane := v ∘ i.succAbove
  have ho : v i ∈ convexHull ℝ (range w) := by
    refine convexHull_mono ?_ hi
    rintro _ ⟨j, hj, rfl⟩
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (show j ≠ i by simpa using hj.2)
    exact ⟨k, by simp [w, hk]⟩
  have hsub : convexHull ℝ (range v) ⊆ convexHull ℝ (range w) := by
    apply convexHull_min _ (convex_convexHull ℝ _)
    rintro _ ⟨j, rfl⟩
    by_cases hj : j = i
    · simpa [hj] using ho
    · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hj
      exact subset_convexHull ℝ _ ⟨k, by simp [w, hk]⟩
  apply (measure_mono hsub).trans
  have hw : range w = ({w 0, w 1, w 2} : Set OMA.S_mo_408288.Plane) := by
    ext p
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · simp only [mem_insert_iff, mem_singleton_iff]
      rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  rw [hw]
  exact triangle_volume_le_four hCv hQuad (hv _) (hv _) (hv _)

end OMA.Mo408288







open Set MeasureTheory
open scoped ENNReal
namespace OMA.Mo408288

open OMA.S_mo_408288

noncomputable def planePoint (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

noncomputable def rhombusVertices : Fin 4 → Plane :=
  ![planePoint 2 0, planePoint (-2) 0, planePoint 0 1, planePoint 0 (-1)]

noncomputable def rhombus : Set Plane := convexHull ℝ (range rhombusVertices)

lemma rhombus_quadrilateral : IsConvexQuadrilateral rhombus := by
  refine ⟨rhombusVertices, ?_, rfl⟩
  let px : Plane →ₗ[ℝ] ℝ := EuclideanSpace.projₗ 0
  let py : Plane →ₗ[ℝ] ℝ := EuclideanSpace.projₗ 1
  let score : Fin 4 → Plane →ₗ[ℝ] ℝ := ![px, -px, py, -py]
  apply convexIndependent_of_scores score
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals first | exact (hij rfl).elim | norm_num [score, rhombusVertices, planePoint, px, py, PiLp.projₗ_apply]

lemma rhombus_area : volume rhombus = 4 := by
  let a := planePoint 2 0
  let b := planePoint (-2) 0
  let c := planePoint 0 1
  let d := planePoint 0 (-1)
  have hab : (0 : Plane) ∈ segment ℝ a b := by
    refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext i
    fin_cases i <;> norm_num [a, b, planePoint]
  have hcd : (0 : Plane) ∈ segment ℝ c d := by
    refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext i
    fin_cases i <;> norm_num [c, d, planePoint]
  have h := volume_quad_of_cross a b c d ⟨0, hab, hcd⟩
  have hr : range rhombusVertices = ({a,b,c,d} : Set Plane) := by
    ext p
    simp [rhombusVertices, Matrix.range_cons, a, b, c, d, or_comm, or_left_comm, or_assoc]
  unfold rhombus
  rw [hr, h]
  norm_num [a, b, c, d, det, planePoint]

lemma rhombusVertex_mem (i : Fin 4) : rhombusVertices i ∈ rhombus :=
  subset_convexHull ℝ _ ⟨i, rfl⟩

lemma det_normalized (a b c d : Plane) :
    det (b-a) (d-c) =
      2 * curvatureDet (normalizedCoordinates b - normalizedCoordinates a)
        (normalizedCoordinates d - normalizedCoordinates c) := by
  simp only [det, PiLp.sub_apply, normalizedCoordinates_apply, curvatureDet,
    Prod.fst_sub, Prod.snd_sub]
  ring

lemma normalized_bound {C : Set Plane} (hC : IsAdmissibleRegion rhombus C) :
    boundedChords (normalizedCoordinates '' C) := by
  rintro _ _ _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ ⟨c, hc, rfl⟩ ⟨d, hd, rfl⟩
  have hQuad : ∀ v : Fin 4 → Plane, ConvexIndependent ℝ v →
      (∀ i, v i ∈ C) → volume (convexHull ℝ (range v)) ≤ 4 := by
    intro v hv hm
    rw [← rhombus_area]
    exact hC.2.2.2 _ ⟨v, hv, rfl⟩
      (convexHull_min (by rintro _ ⟨i, rfl⟩; exact hm i) hC.2.1)
  let v : Fin 4 → Plane := ![b, a, d, c]
  have hv : ∀ i, v i ∈ C := by
    intro i
    fin_cases i
    · exact hb
    · exact ha
    · exact hd
    · exact hc
  have hUpper := hullFour_le_four hC.2.1 hQuad v hv
  have hr : range v = ({b, a, d, c} : Set Plane) := by
    ext p
    simp [v, Matrix.range_cons, or_comm, or_left_comm, or_assoc]
  rw [hr] at hUpper
  have h := (le_volume_quad b a d c).trans hUpper
  rw [det_normalized, abs_mul] at h
  norm_num at h
  exact (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 4)).mp
    (by simpa using h)

lemma normalized_axes {C : Set Plane} (h : rhombus ⊆ C) :
    (1, 0) ∈ normalizedCoordinates '' C ∧ (-1, 0) ∈ normalizedCoordinates '' C ∧
      (0, 1) ∈ normalizedCoordinates '' C ∧ (0, -1) ∈ normalizedCoordinates '' C := by
  have hmem (i : Fin 4) : normalizedCoordinates (rhombusVertices i) ∈ normalizedCoordinates '' C :=
    ⟨_, h (rhombusVertex_mem i), rfl⟩
  exact ⟨by simpa [normalizedCoordinates_apply, rhombusVertices, planePoint] using hmem 0,
    by simpa [normalizedCoordinates_apply, rhombusVertices, planePoint] using hmem 1,
    by simpa [normalizedCoordinates_apply, rhombusVertices, planePoint] using hmem 2,
    by simpa [normalizedCoordinates_apply, rhombusVertices, planePoint] using hmem 3⟩

lemma inBox_of_axes {D : Set XY} (hDet : boundedChords D)
    (hE : (1, 0) ∈ D) (hW : (-1, 0) ∈ D) (hN : (0, 1) ∈ D) (hS : (0, -1) ∈ D) :
    inBox D := by
  intro p hp
  have hx₁ := (abs_le.mp (hDet hp hW hN hS)).2
  have hx₂ := (abs_le.mp (hDet hE hp hN hS)).2
  have hy₁ := (abs_le.mp (hDet hE hW hp hS)).2
  have hy₂ := (abs_le.mp (hDet hE hW hN hp)).2
  simp only [curvatureDet, Prod.fst_sub, Prod.snd_sub] at hx₁ hx₂ hy₁ hy₂
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

lemma unitDisk_chord_bound : boundedChords unitQuadraticDisk := by
  rintro a b c d ha hb hc hd
  change a.1 ^ 2 + a.2 ^ 2 ≤ 1 at ha
  change b.1 ^ 2 + b.2 ^ 2 ≤ 1 at hb
  change c.1 ^ 2 + c.2 ^ 2 ≤ 1 at hc
  change d.1 ^ 2 + d.2 ^ 2 ≤ 1 at hd
  let u := a - b
  let v := c - d
  have hu : u.1 ^ 2 + u.2 ^ 2 ≤ 4 := by
    dsimp [u]
    nlinarith only [ha, hb, sq_nonneg (a.1 + b.1), sq_nonneg (a.2 + b.2)]
  have hv : v.1 ^ 2 + v.2 ^ 2 ≤ 4 := by
    dsimp [v]
    nlinarith only [hc, hd, sq_nonneg (c.1 + d.1), sq_nonneg (c.2 + d.2)]
  have hMul := mul_le_mul hu hv (by positivity : 0 ≤ v.1 ^ 2 + v.2 ^ 2)
    (by norm_num : (0 : ℝ) ≤ 4)
  have hdet : (curvatureDet u v)^2 + (u.1*v.1 + u.2*v.2)^2 =
      (u.1^2 + u.2^2) * (v.1^2 + v.2^2) := by unfold curvatureDet; ring
  have h := sq_nonneg (u.1*v.1 + u.2*v.2)
  rw [abs_le]
  constructor <;> nlinarith only [hMul, hdet, h]

noncomputable def stretchedDisk : Set Plane := normalizedCoordinates ⁻¹' unitQuadraticDisk

lemma stretchedDisk_compact : IsCompact stretchedDisk := by
  have h : IsCompact unitQuadraticDisk := isCompact_unitQuadraticDisk
  have hep : stretchedDisk = normalizedCoordinates.symm '' unitQuadraticDisk := by
    ext p
    constructor
    · intro hp
      exact ⟨normalizedCoordinates p, hp, normalizedCoordinates.symm_apply_apply p⟩
    · rintro ⟨q, hq, rfl⟩
      change normalizedCoordinates (normalizedCoordinates.symm q) ∈ unitQuadraticDisk
      simpa using hq
  rw [hep]
  exact h.image normalizedCoordinates.symm.continuous

lemma stretchedDisk_normalized : normalizedCoordinates '' stretchedDisk = unitQuadraticDisk :=
  image_preimage_eq _ normalizedCoordinates.surjective

lemma stretchedDisk_shape :
    stretchedDisk = {p : Plane | (p 0)^2 / 4 + (p 1)^2 ≤ 1} := by
  ext p
  change (normalizedCoordinates p).1 ^ 2 + (normalizedCoordinates p).2 ^ 2 ≤ 1 ↔ _
  simp only [normalizedCoordinates_apply, Set.mem_setOf_eq]
  constructor <;> intro h <;> nlinarith only [h]

lemma stretchedDisk_admissible : IsAdmissibleRegion rhombus stretchedDisk := by
  have hConvex : Convex ℝ unitQuadraticDisk := convex_unitQuadraticDisk
  have hStretchCv : Convex ℝ stretchedDisk :=
    hConvex.linear_preimage normalizedCoordinates.toLinearMap
  refine ⟨stretchedDisk_compact, hStretchCv, ?_, ?_⟩
  · apply convexHull_min _ hStretchCv
    rintro _ ⟨i, rfl⟩
    rw [stretchedDisk_shape]
    fin_cases i <;> norm_num [rhombusVertices, planePoint]
  · intro Q' hQ' hsub
    obtain ⟨v, hv, rfl⟩ := hQ'
    obtain ⟨a, b, c, d, hr, hcross⟩ := exists_diagonals v hv
    rw [hr, volume_quad_of_cross _ _ _ _ hcross, rhombus_area]
    have hm (i : Fin 4) : normalizedCoordinates (v i) ∈ unitQuadraticDisk :=
      hsub (subset_convexHull ℝ _ ⟨i, rfl⟩)
    have hh := unitDisk_chord_bound (hm b) (hm a) (hm d) (hm c)
    have hEq := det_normalized (v a) (v b) (v c) (v d)
    rw [hEq, abs_mul]
    norm_num
    have h5 := ENNReal.ofReal_le_ofReal hh
    norm_num at h5
    exact h5

lemma normalized_eq_disk {C : Set Plane} (hC : IsAdmissibleRegion rhombus C)
    (hArea : volume stretchedDisk ≤ volume C) :
    normalizedCoordinates '' C = unitQuadraticDisk := by
  let D := normalizedCoordinates '' C
  have hD : IsCompact D := hC.1.image normalizedCoordinates.continuous
  have hCv : Convex ℝ D := hC.2.1.linear_image normalizedCoordinates.toLinearMap
  obtain ⟨hE, hW, hN, hS⟩ := normalized_axes hC.2.2.1
  have hDet := normalized_bound hC
  have hBox := inBox_of_axes hDet hE hW hN hS
  have hVert : ∀ y ∈ Icc (-1 : ℝ) 1, (0, y) ∈ D := by
    intro y hy
    have hsum : (1-y)/2 + (1+y)/2 = 1 := by ring
    have hm := hCv hS hN (by linarith [hy.2] : 0 ≤ (1-y)/2)
      (by linarith [hy.1] : 0 ≤ (1+y)/2) hsum
    convert hm using 1
    apply Prod.ext
    · simp
    · simp
      <;> ring
  have hArea' : ENNReal.ofReal Real.pi ≤ volume D := by
    have hh : (1/2 : ℝ≥0∞) * volume stretchedDisk ≤ (1/2 : ℝ≥0∞) * volume C := by gcongr
    rw [← volume_normalizedCoordinates_image stretchedDisk_compact,
      ← volume_normalizedCoordinates_image hC.1, stretchedDisk_normalized] at hh
    convert hh using 1
    exact volume_unitQuadraticDisk.symm
  rw [volume_eq_horizontalSlices hD hCv hBox hVert] at hArea'
  have hf0 := chordEnd_cont hD hCv hBox hVert
  have hf : ContinuousOn (chordEnd D) (Ioo 0 1) :=
    hf0.mono (fun x hx => ⟨by linarith [hx.1], hx.2⟩)
  have hg : ContinuousOn (fun x => chordEnd D (-x)) (Ioo 0 1) :=
    hf0.comp continuous_neg.continuousOn fun x hx =>
      ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hfu (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : chordEnd D x ≤ 1 :=
    segmentEnd_le_one hD hBox hVert ⟨by linarith [hx.1], hx.2⟩
  have hgu (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : chordEnd D (-x) ≤ 1 :=
    segmentEnd_le_one hD hBox hVert ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hfi : IntervalIntegrable (chordEnd D) volume 0 1 :=
    cont_intervalIntegrable zero_le_one hf (M := 1) fun x hx => by
      rw [Real.norm_eq_abs, abs_of_nonneg (segmentEnd_nonneg hD hBox hVert
        ⟨by linarith [hx.1], hx.2.le⟩)]
      exact hfu x (Ioo_subset_Icc_self hx)
  have hgi : IntervalIntegrable (fun x => chordEnd D (-x)) volume 0 1 :=
    cont_intervalIntegrable zero_le_one hg (M := 1) fun x hx => by
      rw [Real.norm_eq_abs, abs_of_nonneg (segmentEnd_nonneg hD hBox hVert
        ⟨by linarith [hx.2], by linarith [hx.1]⟩)]
      exact hgu x (Ioo_subset_Icc_self hx)
  have hnon : 0 ≤ ∫ x in (0 : ℝ)..1, (chordEnd D x + chordEnd D (-x)) := by
    apply intervalIntegral.integral_nonneg zero_le_one
    intro x hx
    exact add_nonneg (segmentEnd_nonneg hD hBox hVert ⟨by linarith [hx.1], hx.2⟩)
      (segmentEnd_nonneg hD hBox hVert ⟨by linarith [hx.2], by linarith [hx.1]⟩)
  have hint := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) hnon)).mp hArea'
  have hint' : Real.pi / 2 ≤ ∫ x in (0 : ℝ)..1, (chordEnd D x + chordEnd D (-x)) := by
    linarith
  have hsol := slice_eq_sqrt hf hg hfi hgi hfu hgu
    (fun _ hx _ hy => chordEnd_constraint hD hBox hVert hDet hx hy) hint'
  apply eq_unitQuadraticDisk_of_chords hD hCv hBox hVert hE hDet
  intro y hy
  rcases lt_trichotomy y 0 with hn | hz | hp
  · have h := (hsol (-y) ⟨by linarith, by linarith [hy.1]⟩).2
    simpa [circleWidth] using h
  · subst y
    have hr : rightEnd D 0 = 1 := le_antisymm
      (hBox (rightEnd_mem hD hBox hVert (by norm_num))).1.2 (le_rightEnd hD hBox hE)
    have hl : leftEnd D 0 = -1 := le_antisymm
      (leftEnd_le hD hBox hW) (hBox (leftEnd_mem hD hBox hVert (by norm_num))).1.1
    norm_num [circleWidth, chordEnd, hr, hl]
  · exact (hsol y ⟨hp, hy.2⟩).1

end OMA.Mo408288

open OMA.Mo408288

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_408288.main) := by
  intro h
  obtain ⟨C, hC, hFoci, hMax⟩ := h rhombus rhombus_quadrilateral
  have heq := normalized_eq_disk hC (hMax stretchedDisk stretchedDisk_admissible)
  have hshape : C = stretchedDisk := by
    change C = normalizedCoordinates ⁻¹' unitQuadraticDisk
    rw [← heq]
    exact (Set.preimage_image_eq C normalizedCoordinates.injective).symm
  exact stretched_disk_not_three_ellipse (by rwa [← stretchedDisk_shape, ← hshape])





