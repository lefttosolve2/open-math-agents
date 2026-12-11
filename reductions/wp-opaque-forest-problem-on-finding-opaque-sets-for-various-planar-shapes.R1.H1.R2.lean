import OMAReductions.R_wp_opaque_forest_problem_on_finding_opaque_sets_for_various_planar_shapes_R1

-- Reduction wp-opaque-forest-problem-on-finding-opaque-sets-for-various-planar-shapes.R1.H1.R2 of step wp-opaque-forest-problem-on-finding-opaque-sets-for-various-planar-shapes.R1.H1
-- Credit: @vovakirdan

/-!
# Compact continua for the connected opaque-square bound

The length of every bounded-variation arc dominates the Hausdorff
one-measure of its image. Use the accumulated variation as parameter,
with a nonexpanding inverse on its range even when there are flat spots.
A distance projection then bounds the diameter of the connected union.
Separation by a functional gives a test line for every point outside
its closed convex hull. This leaves an intrinsic geometric bound for
compact continua and a closure lemma independent of opacity.
-/

open MeasureTheory Set
open scoped ENNReal
open OMA.S_wp_opaque_forest_problem_on_finding_opaque_sets_for_various_planar_shapes

namespace OMA.R_wp_opaque_forest_problem_on_finding_opaque_sets_for_various_planar_shapes_R1_H1_R2

/-- Finite-length connected countable unions of compact sets gain no
length in passing to their closure. -/
def H1 : Prop :=
  ∀ s : Set Plane, IsConnected s → IsCompact (closure s) →
    (∃ K : ℕ → Set Plane, (∀ i, IsCompact (K i)) ∧ s = ⋃ i, K i) →
    μH[1] s < ⊤ → μH[1] (closure s) ≤ μH[1] s

/-- A purely geometric bound without parametrizations or line tests. -/
def H2 : Prop :=
  ∀ K : Set Plane, IsCompact K → IsConnected K → square ⊆ closedConvexHull ℝ K →
    ENNReal.ofReal (Real.sqrt 2 + Real.sqrt 6 / 2) ≤ μH[1] K

lemma arc_bound (f : Arc) (h : BoundedVariationOn f Set.univ) :
    μH[1] (Set.range f) ≤ eVariationOn f Set.univ := by
  let z : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨z⟩
  let L := eVariationOn f Set.univ
  let v (x : Set.Icc (0 : ℝ) 1) := (eVariationOn f (Set.Icc z x)).toReal
  have hv (x y : Set.Icc (0 : ℝ) 1) : dist (f x) (f y) ≤ dist (v x) (v y) := by
    wlog hxy : x ≤ y generalizing x y
    · rw [dist_comm, dist_comm (v x)]
      exact this y x (le_of_not_ge hxy)
    have hzx : z ≤ x := x.property.1
    have ha : eVariationOn f (Set.Icc z x) + eVariationOn f (Set.Icc x y) =
        eVariationOn f (Set.Icc z y) := by
      simpa using eVariationOn.Icc_add_Icc f hzx hxy (Set.mem_univ x)
    have ht := congrArg ENNReal.toReal ha
    rw [ENNReal.toReal_add (h.mono (Set.subset_univ _)) (h.mono (Set.subset_univ _))] at ht
    have hd := (h.mono (Set.subset_univ (Set.Icc x y))).dist_le
      (Set.left_mem_Icc.mpr hxy) (Set.right_mem_Icc.mpr hxy)
    rw [Real.dist_eq]
    unfold v
    exact le_trans (by linarith only [ht,hd]) (neg_le_abs _)
  let g : ℝ → Plane := fun t => f (Function.invFun v t)
  have hg : LipschitzOnWith 1 g (Set.range v) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx y hy
    simpa only [Function.invFun_eq hx, Function.invFun_eq hy, one_mul, NNReal.coe_one] using
      hv (Function.invFun v x) (Function.invFun v y)
  have hs : Set.range f ⊆ g '' Set.range v := by
    rintro _ ⟨x,rfl⟩
    refine ⟨v x,Set.mem_range_self x,?_⟩
    apply dist_le_zero.mp
    have hh := hv (Function.invFun v (v x)) x
    rw [Function.invFun_eq (f := v) (Set.mem_range_self x), dist_self] at hh
    exact hh
  have hi : Set.range v ⊆ Set.Icc 0 L.toReal := by
    rintro _ ⟨x,rfl⟩
    exact ⟨ENNReal.toReal_nonneg, ENNReal.toReal_mono h (eVariationOn.mono _ (Set.subset_univ _))⟩
  calc
    _ ≤ μH[1] (g '' Set.range v) := measure_mono hs
    _ ≤ μH[1] (Set.range v) := by simpa using hg.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 1)
    _ ≤ μH[1] (Set.Icc 0 L.toReal) := measure_mono hi
    _ = _ := by
      rw [hausdorffMeasure_real, Real.volume_Icc, sub_zero, ENNReal.ofReal_toReal h]

lemma compact_closure {s : Set Plane} (hc : IsConnected s) (hfin : μH[1] s < ⊤) :
    IsCompact (closure s) := by
  apply Bornology.IsBounded.isCompact_closure
  refine Metric.isBounded_iff.mpr ⟨(μH[1] s).toReal, ?_⟩
  intro x hx y hy
  let g := fun z : Plane => dist z y
  have hg : LipschitzWith 1 g := lipschitzWith_iff_dist_le_mul.mpr fun u v => by
    simpa only [g, Real.dist_eq, NNReal.coe_one, one_mul] using abs_dist_sub_le u v y
  have hi : Set.Icc 0 (dist x y) ⊆ g '' s := by
    simpa only [g,dist_self] using hc.2.intermediate_value hy hx hg.continuous.continuousOn
  have hb : ENNReal.ofReal (dist x y) ≤ μH[1] s := by
    calc
      _ = μH[1] (Set.Icc 0 (dist x y)) := by rw [hausdorffMeasure_real, Real.volume_Icc, sub_zero]
      _ ≤ μH[1] (g '' s) := measure_mono hi
      _ ≤ μH[1] s := by simpa using hg.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 1) s
  simpa only [ENNReal.toReal_ofReal dist_nonneg] using ENNReal.toReal_mono hfin.ne hb

lemma hull_cover {s : Set Plane} (ho : Opaque s) :
    square ⊆ closedConvexHull ℝ (closure s) := by
  intro x hx
  by_contra hn
  obtain ⟨L,u,hl,hu⟩ := geometric_hahn_banach_closed_point
    convex_closedConvexHull isClosed_closedConvexHull hn
  have hker : LinearMap.ker L.toLinearMap ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simp [Plane, finrank_euclideanSpace]
  obtain ⟨d,hd,hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hLd : L d = 0 := hd
  obtain ⟨t,ht⟩ := ho x d hd0 ⟨0, by simpa using hx⟩
  have hlt := hl _ (subset_closedConvexHull (subset_closure ht))
  rw [map_add, map_smul, hLd, smul_zero, add_zero] at hlt
  exact (not_lt_of_ge hu.le) hlt

theorem main : H1 → H2 → OMA.R_wp_opaque_forest_problem_on_finding_opaque_sets_for_various_planar_shapes_R1.H1 := by
  intro h₁ h₂ curves hc hfin hb ho _ hcon
  let s := ⋃ i, Set.range (curves i)
  have hle : μH[1] s ≤ totalLength curves := by
    refine (measure_iUnion_le _).trans ?_
    exact ENNReal.tsum_le_tsum (fun i => arc_bound (curves i) (hb i))
  have hs := hle.trans_lt hfin
  have hk := compact_closure hcon hs
  have hu : ∃ K : ℕ → Set Plane, (∀ i, IsCompact (K i)) ∧ s = ⋃ i, K i :=
    ⟨fun i => Set.range (curves i),fun i => isCompact_range (hc i),rfl⟩
  exact (h₂ _ hk hcon.closure (hull_cover ho)).trans ((h₁ s hcon hk hu hs).trans hle)

end OMA.R_wp_opaque_forest_problem_on_finding_opaque_sets_for_various_planar_shapes_R1_H1_R2
