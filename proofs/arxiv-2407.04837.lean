import OMAStatements.S_arxiv_2407_04837
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_04837.main := by
  open OMA.S_arxiv_2407_04837 Set Function Metric Filter in
  intro n r p C hr hC hNE hEq
  let F (i : Fin n) := homothety (r i) (p i)
  let D := convexHull ℝ (range p)
  have hdist (i : Fin n) (x y : Plane) : dist (F i x) (F i y) = (r i : ℝ) * dist x y := by
    rw [dist_eq_norm,dist_eq_norm,show F i x - F i y = (r i : ℝ) • (x-y) by
      dsimp [F,homothety]
      module]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (r i).coe_nonneg]
  have hmap (i : Fin n) : MapsTo (F i) C C := by
    intro x hx
    rw [hEq]
    exact mem_iUnion.2 ⟨i,mem_image_of_mem _ hx⟩
  obtain ⟨a,ha⟩ := hNE
  have hp (i : Fin n) : p i ∈ C := by
    have hcon : ContractingWith (r i) (F i) :=
      ⟨(hr i).2,LipschitzWith.of_dist_le_mul (fun x y => (hdist i x y).le)⟩
    have hfix : IsFixedPt (F i) (p i) := by
      change (r i : ℝ) • p i + (1 - (r i : ℝ)) • p i = p i
      rw [← add_smul,add_sub_cancel,one_smul]
    have ht := hcon.tendsto_iterate_fixedPoint a
    rw [← hcon.fixedPoint_unique hfix] at ht
    exact hC.isClosed.mem_of_tendsto ht (Eventually.of_forall fun k => (hmap i).iterate k ha)
  have hDp (i : Fin n) : p i ∈ D := subset_convexHull _ _ (mem_range_self i)
  have hD : IsCompact D := (finite_range p).isCompact_convexHull ℝ
  have hND : D.Nonempty := by
    obtain ⟨i,_⟩ := mem_iUnion.mp (hEq ▸ ha)
    exact ⟨p i,hDp i⟩
  have hDmap (i : Fin n) : MapsTo (F i) D D := by
    intro y hy
    exact (convex_convexHull ℝ (range p)) hy (hDp i) (r i).coe_nonneg
      (sub_nonneg.mpr (hr i).2.le) (add_sub_cancel _ _)
  obtain ⟨z,hz,hmax⟩ := hC.exists_isMaxOn ⟨a,ha⟩ (continuous_infDist_pt D).continuousOn
  obtain ⟨i,y,hy,rfl⟩ := mem_iUnion.mp (hEq ▸ hz)
  obtain ⟨w,hw,hw'⟩ := hD.exists_infDist_eq_dist hND y
  have hle : infDist (F i y) D ≤ (r i : ℝ) * infDist (F i y) D := by
    calc
      infDist (F i y) D ≤ dist (F i y) (F i w) := infDist_le_dist_of_mem (hDmap i hw)
      _ = (r i : ℝ) * infDist y D := by rw [hdist,hw']
      _ ≤ _ := mul_le_mul_of_nonneg_left (hmax hy) (r i).coe_nonneg
  have hzero : infDist (F i y) D = 0 := by
    apply le_antisymm _ infDist_nonneg
    by_contra! hpos
    exact (not_lt_of_ge hle) (mul_lt_of_lt_one_left hpos (hr i).2)
  apply le_antisymm
  · apply convexHull_min _ (convex_convexHull ℝ (range p))
    intro t ht
    apply (hD.isClosed.mem_iff_infDist_zero hND).2
    exact le_antisymm ((hmax ht).trans_eq hzero) infDist_nonneg
  · exact convexHull_mono (by rintro _ ⟨i,rfl⟩; exact hp i)
