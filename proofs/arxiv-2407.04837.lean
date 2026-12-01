import OMAStatements.S_arxiv_2407_04837

open scoped NNReal

open OMA.S_arxiv_2407_04837 Set Metric

private lemma dist_homothety (r : ℝ≥0) (p x y : Plane) :
    dist (homothety r p x) (homothety r p y) = (r : ℝ) * dist x y := by
  simp [homothety, dist_smul₀, Real.norm_eq_abs, abs_of_nonneg r.coe_nonneg]

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_04837.main := by
  intro n r p C hr hc hne hC
  have hmap (i : Fin n) : MapsTo (homothety (r i) (p i)) C C := by
    intro x hx
    rw [hC]
    exact mem_iUnion.mpr ⟨i, mem_image_of_mem _ hx⟩
  have hfix (i : Fin n) : homothety (r i) (p i) (p i) = p i := by
    simp [homothety, ← add_smul]
  have hp : range p ⊆ C := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨x, hx⟩ := hne
    have hlip : LipschitzWith (r i) ((hmap i).restrict _ _ _) :=
      LipschitzWith.of_dist_le_mul (fun a b => (dist_homothety _ _ a.val b.val).le)
    obtain ⟨y, hy, hyfix, _, _⟩ :=
      ContractingWith.exists_fixedPoint' hc.isComplete (hmap i)
        ⟨(hr i).2, hlip⟩ hx (edist_ne_top _ _)
    have hyfix' : homothety (r i) (p i) y = y := hyfix
    have he := dist_homothety (r i) (p i) y (p i)
    rw [hyfix', hfix] at he
    have hri : (r i : ℝ) < 1 := by exact_mod_cast (hr i).2
    have hz : dist y (p i) = 0 := by nlinarith [dist_nonneg (x := y) (y := p i)]
    rwa [← dist_eq_zero.mp hz]
  let K := convexHull ℝ (range p)
  have hk : IsCompact K := (finite_range p).isCompact_convexHull ℝ
  have hkne : K.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    rw [hC] at hx
    obtain ⟨i, _⟩ := mem_iUnion.mp hx
    exact ⟨p i, subset_convexHull ℝ _ (mem_range_self i)⟩
  have hmapK (i : Fin n) : MapsTo (homothety (r i) (p i)) K K := by
    intro x hx
    have hri : (r i : ℝ) ≤ 1 := by exact_mod_cast (hr i).2.le
    exact (convex_convexHull ℝ _)
      hx (subset_convexHull ℝ _ (mem_range_self i)) (r i).coe_nonneg
      (sub_nonneg.mpr hri) (by ring)
  apply le_antisymm _ (convexHull_mono hp)
  apply convexHull_min _ (convex_convexHull ℝ _)
  obtain ⟨x, hx, hmax⟩ := hc.exists_isMaxOn hne (continuous_infDist_pt (s := K)).continuousOn
  have hzero : infDist x K = 0 := by
    have hx' := hx
    rw [hC] at hx'
    obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.mp hx'
    obtain ⟨z, hz, hdist⟩ := hk.exists_infDist_eq_dist hkne y
    have hbound := (infDist_le_dist_of_mem (hmapK i hz) :
      infDist (homothety (r i) (p i) y) K ≤
        dist (homothety (r i) (p i) y) (homothety (r i) (p i) z))
    rw [dist_homothety, ← hdist] at hbound
    have hrs : (r i : ℝ) < 1 := by exact_mod_cast (hr i).2
    have hle : infDist y K ≤ infDist (homothety (r i) (p i) y) K := hmax hy
    nlinarith [mul_le_mul_of_nonneg_left hle (r i).coe_nonneg,
      infDist_nonneg (x := homothety (r i) (p i) y) (s := K)]
  intro y hy
  apply (hk.isClosed.mem_iff_infDist_zero hkne).mpr
  exact le_antisymm (hzero ▸ hmax hy) infDist_nonneg
