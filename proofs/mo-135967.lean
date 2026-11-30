import OMAStatements.S_mo_135967

open OMA.S_mo_135967 Set

private theorem pair_apply (f : (ℝ × ℝ) →ₗ[ℝ] ℝ) (x : ℝ × ℝ) :
    f x = f (1, 0) * x.1 + f (0, 1) * x.2 := by
  have h : x.1 • ((1 : ℝ), (0 : ℝ)) + x.2 • ((0 : ℝ), (1 : ℝ)) = x := by
    ext <;> simp
  calc
    f x = f (x.1 • (1, 0) + x.2 • (0, 1)) := congrArg f h.symm
    _ = _ := by rw [map_add, map_smul, map_smul]; simp only [smul_eq_mul]; ring

theorem OMA.solution : type_of% @OMA.S_mo_135967.main := by
  intro n a b joint s jointInSpan
  let C := convexHull ℝ (range jointInSpan)
  have hC : Convex ℝ C := convex_convexHull _ _
  have hq x : jointInSpan x ∈ C := subset_convexHull ℝ _ (mem_range_self x)
  have hzero : (0 : s) ∈ C := by
    have h := hq ⟨0, by simp⟩
    have hz : jointInSpan ⟨0, by simp⟩ = 0 := by
      apply Subtype.ext
      change joint _ = (0 : ℝ × ℝ)
      simp [joint, form]
    rwa [hz] at h
  have hspan : Submodule.span ℝ (range jointInSpan) = ⊤ := by
    apply Submodule.map_injective_of_injective s.subtype_injective
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
    change Submodule.span ℝ (s.subtype '' range jointInSpan) = s
    rw [← range_comp]
    rfl
  have hint : (interior C).Nonempty := by
    rw [hC.interior_nonempty_iff_affineSpan_eq_top]
    let aff := affineSpan ℝ C
    have h0 : (0 : s) ∈ aff := subset_affineSpan ℝ C hzero
    apply (AffineSubspace.direction_eq_top_iff_of_nonempty ⟨0, h0⟩).mp
    apply top_unique
    rw [← hspan, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    simpa using AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ C (hq x)) h0
  constructor
  · rintro ⟨c, d, hpos, x, hx⟩ hz
    let g : (ℝ × ℝ) →ₗ[ℝ] ℝ :=
      c • LinearMap.fst ℝ ℝ ℝ + d • LinearMap.snd ℝ ℝ ℝ
    let f : s →ₗ[ℝ] ℝ := g.comp s.subtype
    have hf : f ≠ 0 := fun h => hx (congrArg (fun l : s →ₗ[ℝ] ℝ => l (jointInSpan x)) h)
    have hlo : C ⊆ f ⁻¹' Ici 0 := by
      apply convexHull_min
      · rintro _ ⟨x, rfl⟩
        exact hpos x
      · exact (convex_Ici _).linear_preimage f
    have hopen : IsOpenMap f := IsModuleTopology.isOpenMap_of_surjective
      (LinearMap.surjective_of_ne_zero hf)
    have hcontra := hopen.interior_preimage_subset_preimage_interior (interior_mono hlo hz)
    change f 0 ∈ interior (Ici (0 : ℝ)) at hcontra
    simpa [interior_Ici] using hcontra
  · intro hz
    obtain ⟨f, hf, hle⟩ := geometric_hahn_banach_of_nonempty_interior_point hC hz hint
    obtain ⟨g, hg⟩ := (-f.toLinearMap).exists_extend
    have hgq x : g (joint x) = -(f (jointInSpan x)) :=
      DFunLike.congr_fun hg (jointInSpan x)
    refine ⟨g (1, 0), g (0, 1), fun x => ?_, ?_⟩
    · rw [← pair_apply, hgq, neg_nonneg]
      simpa using hle _ (hq x)
    · by_contra! hall
      apply hf
      have hk : Submodule.span ℝ (range jointInSpan) ≤ LinearMap.ker f.toLinearMap := by
        rw [Submodule.span_le]
        rintro _ ⟨x, rfl⟩
        change f (jointInSpan x) = 0
        have h := hall x
        rw [← pair_apply, hgq, neg_eq_zero] at h
        exact h
      rw [hspan] at hk
      ext x
      exact hk (Submodule.mem_top (x := x))
