import OMAStatements.S_mo_135967

open Set

private lemma boundary_of_support {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : Set E} (f : E →L[ℝ] ℝ) (hf : f ≠ 0) (h : ∀ x ∈ t, 0 ≤ f x) :
    (0 : E) ∉ interior (convexHull ℝ t) := by
  have hsub : convexHull ℝ t ⊆ f ⁻¹' Ici 0 :=
    convexHull_min h (convex_halfSpace_ge f.toLinearMap.isLinear _)
  intro hz
  have hmem := (f.isOpenMap_of_ne_zero hf).interior_preimage_subset_preimage_interior
    (interior_mono hsub hz)
  simp at hmem

private lemma coords (g : (ℝ × ℝ) →ₗ[ℝ] ℝ) (p : ℝ × ℝ) :
    g p = g (1, 0) * p.1 + g (0, 1) * p.2 := by
  have h : p = p.1 • ((1, 0) : ℝ × ℝ) + p.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
  calc
    g p = g (p.1 • ((1, 0) : ℝ × ℝ) + p.2 • ((0, 1) : ℝ × ℝ)) := congrArg g h
    _ = _ := by rw [map_add, map_smul, map_smul]; simp only [smul_eq_mul, mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_135967.main := by
  classical
  intro n a b joint s j
  have hspan : Submodule.span ℝ (range j) = ⊤ :=
    (Submodule.span_range_subtype_eq_top_iff s (fun x => Submodule.subset_span (mem_range_self (f := joint) x))).2 rfl
  constructor
  · rintro ⟨c, d, hpos, x, hx⟩
    let g : (ℝ × ℝ) →ₗ[ℝ] ℝ := c • LinearMap.fst ℝ ℝ ℝ + d • LinearMap.snd ℝ ℝ ℝ
    let f := (g.comp s.subtype).toContinuousLinearMap
    apply boundary_of_support f
    · intro h
      exact hx (show f (j x) = 0 by rw [h]; rfl)
    · rintro _ ⟨y, rfl⟩
      exact hpos y
  · intro hout
    have hz : (0 : s) ∈ range j := by
      refine ⟨⟨0, fun _ => le_rfl⟩, Subtype.ext ?_⟩
      simp [j, joint, OMA.S_mo_135967.form]
    have hint : (interior (convexHull ℝ (range j))).Nonempty := by
      apply interior_convexHull_nonempty_iff_affineSpan_eq_top.2
      apply SetLike.coe_injective
      simpa [insert_eq_of_mem hz, hspan] using
        (affineSpan_insert_zero (k := ℝ) (range j))
    obtain ⟨f, hf, hle⟩ := geometric_hahn_banach_of_nonempty_interior_point
      (convex_convexHull ℝ (range j)) hout hint
    obtain ⟨g, hg⟩ := f.toLinearMap.exists_extend
    have heval (x) : g (joint x) = f (j x) := LinearMap.congr_fun hg (j x)
    have hw : ∃ x, f (j x) ≠ 0 := by
      by_contra! hall
      have hk : Submodule.span ℝ (range j) ≤ LinearMap.ker f.toLinearMap :=
        Submodule.span_le.mpr (by rintro _ ⟨x, rfl⟩; exact hall x)
      rw [hspan] at hk
      exact hf (by ext y; exact hk (Submodule.mem_top : y ∈ (⊤ : Submodule ℝ s)))
    obtain ⟨x, hx⟩ := hw
    refine ⟨-g (1, 0), -g (0, 1), ?_, x, ?_⟩
    · intro y
      have hy := hle (j y) (subset_convexHull ℝ _ (mem_range_self y))
      rw [map_zero, ← heval, coords] at hy
      linarith
    · rw [← heval, coords] at hx
      contrapose! hx
      linarith

