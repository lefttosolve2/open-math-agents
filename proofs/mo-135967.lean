import OMAStatements.S_mo_135967

open Set OMA.S_mo_135967
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_135967.main := by
  intro n a b
  let U := {x : Fin n → ℝ // ∀ i, 0 ≤ x i}
  let J (x : U) := (form a x.val, form b x.val)
  let s := Submodule.span ℝ (range J)
  let u (x : U) : s := ⟨J x, Submodule.subset_span (mem_range_self _)⟩
  let Q := convexHull ℝ (range u)
  change (∃ c d : ℝ, (∀ x : U, 0 ≤ c * (J x).1 + d * (J x).2) ∧
    ∃ x : U, c * (J x).1 + d * (J x).2 ≠ 0) ↔ (0 : s) ∉ interior Q
  have hspan : Submodule.span ℝ (range u) = ⊤ := by
    apply Submodule.map_injective_of_injective s.subtype_injective
    rw [Submodule.map_span, ← range_comp, Submodule.map_top, Submodule.range_subtype]
    rfl
  have h0 : (0 : s) ∈ range u := by
    refine ⟨⟨0, fun i => le_rfl⟩, Subtype.ext ?_⟩
    simp [u, J, form]
  have hQ : Convex ℝ Q := convex_convexHull _ _
  have hRQ : range u ⊆ Q := subset_convexHull _ _
  constructor
  · rintro ⟨c, d, hcd, w, hw⟩ hint
    let L (x : s) := c * x.val.1 + d * x.val.2
    have hpos : 0 < L (u w) := lt_of_le_of_ne (hcd w) (Ne.symm hw)
    have hnonneg : ∀ x ∈ Q, 0 ≤ L x := by
      apply convexHull_min (t := {x : s | 0 ≤ L x}) ?_ ?_
      · rintro _ ⟨x,rfl⟩
        exact hcd x
      · intro x hx y hy α β hα hβ _
        change 0 ≤ L x at hx
        change 0 ≤ L y at hy
        change 0 ≤ L (α • x + β • y)
        have he : L (α • x + β • y) = α * L x + β * L y := by
          simp [L, Submodule.coe_add, Submodule.coe_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        rw [he]
        exact add_nonneg (mul_nonneg hα hx) (mul_nonneg hβ hy)
    have hcont : Continuous (fun t : ℝ => t • (u w)) := continuous_id.smul continuous_const
    have hball : ∃ ε > 0, Metric.ball (0 : ℝ) ε ⊆ {t | t • u w ∈ Q} := by
      apply Metric.mem_nhds_iff.mp
      have hq : Q ∈ 𝓝 ((0 : ℝ) • u w) := by simpa using (mem_interior_iff_mem_nhds.mp hint)
      exact hcont.continuousAt.preimage_mem_nhds hq
    obtain ⟨ε, he, hε⟩ := hball
    have ht : -(ε/2) ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by positivity)]
      linarith
    have hl := hnonneg _ (hε ht)
    have hscale (t : ℝ) : L (t • u w) = t * L (u w) := by
      simp [L, Submodule.coe_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [hscale] at hl
    exact (not_le_of_gt (mul_neg_of_neg_of_pos (by linarith) hpos)) hl
  · intro hn
    have hTop : affineSpan ℝ Q = ⊤ := by
      apply (AffineSubspace.direction_eq_top_iff_of_nonempty
        ⟨0, subset_affineSpan ℝ Q (hRQ h0)⟩).mp
      rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ (hRQ h0)]
      simp only [vsub_eq_sub, sub_zero, image_id']
      exact top_unique (hspan ▸ Submodule.span_mono hRQ)
    obtain ⟨l, hl, hb⟩ := geometric_hahn_banach_of_nonempty_interior_point hQ hn
      (hQ.interior_nonempty_iff_affineSpan_eq_top.mpr hTop)
    obtain ⟨F, hF⟩ := (-l.toLinearMap).exists_extend
    have hFl (x : U) : F (J x) = -l (u x) := by
      have h := DFunLike.congr_fun hF (u x)
      exact h
    have hform (z : ℝ × ℝ) : F z = F (1,0) * z.1 + F (0,1) * z.2 := by
      have he : z = z.1 • ((1,0) : ℝ × ℝ) + z.2 • ((0,1) : ℝ × ℝ) := by ext <;> simp
      calc
        F z = F (z.1 • ((1,0) : ℝ × ℝ) + z.2 • ((0,1) : ℝ × ℝ)) := congrArg F he
        _ = _ := by
          rw [map_add, map_smul, map_smul]
          change z.1 * F (1,0) + z.2 * F (0,1) = _
          ring
    refine ⟨F (1,0), F (0,1), fun x => ?_, ?_⟩
    · rw [← hform, hFl]
      have hle := hb _ (hRQ (mem_range_self x))
      simpa using hle
    · by_contra! h
      apply hl
      have hk : Submodule.span ℝ (range u) ≤ l.toLinearMap.ker := by
        apply Submodule.span_le.mpr
        rintro _ ⟨x,rfl⟩
        have hx := h x
        rw [← hform, hFl, neg_eq_zero] at hx
        exact hx
      rw [hspan, top_le_iff] at hk
      ext x
      exact LinearMap.mem_ker.mp (hk ▸ Submodule.mem_top : x ∈ l.toLinearMap.ker)
