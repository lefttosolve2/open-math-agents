import OMAStatements.S_mo_431094

open Set Finset

theorem OMA.solution : type_of% @OMA.S_mo_431094.main := by
  classical
  intro d N hd p r hr
  let V := EuclideanSpace ℝ (Fin d)
  let sgn (t : ℝ) : Fin 3 := if t < 0 then 0 else if t = 0 then 1 else 2
  have hsgn_conv (f : V →ᵃ[ℝ] ℝ) (k : Fin 3) : Convex ℝ {x : V | sgn (f x) = k} := by
    fin_cases k
    · convert (convex_Iio (0 : ℝ)).affine_preimage f; ext x; simp [sgn]
    · convert (convex_singleton (0 : ℝ)).affine_preimage f; ext x; simp [sgn]; grind
    · convert (convex_Ioi (0 : ℝ)).affine_preimage f; ext x; simp [sgn]; grind
  have simplex (s : Finset V) (hs : AffineIndependent ℝ ((↑) : s → V)) :
      ∃ F : Finset (V →ᵃ[ℝ] ℝ), ∀ x y : V, (∀ f ∈ F, sgn (f x) = sgn (f y)) →
        x ∈ convexHull ℝ (s : Set V) → y ∈ convexHull ℝ (s : Set V) := by
    obtain ⟨T, hsub, hi, ht⟩ := exists_subset_affineIndependent_affineSpan_eq_top hs
    let b : AffineBasis T ℝ V := ⟨Subtype.val, hi, by simpa using ht⟩
    letI := b.finite; letI := Fintype.ofFinite T
    let u : Finset T := univ.filter (fun i => i.1 ∈ s)
    refine ⟨univ.image b.coord, fun x y hxy hx => ?_⟩
    have hx' := convexHull_mono (𝕜 := ℝ) (fun v hv => ⟨⟨v, hsub hv⟩, rfl⟩ : (s : Set V) ⊆ range b) hx
    rw [b.convexHull_eq_nonneg_coord] at hx'
    have hEq (i : T) : sgn (b.coord i x) = sgn (b.coord i y) :=
      hxy _ (mem_image_of_mem _ (mem_univ i))
    have hpos (i : T) : 0 ≤ b.coord i y := by
      have := hx' i; have := hEq i; dsimp [sgn] at this; split_ifs at this <;> linarith
    have hzero (i : T) (hui : i ∉ u) : b.coord i y = 0 := by
      have hxle : b.coord i x ≤ 0 := convexHull_min (t := b.coord i ⁻¹' Iic 0) (fun v hv => by
        have hij : i ≠ ⟨v, hsub hv⟩ := fun e => hui (mem_filter.mpr ⟨mem_univ _, e ▸ hv⟩)
        change b.coord i (b ⟨v, hsub hv⟩) ≤ 0; rw [b.coord_apply_ne hij])
        ((convex_Iic 0).affine_preimage (b.coord i)) hx
      have := hx' i; have := hEq i; dsimp [sgn] at this; split_ifs at this <;> linarith
    have hsum : ∑ i ∈ u, b.coord i y = 1 := by
      rw [sum_subset (subset_univ u) (fun i _ hi => hzero i hi), b.sum_coord_apply_eq_one]
    have hcomb : ∑ i ∈ u, b.coord i y • b i = y := by
      rw [sum_subset (subset_univ u) (fun i _ hi => by rw [hzero i hi, zero_smul]),
        b.linear_combination_coord_eq_self]
    have hm := u.centerMass_mem_convexHull (w := fun i => b.coord i y) (z := b)
      (fun i _ => hpos i) (by linarith) (fun i hi => (mem_filter.mp hi).2 : ∀ i ∈ u, b i ∈ (s : Set V))
    rwa [u.centerMass_eq_of_sum_1 _ hsum, hcomb] at hm
  let verts : Finset V := univ.image p
  let A := verts.powerset.filter (fun s : Finset V => AffineIndependent ℝ ((↑) : s → V))
  choose cuts hc using fun s : A => simplex s.1 (mem_filter.mp s.2).2
  let F : Finset (V →ᵃ[ℝ] ℝ) := univ.biUnion cuts
  let X : Set V := {x | ∃ I : Finset (Fin N), I.Nonempty ∧
    (∀ i ∈ I, ∀ j ∈ I, dist (p i) (p j) < r) ∧ x ∈ convexHull ℝ (p '' (I : Set (Fin N)))}
  have hX : ∀ x y : V, (∀ f ∈ F, sgn (f x) = sgn (f y)) → x ∈ X → y ∈ X := by
    rintro x y hxy ⟨I, hI, hd, hm⟩
    rw [convexHull_eq_union] at hm
    simp only [mem_iUnion, exists_prop] at hm
    obtain ⟨s, hsp, hs, hxs⟩ := hm
    have hst : s ⊆ verts := fun v hv => let ⟨i, -, hi⟩ := hsp hv; mem_image.mpr ⟨i, mem_univ _, hi⟩
    let a : A := ⟨s, mem_filter.mpr ⟨mem_powerset.mpr hst, hs⟩⟩
    exact ⟨I, hI, hd, convexHull_mono hsp (hc a x y (fun f hf => hxy f (mem_biUnion.mpr ⟨a, mem_univ _, hf⟩)) hxs)⟩
  let mask (x : V) (f : F) : Fin 3 := sgn (f.1 x)
  let cell (σ : F → Fin 3) : Set V := {x | mask x = σ}
  let active := {σ : F → Fin 3 // ∃ x ∈ X, mask x = σ}
  letI := Fintype.ofFinite active
  let e := (Fintype.equivFin active).symm
  refine ⟨Fintype.card active, fun i => cell (e i).1, fun i => ?_, ?_, fun i j hij => ?_⟩
  · obtain ⟨x, hx, hm⟩ := (e i).2
    refine ⟨⟨x, hm⟩, fun y hy => hX x y (fun f hf => congrFun (hm.trans hy.symm) ⟨f, hf⟩) hx, ?_⟩
    have : cell (e i).1 = ⋂ f : F, {x | sgn (f.1 x) = (e i).1 f} := by
      ext y; simp [cell, mask, funext_iff]
    rw [this]; exact convex_iInter fun f => hsgn_conv f.1 _
  · ext x; simp only [mem_iUnion]
    refine ⟨fun ⟨i, hi⟩ => let ⟨y, hy, hm⟩ := (e i).2; hX y x (fun f hf => congrFun (hm.trans hi.symm) ⟨f, hf⟩) hy,
      fun hx => ⟨e.symm ⟨mask x, x, hx, rfl⟩, by simp [cell]⟩⟩
  · exact (disjoint_left.mpr fun x hi hj =>
      hij.ne (e.injective (Subtype.ext (hi.symm.trans hj)))).mono intrinsicInterior_subset intrinsicInterior_subset
