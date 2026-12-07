import OMAReductions.R_wp_connellys_blooming_conjecture_R1_H2_R1

open Set OMA.S_wp_connellys_blooming_conjecture

/-- A supporting functional at one patch point is constant on the whole affine patch. -/
private theorem support_patch {P : Set Space} (hconv : Convex ℝ P) (hclosed : IsClosed P)
    (hpi : (interior P).Nonempty) (A : Paper →ᵃ[ℝ] Space) {U : Set Paper}
    (hU : IsOpen U) (hne : U.Nonempty) (hfront : MapsTo A U (frontier P)) :
    ∃ (F : Set Space) (f : Space →L[ℝ] ℝ), IsExposed ℝ P F ∧ f ≠ 0 ∧ A '' U ⊆ F ∧
      vectorSpan ℝ F ≤ LinearMap.ker f.toLinearMap := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨f, hlt⟩ := geometric_hahn_banach_open_point hconv.interior isOpen_interior (hfront hx).2
  have hneF : f ≠ 0 := by
    obtain ⟨q, hq⟩ := hpi
    rintro rfl
    exact lt_irrefl _ (hlt q hq)
  have hclosure : closure (interior P) = P :=
    (hconv.closure_interior_eq_closure_of_nonempty_interior hpi).trans hclosed.closure_eq
  have hbound : P ⊆ {q | f q ≤ f (A x)} := by
    rw [← hclosure]
    exact closure_minimal (fun q hq => (hlt q hq).le) (isClosed_le f.continuous continuous_const)
  have hinP : MapsTo A U P := fun y hy => hclosed.frontier_subset (hfront hy)
  let B : Paper →ᴬ[ℝ] ℝ := f.toContinuousAffineMap.comp ⟨A, A.continuous_of_finiteDimensional⟩
  have hmax : IsMaxOn B U x :=
    isMaxOn_iff.mpr fun y hy => hbound (hinP hy)
  have hzero : B.contLinear = 0 :=
    (hmax.isLocalMax (hU.mem_nhds hx)).hasFDerivAt_eq_zero B.hasFDerivAt
  have hconst (y : Paper) : f (A y) = f (A x) := by
    apply sub_eq_zero.mp
    calc
      f (A y) - f (A x) = B.contLinear (y - x) := (B.contLinear_map_vsub y x).symm
      _ = 0 := by simp only [hzero, zero_apply]
  refine ⟨f.toExposed P, f, ContinuousLinearMap.toExposed.isExposed, hneF, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    refine ⟨hinP hy, fun z hz => ?_⟩
    rw [hconst y]
    exact hbound hz
  · rw [vectorSpan_def]
    apply Submodule.span_le.mpr
    rintro _ ⟨a, ha, b, hb, rfl⟩
    change f (a - b) = 0
    rw [map_sub, sub_eq_zero]
    exact le_antisymm (hb.2 a ha.1) (ha.2 b hb.1)

/-- Local injectivity gives two independent directions, and the supporting kernel bounds the rank. -/
private theorem patch_rank (A : Paper →ᵃ[ℝ] Space) {U : Set Paper} (hU : IsOpen U)
    (hne : U.Nonempty) (hinj : Set.InjOn A U) {F : Set Space} (f : Space →L[ℝ] ℝ)
    (hf : f ≠ 0) (hsub : A '' U ⊆ F) (hker : vectorSpan ℝ F ≤ LinearMap.ker f.toLinearMap) :
    Module.finrank ℝ (vectorSpan ℝ F) = 2 ∧ vectorSpan ℝ F = LinearMap.range A.linear := by
  have hAi : Function.Injective A.linear := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
    apply (injective_iff_map_eq_zero _).mpr
    intro w hAw
    by_contra hw
    have hnorm := norm_pos_iff.mpr hw
    let t := (r / 2) / ‖w‖
    have ht : 0 < t := div_pos (half_pos hr) hnorm
    have hxw : t • w +ᵥ x ∈ U := by
      apply hball
      rw [Metric.mem_ball, dist_vadd_left, norm_smul, Real.norm_of_nonneg ht.le]
      change (r / 2) / ‖w‖ * ‖w‖ < r
      rw [div_mul_cancel₀ _ hnorm.ne']
      exact half_lt_self hr
    have heq : A (t • w +ᵥ x) = A x := by
      rw [A.map_vadd, map_smul, hAw, smul_zero, zero_vadd]
    have hz : t • w + x = x := hinj hxw hx heq
    have hz' : t • w = 0 := by simpa using congrArg (fun z : Paper => z - x) hz
    exact (smul_ne_zero ht.ne' hw) hz'
  have hdim : Module.finrank ℝ (LinearMap.range A.linear) = 2 :=
    (LinearMap.finrank_range_of_inj hAi).trans finrank_euclideanSpace_fin
  have htop : vectorSpan ℝ U = ⊤ := by
    rw [← direction_affineSpan, hU.affineSpan_eq_top hne,
      AffineSubspace.direction_top]
  have hle : LinearMap.range A.linear ≤ vectorSpan ℝ F := by
    have h := vectorSpan_mono ℝ hsub
    rwa [← A.map_vectorSpan, htop, Submodule.map_top] at h
  have hf' : f.toLinearMap ≠ 0 := by
    intro h
    apply hf
    ext x
    exact DFunLike.congr_fun h x
  have hK := Module.Dual.finrank_ker_add_one_of_ne_zero hf'
  have hK' : Module.finrank ℝ (LinearMap.ker f.toLinearMap) + 1 = 3 :=
    hK.trans finrank_euclideanSpace_fin
  have hlo := Submodule.finrank_mono hle
  have hhi := Submodule.finrank_mono hker
  have hF : Module.finrank ℝ (vectorSpan ℝ F) = 2 := by omega
  exact ⟨hF, (Submodule.eq_of_le_of_finrank_eq hle (hdim.trans hF.symm)).symm⟩

/-- The affine parametrization is open when its codomain is restricted to the face span. -/
private theorem patch_intrinsic (A : Paper →ᵃ[ℝ] Space) {U : Set Paper} {F : Set Space}
    (hU : IsOpen U) (hne : U.Nonempty) (hsub : A '' U ⊆ F)
    (hdir : vectorSpan ℝ F = LinearMap.range A.linear) :
    A '' U ⊆ intrinsicInterior ℝ F := by
  obtain ⟨x₀, hx₀⟩ := hne
  let S := affineSpan ℝ F
  have hp : A x₀ ∈ S := subset_affineSpan ℝ F (hsub ⟨x₀, hx₀, rfl⟩)
  let : Nonempty S := ⟨⟨A x₀, hp⟩⟩
  have hd : S.direction = LinearMap.range A.linear :=
    (direction_affineSpan ℝ F).trans hdir
  have hL (w : Paper) : A.linear w ∈ S.direction := hd.symm ▸ LinearMap.mem_range_self _ _
  have hmem (x : Paper) : A x ∈ S := by
    apply (AffineSubspace.vsub_right_mem_direction_iff_mem hp _).mp
    rw [← A.linearMap_vsub]
    exact hL _
  let B : Paper →ᵃ[ℝ] S :=
    { toFun := fun x => ⟨A x, hmem x⟩
      linear := A.linear.codRestrict S.direction hL
      map_vadd' := fun p v => Subtype.ext (A.map_vadd p v) }
  have hsurj : Function.Surjective B.linear := by
    intro y
    have hy : (y : Space) ∈ LinearMap.range A.linear := by
      rw [← hd]
      exact y.property
    obtain ⟨w, hw⟩ := hy
    exact ⟨w, Subtype.ext hw⟩
  have hopen : IsOpen (B '' U) :=
    (AffineMap.isOpenMap_linear_iff.mp (B.linear.isOpenMap_of_finiteDimensional hsurj)) U hU
  have hcontain : B '' U ⊆ ((↑) : S → Space) ⁻¹' F := by
    rintro _ ⟨x, hx, rfl⟩
    exact hsub ⟨x, hx, rfl⟩
  rintro _ ⟨x, hx, rfl⟩
  exact mem_intrinsicInterior.mpr ⟨B x, interior_maximal hcontain hopen ⟨x, hx, rfl⟩, rfl⟩

theorem OMA.solution : OMA.R_wp_connellys_blooming_conjecture_R1_H2_R1.H1 := by
  intro vertices P hpi D folded flat hnet
  obtain ⟨cells, hD, hcells⟩ := hnet.1.2.2
  refine ⟨cells, hD, ?_⟩
  intro v hv
  obtain ⟨hne, A, hA⟩ := hcells v hv
  refine ⟨hne, ⟨A, hA⟩, ?_⟩
  have hTD : triangle v ⊆ D := by
    rw [hD]
    exact fun _ hx => Set.mem_iUnion₂.mpr ⟨v, hv, hx⟩
  have hfront : MapsTo A (interior (triangle v)) (frontier P) := by
    intro x hx
    rw [← hnet.2.1, ← hA (interior_subset hx)]
    exact ⟨x, hTD (interior_subset hx), rfl⟩
  have hinj : InjOn A (interior (triangle v)) := by
    intro x hx y hy hxy
    apply hnet.2.2.1 x (interior_mono hTD hx) y (hTD (interior_subset hy))
    rwa [hA (interior_subset hx), hA (interior_subset hy)]
  obtain ⟨F, f, hexp, hf, hsub, hker⟩ :=
    support_patch (P := P) (convex_convexHull ℝ _) (vertices.finite_toSet.isClosed_convexHull (𝕜 := ℝ))
      hpi A isOpen_interior hne hfront
  obtain ⟨hdim, hdir⟩ := patch_rank A isOpen_interior hne hinj f hf hsub hker
  refine ⟨F, hexp, hdim, ?_⟩
  intro x hx
  rw [hA (interior_subset hx)]
  exact patch_intrinsic A isOpen_interior hne hsub hdir ⟨x, hx, rfl⟩
