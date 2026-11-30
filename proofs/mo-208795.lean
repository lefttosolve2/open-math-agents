import OMAStatements.S_mo_208795

open Set Filter MeasureTheory TopologicalSpace OMA.S_mo_208795
open scoped unitInterval NNReal Topology BoundedContinuousFunction

private theorem obstruction {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (V : Submodule ℝ F) (T : E →L[ℝ] F) (hT : ∀ x, T x ∈ V)
    (h : ∃ y ∈ closure (T '' Metric.closedBall 0 1), y ∉ V) : ¬ SigmaCompactSpace V := by
  obtain ⟨y, hy, hyV⟩ := h
  intro hσ
  let : SigmaCompactSpace V := hσ
  let T' : E →L[ℝ] V := T.codRestrict V hT
  let A : ℕ → Set E := fun n => T' ⁻¹' compactCovering V n
  have hA : ∀ n, IsClosed (A n) :=
    fun n => (isCompact_compactCovering V n).isClosed.preimage T'.continuous
  have hcover : ⋃ n, A n = univ := by
    simp only [A, ← preimage_iUnion, iUnion_compactCovering, preimage_univ]
  obtain ⟨n, x, hx⟩ := nonempty_interior_of_iUnion_of_closed hA hcover
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  let recover : V → F := fun v => (r / 2)⁻¹ • ((v : F) - T x)
  have hc : IsClosed (recover '' compactCovering V n) :=
    ((isCompact_compactCovering V n).image (by unfold recover; fun_prop)).isClosed
  apply hyV
  have hy' := closure_minimal (t := recover '' compactCovering V n) ?_ hc hy
  · obtain ⟨v, _, rfl⟩ := hy'
    exact V.smul_mem _ (V.sub_mem v.property (hT x))
  rintro _ ⟨z, hz, rfl⟩
  have hhalf : 0 < r / 2 := half_pos hr
  have hz' : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hw : x + (r / 2) • z ∈ Metric.ball x r := by
    simp only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos hhalf]
    nlinarith
  refine ⟨T' (x + (r / 2) • z), hball hw, ?_⟩
  change (r / 2)⁻¹ • (T (x + (r / 2) • z) - T x) = T z
  rw [map_add, map_smul, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hhalf.ne', one_smul]

private def boundedLipschitz (n : ℕ) : Set (I →ᵇ ℝ) :=
  {f | ‖f‖ ≤ n ∧ LipschitzWith n f}

private theorem compact_boundedLipschitz (n : ℕ) : IsCompact (boundedLipschitz n) := by
  have hnorm : IsClosed {f : I →ᵇ ℝ | ‖f‖ ≤ (n : ℝ)} :=
    isClosed_le continuous_norm continuous_const
  have hLip : IsClosed {f : I → ℝ | LipschitzWith (n : ℝ≥0) f} :=
    isClosed_setOfPred_lipschitzWith _
  have hclosed : IsClosed (boundedLipschitz n) :=
    hnorm.inter (hLip.preimage (BoundedContinuousFunction.continuous_coe (α := I) (β := ℝ)))
  refine BoundedContinuousFunction.arzela_ascoli₂ (Metric.closedBall (0 : ℝ) n)
    (isCompact_closedBall _ _) _ hclosed ?_ ?_
  · intro f x hf
    simpa [Metric.mem_closedBall, dist_zero_right] using
      (f.norm_coe_le_norm x).trans hf.1
  apply UniformEquicontinuous.equicontinuous
  rw [Metric.uniformEquicontinuous_iff]
  intro ε hε
  refine ⟨ε / ((n : ℝ) + 1), div_pos hε (by positivity), ?_⟩
  intro x y hxy f
  refine (f.property.2.dist_le_mul x y).trans_lt ?_
  change (n : ℝ) * dist x y < ε
  have hxy' := (lt_div_iff₀ (show 0 < (n : ℝ) + 1 by positivity)).mp hxy
  linarith [dist_nonneg (x := x) (y := y)]

private theorem cOne_cover : ∃ A : ℕ → Set cOne,
    (∀ n, IsClosed (A n) ∧ TotallyBounded (A n)) ∧ ⋃ n, A n = univ := by
  let f : cOne → I →ᵇ ℝ := fun v => BoundedContinuousFunction.mkOfCompact v.val
  have hf : Isometry f := Isometry.of_dist_eq fun x y =>
    BoundedContinuousFunction.dist_mkOfCompact x.val y.val
  refine ⟨fun n => f ⁻¹' boundedLipschitz n, fun n => ⟨
    (compact_boundedLipschitz n).isClosed.preimage hf.continuous,
    totallyBounded_preimage hf.isUniformInducing (compact_boundedLipschitz n).totallyBounded⟩, ?_⟩
  apply iUnion_eq_univ_iff.mpr
  intro v
  obtain ⟨g, hg, hgv⟩ := v.property
  have hg' := (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc (by norm_num))).mp hg
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hg'.2).isBounded.exists_norm_le
  obtain ⟨n, hn⟩ := exists_nat_ge (max ‖v.val‖ M)
  have hLip : LipschitzOnWith (n : ℝ≥0) g (Icc 0 1) := by
    apply (convex_Icc _ _).lipschitzOnWith_of_nnnorm_derivWithin_le hg'.1
    intro x hx
    exact_mod_cast (hM (derivWithin g (Icc 0 1) x) ⟨x, hx, rfl⟩).trans
      ((le_max_right _ _).trans hn)
  refine ⟨n, ⟨?_, ?_⟩⟩
  · exact (BoundedContinuousFunction.norm_mkOfCompact v.val).le.trans ((le_max_left _ _).trans hn)
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (v.val x) (v.val y) ≤ (n : ℝ) * dist (x : ℝ) (y : ℝ)
    rw [← hgv x, ← hgv y]
    exact hLip.dist_le_mul (x : ℝ) x.property (y : ℝ) y.property

private noncomputable def extendOnInterval (f : C(I, ℝ)) (x : ℝ) : ℝ :=
  f (projIcc 0 1 zero_le_one x)

private theorem continuous_extendOnInterval (f : C(I, ℝ)) : Continuous (extendOnInterval f) :=
  f.continuous.comp continuous_projIcc

private theorem integral_deriv (f : C(I, ℝ)) (x : ℝ) :
    HasDerivAt (fun z => ∫ t in (0 : ℝ)..z, extendOnInterval f t) (extendOnInterval f x) x :=
  intervalIntegral.integral_hasDerivAt_right
    ((continuous_extendOnInterval f).intervalIntegrable _ _)
    (continuous_extendOnInterval f).aestronglyMeasurable.stronglyMeasurableAtFilter
    (continuous_extendOnInterval f).continuousAt

private noncomputable def primitive : C(I, ℝ) →L[ℝ] C(I, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun x => ∫ t in (0 : ℝ)..(x : ℝ), extendOnInterval f t,
        (continuous_iff_continuousAt.mpr fun x => (integral_deriv f x).continuousAt).comp
          continuous_subtype_val⟩
      map_add' := fun f g => by
        ext x
        exact intervalIntegral.integral_add ((continuous_extendOnInterval f).intervalIntegrable _ _)
          ((continuous_extendOnInterval g).intervalIntegrable _ _)
      map_smul' := fun r f => by
        ext x
        exact intervalIntegral.integral_smul r (extendOnInterval f) }
    1 (by
      intro f
      rw [one_mul]
      rw [ContinuousMap.norm_le_of_nonempty]
      intro x
      change ‖∫ t in (0 : ℝ)..(x : ℝ), extendOnInterval f t‖ ≤ ‖f‖
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (fun t _ => f.norm_coe_le_norm _)).trans ?_
      rw [sub_zero, abs_of_nonneg x.property.1]
      exact mul_le_of_le_one_right (norm_nonneg _) x.property.2)

private theorem primitive_mem (f : C(I, ℝ)) : primitive f ∈ cOne := by
  refine ⟨fun z => ∫ t in (0 : ℝ)..z, extendOnInterval f t, ContDiff.contDiffOn ?_, fun _ => rfl⟩
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (integral_deriv f x).differentiableAt, ?_⟩
  simpa only [show deriv (fun z => ∫ t in (0 : ℝ)..z, extendOnInterval f t) = extendOnInterval f from
    funext fun x => (integral_deriv f x).deriv] using continuous_extendOnInterval f

private noncomputable def corner : C(I, ℝ) :=
  ⟨fun x => |(x : ℝ) - 1 / 2| - 1 / 2, by fun_prop⟩

private theorem corner_not_mem : corner ∉ cOne := by
  rintro ⟨g, hg, heq⟩
  have hm : (1 / 2 : ℝ) ∈ Ioo 0 1 := by norm_num
  have hdiff : DifferentiableAt ℝ g (1 / 2) :=
    (hg.differentiableOn (by decide) _ (Ioo_subset_Icc_self hm)).differentiableAt
      (mem_of_superset (Ioo_mem_nhds hm.1 hm.2) Ioo_subset_Icc_self)
  have hlocal : (fun x : ℝ => |x - 1 / 2| - 1 / 2) =ᶠ[𝓝 (1 / 2 : ℝ)] g :=
    Filter.Eventually.mono (Ioo_mem_nhds hm.1 hm.2) fun x hx => (heq ⟨x, Ioo_subset_Icc_self hx⟩).symm
  have hdiff' := hdiff.congr_of_eventuallyEq hlocal
  apply not_differentiableAt_abs_zero
  have hshift : DifferentiableAt ℝ (fun x : ℝ => x + 1 / 2) 0 := by fun_prop
  have hdiffAt : DifferentiableAt ℝ (fun x : ℝ => |x - 1 / 2| - 1 / 2)
      ((fun x : ℝ => x + 1 / 2) 0) := by simpa using hdiff'
  have hcomp := (hdiffAt.comp 0 hshift).add_const (1 / 2)
  simpa only [Function.comp_def, zero_add, add_sub_cancel_right, sub_add_cancel] using hcomp

private theorem corner_in_closure : corner ∈ closure (primitive '' Metric.closedBall 0 1) := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let d : ℝ := ε / 4
  have hd : 0 < d := by dsimp [d]; positivity
  let smooth : ℝ → ℝ := fun x => Real.sqrt ((x - 1 / 2) ^ 2 + d ^ 2)
  let slope : ℝ → ℝ := fun x => (x - 1 / 2) / smooth x
  have hp (x : ℝ) : 0 < (x - 1 / 2) ^ 2 + d ^ 2 := by positivity
  have hs (x : ℝ) : 0 < smooth x := Real.sqrt_pos.2 (hp x)
  have hs_sq (x : ℝ) : smooth x ^ 2 = (x - 1 / 2) ^ 2 + d ^ 2 :=
    Real.sq_sqrt (hp x).le
  have hc : Continuous slope := by
    unfold slope
    exact (by fun_prop : Continuous fun x : ℝ => x - 1 / 2).div
      (by unfold smooth; fun_prop) (fun x => (hs x).ne')
  have hderiv (x : ℝ) : HasDerivAt smooth (slope x) x := by
    have h := (((hasDerivAt_id x).sub_const (1 / 2 : ℝ)).pow 2).add_const (d ^ 2)
    have he : (2 * (id x - (1 / 2 : ℝ)) ^ (2 - 1) * (1 : ℝ)) /
        (2 * smooth x) = slope x := by
      unfold slope
      field_simp [(hs x).ne']
      simp only [id_eq]
      ring
    rw [← he]
    exact h.sqrt (hp x).ne'
  have hbounds (x : ℝ) : |x - 1 / 2| ≤ smooth x ∧ smooth x ≤ |x - 1 / 2| + d := by
    have hsq := hs_sq x
    have habs := sq_abs (x - 1 / 2)
    have ha := abs_nonneg (x - 1 / 2)
    constructor
    · apply (sq_le_sq₀ ha (hs x).le).mp
      linarith [sq_nonneg d]
    · apply (sq_le_sq₀ (hs x).le (add_nonneg ha hd.le)).mp
      nlinarith [mul_nonneg ha hd.le]
  let f : C(I, ℝ) := ⟨slope ∘ Subtype.val, hc.comp continuous_subtype_val⟩
  have hf : f ∈ Metric.closedBall (0 : C(I, ℝ)) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, ContinuousMap.norm_le_of_nonempty]
    intro x
    change |((x : ℝ) - 1 / 2) / smooth x| ≤ 1
    rw [abs_div, abs_of_pos (hs x), div_le_iff₀ (hs x), one_mul]
    exact (hbounds x).1
  have hprim (x : I) : primitive f x = smooth x - smooth 0 := by
    change (∫ t in (0 : ℝ)..(x : ℝ), extendOnInterval f t) = smooth x - smooth 0
    rw [intervalIntegral.integral_congr (g := slope) ?_]
    · exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => hderiv t) (hc.intervalIntegrable _ _)
    · intro t ht
      have ht' : t ∈ Icc (0 : ℝ) 1 :=
        (Icc_subset_Icc_right x.property.2) (uIcc_of_le x.property.1 ▸ ht)
      unfold extendOnInterval
      rw [projIcc_of_mem _ ht']
      rfl
  refine ⟨primitive f, ⟨f, hf, rfl⟩, ?_⟩
  apply lt_of_le_of_lt ((ContinuousMap.dist_le (show 0 ≤ d by positivity)).mpr ?_)
    (show d < ε by dsimp [d]; linarith)
  intro x
  rw [hprim, Real.dist_eq]
  change |(|(x : ℝ) - 1 / 2| - 1 / 2) - (smooth x - smooth 0)| ≤ d
  have h0 := hbounds 0
  norm_num at h0
  exact abs_le.mpr ⟨by linarith [(hbounds x).2], by linarith [(hbounds x).1]⟩

theorem OMA.solution : type_of% @OMA.S_mo_208795.main := by
  refine ⟨⟨?_, cOne_cover, obstruction cOne primitive primitive_mem
    ⟨corner, corner_in_closure, corner_not_mem⟩⟩, ?_⟩
  · obtain ⟨A, hA, hU⟩ := cOne_cover
    exact isSeparable_univ_iff.mp (hU ▸ isSeparable_iUnion.mpr fun n => (hA n).2.isSeparable)
  · intro E F _ _ _ _ _ V T hT h
    exact obstruction V T hT h
