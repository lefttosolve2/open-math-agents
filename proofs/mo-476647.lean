import OMAStatements.S_mo_476647

/-
Crux: on the unit sphere S in EuclideanSpace ℝ (Fin 3), let J x be the manifold
derivative at x of the inclusion into Euclidean space. Define ω at each x ∈ S
by ω x ![v,w] = det ![x,J x v,J x w] for all v,w ∈ TₓS, with the Euclidean
vectors read as rows. For every p ∈ S, the map y ↦ formInChart ω p y is C∞
on the entire target of the stereographic chart at p.
-/

open scoped Manifold ContDiff BigOperators Matrix InnerProductSpace
open Set Function
open OMA.S_mo_476647

section SphereCounterexample

universe u

private abbrev E := EuclideanSpace ℝ (Fin 3)
private abbrev BaseSphere := Metric.sphere (0 : E) 1
private abbrev S := ULift.{u} BaseSphere
private noncomputable abbrev IS := 𝓘(ℝ, Model 1)

local instance : Fact (Module.finrank ℝ E = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

private noncomputable def sphereLift : BaseSphere ≃ₜ S := Homeomorph.ulift.symm

noncomputable local instance liftChart : ChartedSpace (Model 1) S where
  atlas := (fun e : OpenPartialHomeomorph BaseSphere (Model 1) =>
    e.lift_openEmbedding sphereLift.isOpenEmbedding) '' atlas (Model 1) BaseSphere
  chartAt x := (chartAt (Model 1) x.down).lift_openEmbedding sphereLift.isOpenEmbedding
  mem_chart_source x := ⟨x.down, mem_chart_source _ _, rfl⟩
  chart_mem_atlas x := ⟨_, chart_mem_atlas _ _, rfl⟩

local instance liftManifold : IsManifold IS ∞ S where
  compatible {e} e' he he' := by
    obtain ⟨f, hf, rfl⟩ := he
    obtain ⟨f', hf', rfl⟩ := he'
    rw [OpenPartialHomeomorph.lift_openEmbedding_trans]
    exact (inferInstance : IsManifold IS ∞ BaseSphere).compatible hf hf'

local instance : SecondCountableTopology S :=
  sphereLift.symm.isEmbedding.secondCountableTopology

private def sphereInclusion (x : S) : E := x.down.val

private theorem sphereInclusion_injective : Injective (sphereInclusion : S → E) :=
  Subtype.val_injective.comp Equiv.ulift.injective

private theorem inclusion_norm (x : S) : ‖sphereInclusion x‖ = 1 :=
  norm_eq_of_mem_sphere x.down

private theorem base_inclusion_smooth :
    ContMDiff IS 𝓘(ℝ, E) ∞ (Subtype.val : BaseSphere → E) :=
  contMDiff_coe_sphere

private theorem inclusion_smooth : ContMDiff IS 𝓘(ℝ, E) ∞ (sphereInclusion : S → E) := by
  rw [contMDiff_iff]
  refine ⟨continuous_subtype_val.comp sphereLift.symm.continuous, fun x y => ?_⟩
  exact (contMDiff_iff.mp base_inclusion_smooth).2 x.down y

private noncomputable def inclusionDeriv (x : S) : TangentSpace IS x →L[ℝ] E :=
  mvfderiv IS sphereInclusion x

private theorem inclusionDeriv_eq (x : S) :
    inclusionDeriv x = mvfderiv IS (Subtype.val : BaseSphere → E) x.down := by
  unfold inclusionDeriv
  rw [((inclusion_smooth x).mdifferentiableAt (by simp)).mvfderiv,
    ((base_inclusion_smooth x.down).mdifferentiableAt (by simp)).mvfderiv]
  have he : extChartAt IS x x = extChartAt IS x.down x.down := by
    change (chartAt (Model 1) x.down).lift_openEmbedding sphereLift.isOpenEmbedding
      (sphereLift x.down) = _
    exact OpenPartialHomeomorph.lift_openEmbedding_apply _ _
  rw [he]
  rfl

private theorem inclusionDeriv_range (x : S) :
    (inclusionDeriv x).range = (ℝ ∙ sphereInclusion x)ᗮ := by
  rw [inclusionDeriv_eq]
  exact range_mvfderiv_subtypeVal (n := 2) x.down

private theorem inclusionDeriv_injective (x : S) : Injective (inclusionDeriv x) := by
  rw [inclusionDeriv_eq]
  exact injective_mvfderiv_subtypeVal_sphere x.down

private noncomputable def volume : ContinuousAlternatingMap ℝ E ℝ (Fin 3) where
  toAlternatingMap := Matrix.detRowAlternating.compLinearMap
    (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3)).toLinearEquiv.toLinearMap
  cont := by
    change Continuous (fun v : Fin 3 → E => Matrix.det (fun i j => v i j))
    apply Continuous.matrix_det
    exact continuous_matrix fun i j => (EuclideanSpace.proj j).continuous.comp (continuous_apply i)

private noncomputable def area : TwoForm 1 S :=
  fun x => (volume.curryLeft (sphereInclusion x)).compContinuousLinearMap (inclusionDeriv x)

private theorem area_eval (x : S) (v w : TangentSpace IS x) :
    area x ![v, w] = WithLp.ofLp (sphereInclusion x) ⬝ᵥ
      (WithLp.ofLp (inclusionDeriv x v) ⨯₃ WithLp.ofLp (inclusionDeriv x w)) := by
  rw [triple_product_eq_det]
  change Matrix.det (fun i j => (Matrix.vecCons (sphereInclusion x)
    (inclusionDeriv x ∘ ![v, w]) i) j) = _
  apply congrArg Matrix.det
  funext i j
  fin_cases i <;> rfl

private theorem inner_eq_dot (x y : E) :
    ⟪x, y⟫_ℝ = WithLp.ofLp x ⬝ᵥ WithLp.ofLp y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

private theorem area_nondegenerate (x : S) (v : TangentSpace IS x)
    (h : ∀ w : TangentSpace IS x, area x ![v, w] = 0) : v = 0 := by
  let a := WithLp.ofLp (sphereInclusion x)
  let b := WithLp.ofLp (inclusionDeriv x v)
  have ha : a ⬝ᵥ a = 1 := by
    rw [← inner_eq_dot, real_inner_self_eq_norm_sq, inclusion_norm x]
    norm_num
  have hb : a ⬝ᵥ b = 0 := by
    have hm : inclusionDeriv x v ∈ (inclusionDeriv x).range := ⟨v, rfl⟩
    rw [inclusionDeriv_range] at hm
    exact (inner_eq_dot _ _).symm.trans (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hm)
  let c : E := WithLp.toLp 2 (a ⨯₃ b)
  have hc : c ∈ (inclusionDeriv x).range := by
    rw [inclusionDeriv_range,
      Submodule.mem_orthogonal_singleton_iff_inner_right, inner_eq_dot]
    exact dot_self_cross a b
  obtain ⟨w, hw⟩ := hc
  have he := h w
  rw [area_eval] at he
  have hw' : inclusionDeriv x w = c := hw
  rw [hw'] at he
  change a ⬝ᵥ (b ⨯₃ (a ⨯₃ b)) = 0 at he
  rw [triple_product_permutation a b, triple_product_permutation b (a ⨯₃ b) a,
    cross_dot_cross, ha, hb, one_mul, zero_mul, sub_zero] at he
  apply inclusionDeriv_injective x
  change inclusionDeriv x v = inclusionDeriv x 0
  rw [map_zero]
  have hnorm : ‖inclusionDeriv x v‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_dot]
    exact he
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)

private theorem area_smooth (p : S) :
    ContDiffOn ℝ ∞ (formInChart area p) (chartAt (Model 1) p).target := by
  let chart := chartAt (Model 1) p
  let g : Model 1 → S := chart.symm
  let f : Model 1 → E := sphereInclusion ∘ g
  have hg : ContMDiffOn IS IS ∞ g chart.target := contMDiffOn_chart_symm (x := p)
  have hf : ContDiffOn ℝ ∞ f chart.target :=
    (inclusion_smooth.comp_contMDiffOn hg).contDiffOn
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ f) chart.target :=
    hf.fderiv_of_isOpen chart.open_target (by simp)
  have hform (y : Model 1) (hy : y ∈ chart.target) :
      formInChart area p y = (volume.curryLeft (f y)).compContinuousLinearMap
        (fderiv ℝ f y) := by
    have hgy := (hg.contMDiffAt (chart.open_target.mem_nhds hy)).mdifferentiableAt
      (by simp : (∞ : ℕ∞ω) ≠ 0)
    have hcomp : fderiv ℝ f y = (inclusionDeriv (g y)).comp
        (mfderiv IS IS g y) := by
      rw [← mfderiv_eq_fderiv (𝕜 := ℝ)]
      unfold f
      rw [mfderiv_comp y ((inclusion_smooth (g y)).mdifferentiableAt (by simp)) hgy]
      rfl
    change (volume.curryLeft (f y)).compContinuousLinearMap
      ((inclusionDeriv (g y)).comp (mfderiv IS IS g y)) = _
    rw [← hcomp]
    rfl
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let B : ContinuousAlternatingMap ℝ (Model 1) ℝ (Fin 2) :=
    { toAlternatingMap := b.det
      cont := by
        change Continuous (fun v : Fin 2 → Model 1 => b.det v)
        simp only [Module.Basis.det_apply]
        exact Continuous.matrix_det (continuous_matrix fun i j =>
          ((b.coord i).continuous_of_finiteDimensional).comp (continuous_apply j)) }
  let rows (y : Model 1) : Fin 3 → E := Matrix.vecCons (f y) (fderiv ℝ f y ∘ b)
  have hrows : ContDiffOn ℝ ∞ rows chart.target := by
    apply contDiffOn_pi.mpr
    intro i
    refine Fin.cases hf (fun j => ?_) i
    exact hd.clm_apply contDiffOn_const
  have hvol : ContDiff ℝ ∞ volume.toContinuousMultilinearMap :=
    volume.toContinuousMultilinearMap.analyticOnNhd.contDiff
  refine ((hvol.comp_contDiffOn hrows).smul_const B).congr (fun y hy => ?_)
  rw [hform y hy]
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  exact ((volume.curryLeft (f y)).compContinuousLinearMap
    (fderiv ℝ f y)).toAlternatingMap.eq_smul_basis_det b

private theorem area_symplectic : IsSymplectic area := by
  refine ⟨fun p => ⟨area_smooth p, ?_⟩, area_nondegenerate⟩
  intro y hy
  ext v
  change (extDerivWithin (formInChart area p) (chartAt (Model 1) p).target y).toAlternatingMap v = 0
  apply AlternatingMap.map_linearDependent
  intro h
  have hh := h.fintype_card_le_finrank
  simp [finrank_euclideanSpace_fin] at hh


private noncomputable def height (x : S) : ℝ := sphereInclusion x 2

private noncomputable def heightMap (x : S) (_ : Fin 1) : ℝ := height x

private theorem height_smooth : ContMDiff IS 𝓘(ℝ, ℝ) ∞ height :=
  (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contMDiff.comp inclusion_smooth

private theorem heightMap_smooth : ContMDiff IS 𝓘(ℝ, Fin 1 → ℝ) ∞ heightMap :=
  contMDiff_pi_space.mpr fun _ => height_smooth

private theorem height_deriv (x : S) (v : TangentSpace IS x) :
    mvfderiv IS height x v = (inclusionDeriv x v) 2 := by
  let l := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
  change mvfderiv IS (l ∘ sphereInclusion) x v = _
  rw [mvfderiv_comp x (l.contDiff.contMDiff.mdifferentiableAt (by decide : (1 : ℕ∞ω) ≠ 0))
      ((inclusion_smooth x).mdifferentiableAt (by simp))]
  rw [mvfderiv, l.mfderiv_eq]
  rfl

private noncomputable def northVec : E := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

private theorem northVec_norm : ‖northVec‖ = 1 := by
  simp [northVec, PiLp.norm_single]

private noncomputable def north : S :=
  ⟨⟨northVec, by simpa [Metric.mem_sphere, dist_zero_right] using northVec_norm⟩⟩

private noncomputable def south : S.{u} := ⟨-north.{u}.down⟩

private theorem height_north : height north.{u} = 1 := by
  simp [height, sphereInclusion, north, northVec, PiLp.single_apply]

private theorem height_south : height south.{u} = -1 := by
  have h : height south.{u} = -height north.{u} := rfl
  rw [h, height_north]

local instance sphereConnected : ConnectedSpace S := by
  letI : ConnectedSpace BaseSphere := by
    apply isConnected_iff_connectedSpace.mp
    apply isConnected_sphere _ _ (by norm_num)
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  exact sphereLift.surjective.connectedSpace sphereLift.continuous

local instance sphereNontrivial : Nontrivial S :=
  ⟨⟨north, south, fun h => by
    have he := congrArg height h
    rw [height_north, height_south] at he
    norm_num at he⟩⟩

private theorem height_regular (x : S) (hn : x ≠ north) (hs : x ≠ south) :
    mvfderiv IS height x ≠ 0 := by
  intro h
  have he : northVec ∈ (ℝ ∙ sphereInclusion x)ᗮᗮ := by
    intro v hv
    rw [← inclusionDeriv_range x] at hv
    obtain ⟨w, hw⟩ := LinearMap.mem_range.mp hv
    have hv' : inclusionDeriv x w = v := hw
    rw [real_inner_comm]
    change ⟪EuclideanSpace.single (2 : Fin 3) (1 : ℝ), v⟫_ℝ = 0
    rw [EuclideanSpace.inner_single_left, ← hv', ← height_deriv, h]
    simp
  rw [Submodule.orthogonal_orthogonal] at he
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp he
  have hrnorm := congrArg norm hr
  rw [norm_smul, inclusion_norm x, northVec_norm, mul_one, Real.norm_eq_abs] at hrnorm
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hrnorm with hr' | hr'
  · exact hn (sphereInclusion_injective (by simpa [hr', sphereInclusion, north] using hr))
  · have hh : -sphereInclusion x = northVec := by simpa [hr'] using hr
    apply hs
    apply sphereInclusion_injective
    change sphereInclusion x = -northVec
    simpa only [neg_neg] using congrArg Neg.neg hh

private theorem height_dense :
    Dense {x : S | LinearIndependent ℝ
      (fun i : Fin 1 => mvfderiv IS (fun y => heightMap y i) x)} := by
  apply ((dense_univ.sdiff_singleton north).sdiff_singleton south).mono
  intro x hx
  rw [mem_setOf_eq, linearIndependent_unique_iff]
  exact height_regular x (by simpa using hx.1.2) (by simpa using hx.2)

private theorem height_integrable : IsIntegrable area heightMap := by
  refine ⟨heightMap_smooth, height_dense, fun x => ?_⟩
  let a := WithLp.ofLp (sphereInclusion x)
  let e := WithLp.ofLp northVec
  let c : E := WithLp.toLp 2 (e ⨯₃ a)
  have hc : c ∈ (inclusionDeriv x).range := by
    rw [inclusionDeriv_range, Submodule.mem_orthogonal_singleton_iff_inner_right, inner_eq_dot]
    exact dot_cross_self e a
  obtain ⟨v, hv⟩ := hc
  have hv' : inclusionDeriv x v = c := hv
  have ha : a ⬝ᵥ a = 1 := by
    rw [← inner_eq_dot, real_inner_self_eq_norm_sq, inclusion_norm x]
    norm_num
  refine ⟨fun _ => v, fun i w => ?_, fun i j => ?_⟩
  · change mvfderiv IS height x w = area x ![v, w]
    rw [height_deriv, area_eval, hv']
    let b := WithLp.ofLp (inclusionDeriv x w)
    have hb : a ⬝ᵥ b = 0 := by
      have hm : inclusionDeriv x w ∈ (inclusionDeriv x).range := ⟨w, rfl⟩
      rw [inclusionDeriv_range] at hm
      exact (inner_eq_dot _ _).symm.trans (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hm)
    change b 2 = a ⬝ᵥ ((e ⨯₃ a) ⨯₃ b)
    rw [triple_product_permutation a (e ⨯₃ a) b, cross_dot_cross, ha, hb,
      mul_one, mul_zero, sub_zero]
    rw [← inner_eq_dot]
    change (inclusionDeriv x w) 2 =
      ⟪EuclideanSpace.single (2 : Fin 3) (1 : ℝ), inclusionDeriv x w⟫_ℝ
    rw [EuclideanSpace.inner_single_left]
    simp
  · exact (area x).map_eq_zero_of_eq _ (i := 0) (j := 1) rfl Fin.zero_ne_one

local instance trivialAction : AddAction (Torus 1) S where
  vadd _ x := x
  zero_vadd _ := rfl
  add_vadd _ _ _ := rfl

private theorem trivial_infinitesimal (ξ : Fin 1 → ℝ) (x : S) :
    infinitesimalAction ξ x = 0 := by
  unfold infinitesimalAction
  change mfderiv 𝓘(ℝ, Fin 1 → ℝ) IS (fun _ => x) 0 _ = 0
  rw [mfderiv_const]
  rfl

private theorem trivial_hamiltonian : IsHamiltonianAction area := by
  refine ⟨contMDiff_snd, fun _ _ => 0, contMDiff_const, fun _ _ => rfl, ?_⟩
  intro ξ x v
  change mvfderiv IS (fun _ : S => ∑ i : Fin 1, (0 : ℝ) * ξ i) x v = _
  rw [mvfderiv_const, trivial_infinitesimal]
  exact ((area x).map_coord_zero (m := ![0, v]) 0 rfl).symm

private theorem height_not_moment : ¬ IsMomentMap area heightMap := by
  intro h
  obtain ⟨x, hx⟩ := height_dense.nonempty
  have hreg : mvfderiv IS height x ≠ 0 := linearIndependent_unique_iff.mp hx
  apply hreg
  ext v
  have hh := h.2.2 (fun _ => 1) x v
  rw [trivial_infinitesimal] at hh
  simpa only [heightMap, Fin.sum_univ_one, mul_one,
    (area x).map_coord_zero (m := ![0, v]) 0 rfl, ContinuousLinearMap.zero_apply] using hh

private theorem height_range : Set.range height = Set.Icc (-1 : ℝ) 1 := by
  apply Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    have h := PiLp.norm_apply_le (sphereInclusion x) (2 : Fin 3)
    rw [inclusion_norm x, Real.norm_eq_abs] at h
    exact abs_le.mp h
  · apply (isPreconnected_range height_smooth.continuous).ordConnected.out
    · exact ⟨south, height_south⟩
    · exact ⟨north, height_north⟩

private theorem height_delzant : IsDelzant (Set.range heightMap) := by
  let e := (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm
  have hrange : Set.range heightMap = e '' Set.Icc (-1 : ℝ) 1 := by
    rw [← height_range, ← Set.range_comp]
    rfl
  have hrange' (y : Fin 1 → ℝ) : y ∈ Set.range heightMap ↔ y 0 ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [hrange]
    change y ∈ e '' Set.Icc (-1 : ℝ) 1 ↔ e.symm y ∈ Set.Icc (-1 : ℝ) 1
    constructor
    · rintro ⟨r, hr, rfl⟩
      simpa only [e.symm_apply_apply] using hr
    · intro h
      exact ⟨e.symm y, h, e.apply_symm_apply y⟩
  have hinter : (interior (Set.range heightMap)).Nonempty := by
    let U := (fun y : Fin 1 → ℝ => y 0) ⁻¹' Set.Ioo (-1 : ℝ) 1
    have hopen : IsOpen U := isOpen_Ioo.preimage (continuous_apply 0)
    have hsub : U ⊆ Set.range heightMap := by
      intro y hy
      exact (hrange' y).mpr (Ioo_subset_Icc_self hy)
    exact ⟨0, interior_maximal hsub hopen (by norm_num [U, Set.mem_Ioo])⟩
  let normal (j : Fin 2) (_ : Fin 1) : ℤ := ![(1 : ℤ), -1] j
  let p (j : Fin 2) (y : Fin 1 → ℝ) := ∑ i, (normal j i : ℝ) * y i
  have p0 (y : Fin 1 → ℝ) : p 0 y = y 0 := by simp [p, normal, Fin.sum_univ_one]
  have p1 (y : Fin 1 → ℝ) : p 1 y = -y 0 := by simp [p, normal, Fin.sum_univ_one]
  have hnormal (j : Fin 2) : normal j ≠ 0 := by
    intro h
    have h' := congrFun h 0
    fin_cases j <;> norm_num [normal] at h'
  have hbasis (y : Fin 1 → ℝ) (j : Fin 2) (hj : p j y = 1)
      (hother : ∀ k, p k y = 1 → k = j) :
      ∃ b : Module.Basis {k : Fin 2 // p k y = 1} ℤ (Fin 1 → ℤ),
        ∀ k, b k = normal k.val := by
    let reindex : Fin 1 ≃ {k : Fin 2 // p k y = 1} :=
      { toFun := fun _ => ⟨j, hj⟩
        invFun := fun _ => 0
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun k => Subtype.ext (hother k k.property).symm }
    let u : ℤˣ := ![(1 : ℤˣ), -1] j
    let b := ((Module.Basis.singleton (Fin 1) ℤ).map
      (LinearEquiv.funUnique (Fin 1) ℤ ℤ).symm).unitsSMul (fun _ => u)
    refine ⟨b.reindex reindex, fun k => ?_⟩
    have hk := hother k k.property
    rw [Module.Basis.reindex_apply]
    unfold b
    rw [Module.Basis.unitsSMul_apply, Module.Basis.map_apply, Module.Basis.singleton_apply]
    change (↑u : ℤ) • (fun _ : Fin 1 => (1 : ℤ)) = normal k.val
    funext i
    rw [Pi.smul_apply, smul_eq_mul, mul_one, hk]
    fin_cases j <;> rfl
  refine ⟨isCompact_range heightMap_smooth.continuous, hinter,
    2, normal, fun _ => 1, ?_, ?_, ?_⟩
  · ext y
    change y ∈ Set.range heightMap ↔ ∀ j, p j y ≤ 1
    rw [hrange' y, Fin.forall_fin_two, p0, p1]
    constructor <;> rintro ⟨h₁, h₂⟩
    · exact ⟨h₂, by linarith⟩
    · exact ⟨by linarith, h₁⟩
  · intro j
    refine ⟨hnormal j, ?_⟩
    change ∃ y, p j y = 1 ∧ ∀ k, k ≠ j → p k y < 1
    fin_cases j
    · refine ⟨fun _ => 1, ?_, fun k hk => ?_⟩
      · exact p0 (fun _ => 1)
      · fin_cases k
        · exact (hk rfl).elim
        · change p 1 (fun _ => 1) < 1
          rw [p1]
          norm_num
    · refine ⟨fun _ => -1, ?_, fun k hk => ?_⟩
      · change p 1 (fun _ => -1) = 1
        rw [p1]
        norm_num
      · fin_cases k
        · change p 0 (fun _ => -1) < 1
          rw [p0]
          norm_num
        · exact (hk rfl).elim
  · intro v hv
    rw [hrange, ← image_extremePoints (𝕜 := ℝ) e,
      Set.extremePoints_Icc (by norm_num : (-1 : ℝ) ≤ 1)] at hv
    obtain ⟨r, hr, rfl⟩ := hv
    simp only [mem_insert_iff, mem_singleton_iff] at hr
    rcases hr with rfl | rfl
    · apply hbasis (e (-1)) 1
      · rw [p1]
        change (-(-1 : ℝ)) = 1
        norm_num
      · intro k hk
        fin_cases k
        · change p 0 (e (-1)) = 1 at hk
          rw [p0] at hk
          change (-1 : ℝ) = 1 at hk
          norm_num at hk
        · rfl
    · apply hbasis (e 1) 0 (by rw [p0]; rfl)
      intro k hk
      fin_cases k
      · rfl
      · change p 1 (e 1) = 1 at hk
        rw [p1] at hk
        change (-(1 : ℝ)) = 1 at hk
        norm_num at hk

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_476647.main) := by
  intro h
  exact height_not_moment (h (M := S) area heightMap area_symplectic trivial_hamiltonian height_integrable
    height_delzant)

end SphereCounterexample
