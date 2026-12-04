import OMAStatements.S_mo_456808

open OMA.S_mo_456808 Set Filter
open scoped Matrix Topology

private noncomputable def projectiveLine : SmoothProjectiveVariety 1 where
  ideal := ⊥
  homogeneous := ⟨∅, (Ideal.span_empty).symm, by simp⟩
  irreducible := by
    rw [MvPolynomial.zeroLocus_bot]
    change (MvPolynomial.vanishingIdeal ℂ (Set.univ : Set (Coordinates 1))).IsPrime
    suffices MvPolynomial.vanishingIdeal ℂ (Set.univ : Set (Coordinates 1)) = ⊥ by
      rw [this]
      exact Ideal.isPrime_bot
    apply le_antisymm _ bot_le
    intro p hp
    apply Ideal.mem_bot.mpr
    apply MvPolynomial.funext
    intro x
    simpa [MvPolynomial.aeval_eq_eval] using
      (MvPolynomial.mem_vanishingIdeal_iff.mp hp x (Set.mem_univ x))
  nonempty := by
    refine ⟨fun _ => 1, ?_⟩
    rw [MvPolynomial.zeroLocus_bot]
    refine ⟨Set.mem_univ _, ?_⟩
    intro h
    exact one_ne_zero (congrFun h 0)
  smooth := by
    intro v hv
    refine ⟨∅, OpenPartialHomeomorph.refl _, ?_, ?_, ?_, ?_⟩
    · simp
    · exact differentiableOn_id
    · exact differentiableOn_id
    · simp

private theorem projectiveLine_mem (x : Coordinates 1) :
    x ∈ projectiveLine.representatives ↔ x ≠ 0 := by
  simp [SmoothProjectiveVariety.representatives, projectiveLine]

private def globalCover : ProjectiveCover projectiveLine where
  Index := Unit
  U _ := projectiveLine.representatives
  isOpen _ := by
    refine ⟨⟨univ, isOpen_univ, by simp⟩, ?_⟩
    intro x a ha
    exact (projectiveLine_mem _).mpr (smul_ne_zero ha ((projectiveLine_mem _).mp x.property))
  covers x hx := ⟨(), hx⟩

private def trivialPlane : HolomorphicBundle projectiveLine 2 where
  cover := globalCover
  transition _ _ _ := 1
  transition_holomorphic _ _ r c _x :=
    ⟨univ, fun _ => (1 : Gram 2) r c, isOpen_univ, trivial, differentiableOn_const _, fun _ _ => rfl⟩
  transition_invariant _ _ _ _ _ _ _ := rfl
  transition_self _ _ := rfl
  cocycle _ _ _ _ _ _ _ := one_mul _

private def trivialReduction : OrthogonalReductions trivialPlane where
  frames _ _ := {g | (g : Gram 2) ∈ Matrix.orthogonalGroup (Fin 2) ℂ}
  invariant _ _ _ _ _ _ := rfl
  compatible _ _ _ _ _ g := by
    change _ ↔ (((1 : Frame 2) * g : Frame 2) : Gram 2) ∈ Matrix.orthogonalGroup (Fin 2) ℂ
    rw [one_mul]
    rfl
  localFrame i x := by
    refine ⟨globalCover.U i, Subset.rfl, fun _ => 1, globalCover.isOpen i, x.property,
      fun _ _ _ _ _ => rfl, ?_, ?_⟩
    · intro r c y
      exact ⟨univ, fun _ => (1 : Gram 2) r c, isOpen_univ, trivial, differentiableOn_const _,
        fun _ _ => rfl⟩
    · intro y g
      simp

private theorem coordinate_open (i : Fin 2) : IsOpen {x : Coordinates 1 | x i ≠ 0} :=
  isOpen_ne_fun (continuous_apply i) continuous_const

private def lineCover : ProjectiveCover projectiveLine where
  Index := Fin 2
  U i := {x | x i ≠ 0}
  isOpen i := by
    refine ⟨⟨{x | x i ≠ 0}, coordinate_open i, ?_⟩, ?_⟩
    · apply Set.ext
      intro x
      refine ⟨fun hx => ⟨(projectiveLine_mem _).mpr ?_, hx⟩, fun hx => hx.2⟩
      intro h
      exact hx (congrFun h i)
    · intro x a ha
      exact mul_ne_zero ha x.property
  covers x hx := by
    by_contra h
    apply (projectiveLine_mem x).mp hx
    funext i
    by_contra hi
    exact h ⟨i, hi⟩

/-- The matrix of multiplication by a nonzero scalar in dimension one. -/
private noncomputable def scalarFrame (z : ℂ) (hz : z ≠ 0) : Frame 1 :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.of fun _ _ => z : Gram 1) (by
    rw [Matrix.det_fin_one]
    exact hz)

private noncomputable def lineTransition (j i : Fin 2) (x : (lineCover.U j ∩ lineCover.U i : Set (Coordinates 1))) :
    Frame 1 :=
  scalarFrame (x.val j / x.val i) (div_ne_zero x.property.1 x.property.2)

/-- The tautological line, with local generator x divided by its chosen nonzero coordinate. -/
private noncomputable def tautologicalLine : HolomorphicBundle projectiveLine 1 where
  cover := lineCover
  transition := lineTransition
  transition_holomorphic j i r c x := by
    refine ⟨lineCover.U i, fun v => v j / v i,
      coordinate_open i, x.property.2, ?_, fun _ _ => rfl⟩
    intro v hv
    have hj : DifferentiableAt ℂ (fun w : Coordinates 1 => w j) v :=
      differentiableAt_apply (𝕜 := ℂ) (j : Fin 2) v
    have hi : DifferentiableAt ℂ (fun w : Coordinates 1 => w i) v :=
      differentiableAt_apply (𝕜 := ℂ) (i : Fin 2) v
    have hprod : DifferentiableAt ℂ (fun w : Coordinates 1 => w j * (w i)⁻¹) v :=
      hj.mul (hi.inv hv)
    simpa only [div_eq_mul_inv] using hprod.differentiableWithinAt
  transition_invariant j i x y a ha hy := by
    apply Matrix.GeneralLinearGroup.ext
    intro r c
    change y.val j / y.val i = x.val j / x.val i
    rw [hy]
    change (a * x.val j) / (a * x.val i) = x.val j / x.val i
    exact mul_div_mul_left _ _ ha
  transition_self i x := by
    apply Matrix.GeneralLinearGroup.ext
    intro r c
    fin_cases r
    fin_cases c
    change x.val i / x.val i = (1 : Gram 1) 0 0
    rw [Matrix.one_apply_eq]
    exact div_self x.property.1
  cocycle k j i x hk hj hi := by
    apply Matrix.GeneralLinearGroup.ext
    intro r c
    rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_one]
    change (x k / x j) * (x j / x i) = x k / x i
    change x j ≠ 0 at hj
    change x i ≠ 0 at hi
    field_simp

private def chartPoint (i : Fin 2) (z : ℂ) : Coordinates 1 :=
  fun j => if j = i then 1 else z

private theorem chartPoint_mem (i : Fin 2) (z : ℂ) : chartPoint i z ∈ lineCover.U i := by
  change (if i = i then (1 : ℂ) else z) ≠ 0
  simp

private theorem chartPoint_differentiable (i : Fin 2) : Differentiable ℂ (chartPoint i) := by
  rw [differentiable_pi]
  intro j
  by_cases h : j = i <;> simp [chartPoint, h]

private theorem holomorphic_along {N : ℕ} {U : Set (Coordinates N)} {f : U → ℂ}
    (hf : HolomorphicOn f) (p : ℂ → U) (hp : Differentiable ℂ fun z => (p z).val) :
    Differentiable ℂ fun z => f (p z) := by
  intro z
  obtain ⟨W, g, hW, hz, hg, hagree⟩ := hf (p z)
  apply ((hg.differentiableAt (hW.mem_nhds hz)).comp z (hp z)).congr_of_eventuallyEq
  have he := (hp.continuous.continuousAt (x := z)).preimage_mem_nhds (hW.mem_nhds hz)
  filter_upwards [he] with t ht
  exact (hagree (p t) ht).symm

private theorem negative_line_coefficient (f g : ℂ → ℂ)
    (hf : Differentiable ℂ f) (hg : Continuous g)
    (h : ∀ z : ℂ, z ≠ 0 → g z⁻¹ = z * f z) : f 0 = 0 := by
  have hinv : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded
  have hlim : Tendsto (fun z : ℂ => z⁻¹ * g z⁻¹) (cocompact ℂ) (𝓝 0) := by
    simpa only [zero_mul, Function.comp_def] using
      hinv.mul ((hg.continuousAt (x := 0)).tendsto.comp hinv)
  apply hf.apply_eq_of_tendsto_cocompact 0
  apply hlim.congr'
  filter_upwards [isCompact_singleton (x := (0 : ℂ)) |>.compl_mem_cocompact] with z hz
  have hz' : z ≠ 0 := hz
  rw [h z hz', ← mul_assoc, inv_mul_cancel₀ hz', one_mul]

private def coefficientPoint (i : Fin 2) (z : ℂ) :
    (trivialPlane.cover.U () ∩ tautologicalLine.cover.U i : Set (Coordinates 1)) :=
  ⟨chartPoint i z, (projectiveLine_mem _).mpr fun h =>
    (chartPoint_mem i z) (congrFun h i), chartPoint_mem i z⟩

private theorem no_orthogonal_form : IsEmpty (OrthogonalForms trivialPlane tautologicalLine) := by
  constructor
  intro B
  have hzero (r c : Fin 2) : B.gram () (0 : Fin 2) (coefficientPoint 0 0) r c = 0 := by
    let f : ℂ → ℂ := fun z => B.gram () (0 : Fin 2) (coefficientPoint 0 z) r c
    let g : ℂ → ℂ := fun z => B.gram () (1 : Fin 2) (coefficientPoint 1 z) r c
    have hf : Differentiable ℂ f :=
      holomorphic_along (B.holomorphic () (0 : Fin 2) r c) (coefficientPoint 0) (chartPoint_differentiable 0)
    have hg : Differentiable ℂ g :=
      holomorphic_along (B.holomorphic () (1 : Fin 2) r c) (coefficientPoint 1) (chartPoint_differentiable 1)
    apply negative_line_coefficient f g hf hg.continuous
    intro z hz
    let x := chartPoint 0 z
    have he : x ∈ trivialPlane.cover.U () := (coefficientPoint 0 z).property.1
    have h0 : x ∈ tautologicalLine.cover.U (0 : Fin 2) := chartPoint_mem 0 z
    have h1 : x ∈ tautologicalLine.cover.U (1 : Fin 2) := by
      change x 1 ≠ 0
      simpa [x, chartPoint] using hz
    have hscale : chartPoint 1 z⁻¹ = z⁻¹ • x := by
      ext j
      fin_cases j
      · simp [x, chartPoint]
      · simp [x, chartPoint, inv_mul_cancel₀ hz]
    have hinv := B.invariant () (1 : Fin 2) ⟨x, he, h1⟩ (coefficientPoint 1 z⁻¹) z⁻¹ (inv_ne_zero hz) hscale
    have hcompat := B.compatible () () (0 : Fin 2) (1 : Fin 2) x he he h0 h1
    change (1 : Gram 2)ᵀ * B.gram () (1 : Fin 2) ⟨x, he, h1⟩ * 1 =
      (x 1 / x 0) • B.gram () (0 : Fin 2) ⟨x, he, h0⟩ at hcompat
    rw [← hinv] at hcompat
    have hh := congrArg (fun A : Gram 2 => A r c) hcompat
    simpa [g, f, coefficientPoint, x, chartPoint] using hh
  have hM : B.gram () (0 : Fin 2) (coefficientPoint 0 0) = 0 := Matrix.ext hzero
  exact B.nondegenerate () (0 : Fin 2) (coefficientPoint 0 0) (by rw [hM, Matrix.det_zero])

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_456808.main) := by
  intro h
  obtain ⟨equiv⟩ := h 1 projectiveLine 2 trivialPlane tautologicalLine
  exact no_orthogonal_form.false (equiv.symm trivialReduction)
