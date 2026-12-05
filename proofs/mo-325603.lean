import OMAStatements.S_mo_325603

open MeasureTheory Set OMA.S_mo_325603

private def signCube (ι : Type) : Set (ι → ℝ) :=
  Set.univ.pi (fun _ => {(-1 : ℝ), 1})

private theorem signed {ι : Type} {x : ι → ℝ} (hx : x ∈ signCube ι) :
    ∃ a : ι → Bool, ∀ i, x i = signValue (a i) := by
  classical
  refine ⟨fun i => decide (x i = 1), fun i => ?_⟩
  have hi : x i = -1 ∨ x i = 1 := by simpa using hx i (Set.mem_univ i)
  rcases hi with hi | hi <;> simp [signValue, hi]

private theorem cubeHull {ι : Type} [Fintype ι] {x : ι → ℝ}
    (hx : ∀ i, |x i| ≤ 1) : x ∈ convexHull ℝ (signCube ι) := by
  rw [signCube, convexHull_pi]
  intro i _
  rw [convexHull_pair, segment_eq_Icc (by norm_num : (-1 : ℝ) ≤ 1)]
  exact abs_le.mp (hx i)

private def outerRight {ι κ : Type} (y : κ → ℝ) : (ι → ℝ) →ₗ[ℝ] (ι × κ → ℝ) where
  toFun x ij := x ij.1 * y ij.2
  map_add' _ _ := funext fun _ => add_mul ..
  map_smul' _ _ := funext fun _ => by simp [mul_assoc]

private def outerLeft {ι κ : Type} (x : ι → ℝ) : (κ → ℝ) →ₗ[ℝ] (ι × κ → ℝ) where
  toFun y ij := x ij.1 * y ij.2
  map_add' _ _ := funext fun _ => mul_add ..
  map_smul' _ _ := funext fun _ => by simp [mul_left_comm]

private theorem outer_mem {ι κ : Type} [Fintype ι] [Fintype κ]
    (x : ι → ℝ) (y : κ → ℝ) (hx : ∀ i, |x i| ≤ 1) (hy : ∀ j, |y j| ≤ 1) :
    outerRight y x ∈ convexHull ℝ (signProducts ι κ) := by
  let S := convexHull ℝ (signProducts ι κ)
  have h₁ : ∀ b ∈ signCube κ, MapsTo (outerRight b) (signCube ι) S := by
    intro b hb a ha
    obtain ⟨ε, hε⟩ := signed ha
    obtain ⟨η, hη⟩ := signed hb
    apply subset_convexHull ℝ _
    exact ⟨(ε, η), funext fun ij => by show _ = a ij.1 * b ij.2; rw [hε, hη]⟩
  have h₂ (b) (hb : b ∈ signCube κ) : outerRight b x ∈ S := by
    have hmin := convexHull_min (h₁ b hb) ((convex_convexHull ℝ (signProducts ι κ)).linear_preimage (outerRight b))
    exact hmin (cubeHull hx)
  have hmin := convexHull_min h₂ ((convex_convexHull ℝ (signProducts ι κ)).linear_preimage (outerLeft x))
  exact hmin (cubeHull hy)

theorem OMA.solution : type_of% @OMA.S_mo_325603.main := by
  classical
  intro ι κ _ _ C
  constructor
  · rintro ⟨Ω, m, μ, hμ, X, Y, hX, hY, hXb, hYb, hC⟩
    let F (ω : Ω) (ij : ι × κ) := X ij.1 ω * Y ij.2 ω
    have hm : Measurable F := measurable_pi_lambda _ fun ij => (hX ij.1).mul (hY ij.2)
    have hi : Integrable F μ :=
      Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω =>
        (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun ij => by
          rw [Real.norm_eq_abs, show F ω ij = X ij.1 ω * Y ij.2 ω from rfl, abs_mul]
          exact mul_le_one₀ (hXb ij.1 ω) (abs_nonneg _) (hYb ij.2 ω))
    have heq : (∫ ω, F ω ∂μ) = C := by
      funext ⟨i,j⟩
      rw [hC]
      let ev : (ι × κ → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (i,j)
      change ev (∫ ω, F ω ∂μ) = _
      rw [← ev.integral_comp_comm hi]
      rfl
    rw [← heq]
    exact (convex_convexHull ℝ _).integral_mem
      ((finite_range _).isClosed_convexHull ℝ)
      (Filter.Eventually.of_forall fun ω => outer_mem _ _ (fun i => hXb i ω) (fun j => hYb j ω)) hi
  · intro h
    obtain ⟨Ω, inst, w, Z, hw, hw1, hZ, hsum⟩ := mem_convexHull_iff_exists_fintype.mp h
    choose ab hab using hZ
    letI : MeasurableSpace Ω := ⊤
    haveI : MeasurableSingletonClass Ω := ⟨fun _ => trivial⟩
    have hweight : (∑ ω, ENNReal.ofReal (w ω)) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ => hw ω), hw1, ENNReal.ofReal_one]
    let p := PMF.ofFintype (fun ω => ENNReal.ofReal (w ω)) hweight
    let X (i : ι) (ω : Ω) := signValue ((ab ω).1 i)
    let Y (j : κ) (ω : Ω) := signValue ((ab ω).2 j)
    have hb (b : Bool) : |signValue b| ≤ 1 := by cases b <;> norm_num [signValue]
    refine ⟨Ω, inferInstance, p.toMeasure, inferInstance, X, Y,
      fun _ => measurable_of_countable _, fun _ => measurable_of_countable _,
      fun _ _ => hb _, fun _ _ => hb _, ?_⟩
    intro i j
    rw [PMF.integral_eq_tsum _ _ Integrable.of_finite, tsum_fintype]
    have eq := congrFun hsum (i,j)
    simpa [p, X, Y, ← hab, ENNReal.toReal_ofReal, hw, Finset.sum_apply, smul_eq_mul] using eq.symm
