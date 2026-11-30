import OMAStatements.S_mo_158441

open MeasureTheory OMA.S_mo_158441
open scoped CompactlySupported

private noncomputable def singletonBump {X : Type} [TopologicalSpace X]
    [DiscreteTopology X] (x : X) : C_c(X, ℝ) := by
  classical
  refine ⟨⟨fun y => if y = x then 1 else 0, continuous_of_discreteTopology⟩, ?_⟩
  apply exists_compact_iff_hasCompactSupport.mp
  exact ⟨{x}, isCompact_singleton, fun y hy => if_neg hy⟩

private theorem singletonBump_apply {X : Type} [TopologicalSpace X]
    [DiscreteTopology X] (x y : X) [Decidable (y = x)] :
    singletonBump x y = if y = x then 1 else 0 := by
  by_cases h : y = x <;> simp [singletonBump, h]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_158441.main) := by
  intro h
  classical
  let G := ℤ × ℤ
  let π : G →+ ℤ := AddMonoidHom.fst ℤ ℤ
  let H := π.ker
  let Q := G ⧸ H
  let e : Q ≃+ ℤ := QuotientAddGroup.quotientKerEquivOfSurjective π
    (fun z => ⟨(z, 0), rfl⟩)
  letI : Infinite Q := Infinite.of_injective e.symm e.symm.injective
  letI : MeasurableSpace Q := borel Q
  letI : BorelSpace Q := ⟨rfl⟩
  letI : DiscreteTopology Q := QuotientAddGroup.discreteTopology (isOpen_discrete _)
  let σ₀ : Measure Q := Measure.addHaar
  have hv : VAddInvariantMeasure G Q σ₀ := by
    constructor
    intro g s _
    change σ₀ ((fun x : Q => (g : Q) + x) ⁻¹' s) = σ₀ s
    exact measure_preimage_add σ₀ (g : Q) s
  obtain ⟨σ, hσ, χ, _, _, hχ⟩ :=
    h G (Measure.addHaar : Measure G) H (isClosed_discrete _)
      ⟨σ₀, inferInstance, inferInstance, hv⟩
  let πQ : G → Q := QuotientAddGroup.mk
  have hfinite : (tsupport (χ : G → ℝ)).Finite := χ.hasCompactSupport.finite_of_discrete
  have hproper : πQ '' tsupport (χ : G → ℝ) ≠ Set.univ := by
    intro he
    exact Set.infinite_univ (he ▸ hfinite.image πQ)
  obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem _).mp hproper
  let f := singletonBump x
  have hzero : (fun g : G => χ g * f (g : Q)) = 0 := by
    funext g
    by_cases hg : (g : Q) = x
    · have hgχ : χ g = 0 := image_eq_zero_of_notMem_tsupport
        (fun hmem => hx ⟨g, hmem, hg⟩)
      simp [hgχ]
    · simp [f, singletonBump_apply, hg]
  letI : σ.Regular := hσ.1
  letI : Measure.IsOpenPosMeasure σ := hσ.2.1
  have hpos : 0 < ∫ y, f y ∂σ := by
    apply integral_pos_of_integrable_nonneg_nonzero (x := x) f.continuous
      (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)
    · intro y
      by_cases he : y = x <;> simp [f, singletonBump_apply, he]
    · simp [f, singletonBump_apply]
  rw [hχ f, hzero] at hpos
  simp at hpos
