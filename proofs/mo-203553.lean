import OMAStatements.S_mo_203553

open MeasureTheory ProbabilityTheory Filter Set

theorem OMA.solution : type_of% @OMA.S_mo_203553.main := by
  intro X Y mX mY μ ν _ _ f hf hfi m₀ hm κ _ hκ
  letI : MeasurableSpace X := mX
  let mp := m₀.prod mY
  let G := fun xy : X × Y => ∫ z, f (z, xy.2) ∂κ xy.1
  change @Measurable (X × Y) ℝ mp _ G ∧ G =ᵐ[μ.prod ν] (μ.prod ν)[f | mp]
  let η : @Kernel (X × Y) X mp mX :=
    κ.comap Prod.fst (@measurable_fst X Y m₀ mY)
  have hg' : @Measurable ((X × Y) × X) ℝ (mp.prod mX) _
      (fun q => f (q.2, q.1.2)) :=
    @Measurable.comp _ _ _ (mp.prod mX) (mX.prod mY) _ f _ hf ((@measurable_snd (X × Y) X mp mX).prodMk
      ((@measurable_snd X Y m₀ mY).comp (@measurable_fst (X × Y) X mp mX)))
  have hg : @Measurable (X × Y) ℝ mp _ G :=
    (hg'.stronglyMeasurable.integral_kernel_prod_right' (κ := η)).measurable
  have hmprod : mp ≤ mX.prod mY := by
    change m₀.comap (Prod.fst : X × Y → X) ⊔ mY.comap Prod.snd ≤
      mX.comap (Prod.fst : X × Y → X) ⊔ mY.comap Prod.snd
    exact sup_le_sup (MeasurableSpace.comap_mono hm) le_rfl
  have hgFull : @Measurable (X × Y) ℝ (mX.prod mY) _ G := fun _ hs => hmprod _ (hg hs)
  have hrows := (integrable_prod_iff' hfi.aestronglyMeasurable).mp hfi
  have hgI : Integrable G (μ.prod ν) := by
    apply (integrable_prod_iff' hgFull.stronglyMeasurable.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [hrows.1] with y hy
      exact integrable_condExp.congr (hκ (fun z => f (z, y)) hy).symm
    · apply hrows.2.mono' (hgFull.stronglyMeasurable.norm.integral_prod_left' (μ := μ)).aestronglyMeasurable
      filter_upwards [hrows.1] with y hy
      have hK := hκ (fun z => ‖f (z, y)‖) hy.norm
      have hL : Integrable (fun x => ∫ z, ‖f (z, y)‖ ∂κ x) μ :=
        integrable_condExp.congr hK.symm
      have hnonneg : 0 ≤ ∫ x, ‖G (x, y)‖ ∂μ :=
        integral_nonneg (fun _ => norm_nonneg _)
      rw [Real.norm_of_nonneg hnonneg]
      calc
        _ ≤ ∫ x, ∫ z, ‖f (z, y)‖ ∂κ x ∂μ :=
          integral_mono_of_nonneg (Eventually.of_forall (fun _ => norm_nonneg _)) hL
            (Eventually.of_forall (fun _ => norm_integral_le_integral_norm _))
        _ = ∫ x, (μ[(fun z => ‖f (z, y)‖) | m₀]) x ∂μ := integral_congr_ae hK
        _ = _ := integral_condExp (m₀ := mX) (μ := μ) (m := m₀) hm
  refine ⟨hg, ae_eq_condExp_of_forall_setIntegral_eq (μ := μ.prod ν) hmprod hfi
    (fun _ _ _ => hgI.integrableOn) ?_ hg.stronglyMeasurable.aestronglyMeasurable⟩
  intro s hs _
  have hs' : @MeasurableSet (X × Y) (mX.prod mY) s := hmprod s hs
  rw [← integral_indicator hs', ← integral_indicator hs',
    integral_prod_symm _ (hgI.indicator hs'), integral_prod_symm _ (hfi.indicator hs')]
  apply integral_congr_ae
  filter_upwards [hrows.1] with y hy
  let sy := {x | (x, y) ∈ s}
  have hsy : @MeasurableSet X m₀ sy :=
    (@measurable_prodMk_right X Y m₀ mY y) hs
  have hIg : (fun x => s.indicator G (x, y)) = sy.indicator (fun x => G (x, y)) := by
    funext x
    rfl
  have hIf : (fun x => s.indicator f (x, y)) = sy.indicator (fun x => f (x, y)) := by
    funext x
    rfl
  rw [hIg, hIf, integral_indicator (μ := μ) (mX := mX) (hm sy hsy), integral_indicator (μ := μ) (mX := mX) (hm sy hsy)]
  calc
    _ = ∫ x in sy, (μ[(fun z => f (z, y)) | m₀]) x ∂μ := by
      apply integral_congr_ae
      exact ae_restrict_of_ae (hκ (fun z => f (z, y)) hy)
    _ = _ := setIntegral_condExp hm hy hsy
