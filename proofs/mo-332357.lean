import OMAStatements.S_mo_332357

open MeasureTheory Set Metric

theorem OMA.solution : type_of% @OMA.S_mo_332357.main := by
  intro V E _ _ _ _ _ _ _ _ μ _ T hT
  let P := homeomorphUnitSphereProd V
  let S : Set (sphere (0 : V) 1 × Ioi (0 : ℝ)) :=
    {z | z.2.val * ‖T z.1.val‖ < 1}
  have hS : MeasurableSet S := (isOpen_lt (by fun_prop) continuous_const).measurableSet
  have hpre :
      Subtype.val '' (P ⁻¹' S) = {x : V | ‖T x‖ < 1} \ {0} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨?_, y.property⟩
      change (P y).2.val * ‖T (P y).1.val‖ < 1 at hy
      have he : (P y).2.val • (P y).1.val = (y : V) := by
        simpa only [P, homeomorphUnitSphereProd_symm_apply_coe] using
          congrArg Subtype.val (P.symm_apply_apply y)
      change ‖T (y : V)‖ < 1
      rw [← he, map_smul, norm_smul, Real.norm_of_nonneg (P y).2.property.le]
      exact hy
    · rintro ⟨hx, hx0⟩
      let y : ({0}ᶜ : Set V) := ⟨x, hx0⟩
      refine ⟨y, ?_, rfl⟩
      change (P y).2.val * ‖T (P y).1.val‖ < 1
      have he : (P y).2.val • (P y).1.val = x := by
        simpa only [P, homeomorphUnitSphereProd_symm_apply_coe] using
          congrArg Subtype.val (P.symm_apply_apply y)
      rwa [← Real.norm_of_nonneg (P y).2.property.le, ← norm_smul, ← map_smul, he]
  have hvol := μ.measurePreserving_homeomorphUnitSphereProd.measure_preimage hS.nullMeasurableSet
  change μ.comap Subtype.val (P ⁻¹' S) =
    (μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ V - 1))) S at hvol
  rw [comap_subtype_coe_apply (measurableSet_singleton _).compl, hpre,
    measure_sdiff_null (measure_singleton _), Measure.prod_apply hS] at hvol
  rw [hvol]
  apply lintegral_congr
  intro u
  have hu : 0 < ‖T (u : V)‖ := by
    apply norm_pos_iff.mpr
    intro h
    have hz := hT (h.trans (map_zero T).symm)
    have hn := mem_sphere_zero_iff_norm.mp u.property
    rw [hz, norm_zero] at hn
    norm_num at hn
  let r : Ioi (0 : ℝ) := ⟨‖T (u : V)‖⁻¹, inv_pos.mpr hu⟩
  have hsection : Prod.mk u ⁻¹' S = Iio r := by
    ext v
    change v.val * ‖T (u : V)‖ < 1 ↔ v.val < ‖T (u : V)‖⁻¹
    rw [← one_div, lt_div_iff₀ hu]
  rw [hsection, Measure.volumeIoiPow_apply_Iio,
    Nat.sub_add_cancel (Module.finrank_pos : 0 < Module.finrank ℝ V)]
  have hcast : ((Module.finrank ℝ V - 1 : ℕ) : ℝ) + 1 = (Module.finrank ℝ V : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel (Module.finrank_pos : 0 < Module.finrank ℝ V)
  rw [hcast]
