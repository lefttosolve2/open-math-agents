import OMAStatements.S_mo_251511

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_251511.main := by
  intro x
  set μ := gaussianReal 0 1 with hμ
  set c := Real.exp (x / 2) with hcdef
  have hc : 0 < c := Real.exp_pos _
  have hc2 : c ^ 2 = Real.exp x := by
    rw [hcdef, sq, ← Real.exp_add]
    congr 1
    ring
  have hpt : ∀ a : ℝ, μ {a} = 0 := fun a =>
    gaussianReal_absolutelyContinuous 0 one_ne_zero (Real.volume_singleton)
  haveI : NullSingletonClass μ := ⟨hpt⟩
  have hset : {z : ℝ | Real.log (z ^ 2) ≤ x} \ {0} = Set.Icc (-c) c \ {0} := by
    ext z
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h, hz⟩
      refine ⟨?_, hz⟩
      have hz2 : 0 < z ^ 2 := lt_of_le_of_ne (sq_nonneg z) (Ne.symm (pow_ne_zero 2 hz))
      rw [Real.log_le_iff_le_exp hz2, ← hc2] at h
      exact abs_le_of_sq_le_sq' h hc.le
    · rintro ⟨⟨h1, h2⟩, hz⟩
      refine ⟨?_, hz⟩
      have hz2 : 0 < z ^ 2 := lt_of_le_of_ne (sq_nonneg z) (Ne.symm (pow_ne_zero 2 hz))
      rw [Real.log_le_iff_le_exp hz2, ← hc2]
      nlinarith
  have hae : {z : ℝ | Real.log (z ^ 2) ≤ x} =ᵐ[μ] Set.Icc (-c) c := by
    have h1 := sdiff_null_ae_eq_self (μ := μ) (s := {z : ℝ | Real.log (z ^ 2) ≤ x}) (hpt 0)
    have h2 := sdiff_null_ae_eq_self (μ := μ) (s := Set.Icc (-c) c) (hpt 0)
    rw [hset] at h1
    exact h1.symm.trans h2
  rw [measureReal_congr hae, cdf_eq_real]
  have hsplit : μ.real (Set.Iic c) = μ.real (Set.Iic (-c)) + μ.real (Set.Ioc (-c) c) := by
    rw [← Set.Iic_union_Ioc_eq_Iic (by linarith : -c ≤ c)]
    exact measureReal_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
  have hIoc : μ.real (Set.Ioc (-c) c) = μ.real (Set.Icc (-c) c) := measureReal_congr Ioc_ae_eq_Icc
  have hm : μ.map (fun x => -x) = μ := by rw [hμ, gaussianReal_map_neg, neg_zero]
  have hneg : μ.real (Set.Iic (-c)) = μ.real (Set.Ici c) := by
    calc μ.real (Set.Iic (-c)) = (μ.map (fun x => -x)).real (Set.Iic (-c)) := by rw [hm]
      _ = μ.real ((fun x : ℝ => -x) ⁻¹' Set.Iic (-c)) :=
          map_measureReal_apply measurable_neg measurableSet_Iic
      _ = μ.real (Set.Ici c) := by
          congr 1
          ext z
          simp
  have hcomp : μ.real (Set.Ici c) + μ.real (Set.Iio c) = 1 := by
    have hu := measureReal_union (μ := μ) (s₁ := Set.Ici c) (s₂ := Set.Iio c)
      (Set.disjoint_left.mpr fun z h1 h2 => (not_lt.mpr (Set.mem_Ici.mp h1)) (Set.mem_Iio.mp h2))
      measurableSet_Iio
    rw [Set.Ici_union_Iio, probReal_univ] at hu
    linarith
  have hIio : μ.real (Set.Iio c) = μ.real (Set.Iic c) := measureReal_congr Iio_ae_eq_Iic
  linarith
