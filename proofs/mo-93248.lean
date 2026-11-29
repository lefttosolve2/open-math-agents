import OMAStatements.S_mo_93248

open MeasureTheory

private noncomputable def μ4 : Measure (Fin 4) :=
  (4 : ENNReal)⁻¹ • Measure.count

private instance isProbabilityMeasure_μ4 : IsProbabilityMeasure μ4 := by
  refine ⟨?_⟩
  simp [μ4, Measure.count_univ]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private def X1 : Fin 4 → ℝ
  | 0 => -2
  | 1 => -2
  | 2 => 1
  | 3 => 1

private def X2 : Fin 4 → ℝ
  | 0 => -2
  | 1 => 2
  | 2 => -1
  | 3 => -1

private def Y0 : Fin 4 → ℝ
  | 0 => 0
  | 1 => 0
  | 2 => -1
  | 3 => 1

private def σ4 : Fin 4 ≃ Fin 4 where
  toFun
    | 0 => 0
    | 1 => 3
    | 2 => 1
    | 3 => 2
  invFun
    | 0 => 0
    | 1 => 2
    | 2 => 3
    | 3 => 1
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private lemma μ4_singleton (i : Fin 4) : μ4 {i} = (4 : ENNReal)⁻¹ := by
  simp [μ4]

private lemma μ4_map_σ4 : μ4.map σ4 = μ4 := by
  refine Measure.ext_of_singleton fun i => ?_
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton i)]
  have hpre : σ4 ⁻¹' {i} = {σ4.symm i} := by
    ext j
    simp [← Equiv.eq_symm_apply]
  rw [hpre, μ4_singleton, μ4_singleton]

private lemma condExp_Y0_eq_zero (X : Fin 4 → ℝ) (h23 : X 2 = X 3) :
    μ4[Y0 | MeasurableSpace.comap X inferInstance] =ᵐ[μ4] 0 := by
  have hm : MeasurableSpace.comap X inferInstance ≤ (inferInstance : MeasurableSpace (Fin 4)) :=
    (measurable_of_countable X).comap_le
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm (Integrable.of_finite)
    (fun s _ _ => integrableOn_zero) (fun s hs _ => ?_) stronglyMeasurable_const.aestronglyMeasurable).symm
  change ∫ _ in s, (0 : ℝ) ∂μ4 = ∫ x in s, Y0 x ∂μ4
  rw [integral_zero]
  rcases hs with ⟨t, _, rfl⟩
  rw [integral_fintype Integrable.of_finite]
  simp only [Fin.sum_univ_four, Y0, smul_zero, zero_add]
  have hmem : ((2 : Fin 4) ∈ X ⁻¹' t) ↔ ((3 : Fin 4) ∈ X ⁻¹' t) := by
    simp [Set.mem_preimage, h23]
  have heq : (μ4.restrict (X ⁻¹' t)).real {2} = (μ4.restrict (X ⁻¹' t)).real {3} := by
    by_cases h2 : (2 : Fin 4) ∈ X ⁻¹' t
    · have h3 : (3 : Fin 4) ∈ X ⁻¹' t := hmem.mp h2
      have hs2 : ({2} : Set (Fin 4)) ∩ (X ⁻¹' t) = {2} := Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr h2)
      have hs3 : ({3} : Set (Fin 4)) ∩ (X ⁻¹' t) = {3} := Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr h3)
      simp [Measure.real, Measure.restrict_apply (measurableSet_singleton _), hs2, hs3, μ4_singleton]
    · have h3 : (3 : Fin 4) ∉ X ⁻¹' t := mt hmem.mpr h2
      have hs2 : ({2} : Set (Fin 4)) ∩ (X ⁻¹' t) = ∅ := Set.singleton_inter_eq_empty.mpr h2
      have hs3 : ({3} : Set (Fin 4)) ∩ (X ⁻¹' t) = ∅ := Set.singleton_inter_eq_empty.mpr h3
      simp [Measure.real, Measure.restrict_apply (measurableSet_singleton _), hs2, hs3]
  rw [heq]
  ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_93248.main) := by
  intro hmain
  have hZ : μ4.map (fun ω => X1 ω + Y0 ω) = μ4.map (fun ω => X2 ω + Y0 ω) := by
    have hcomp : (fun ω => X2 ω + Y0 ω) = (fun ω => X1 ω + Y0 ω) ∘ σ4 := by
      funext i
      fin_cases i <;> norm_num [X1, X2, Y0, σ4]
    rw [hcomp, ← Measure.map_map (measurable_of_countable _) (measurable_of_countable _), μ4_map_σ4]
  have hXeq := hmain (Fin 4) (Fin 4) μ4 μ4 X1 Y0 X2 Y0
    (measurable_of_countable _) (measurable_of_countable _)
    (measurable_of_countable _) (measurable_of_countable _)
    Integrable.of_finite Integrable.of_finite
    (condExp_Y0_eq_zero X1 rfl)
    (condExp_Y0_eq_zero X2 rfl)
    rfl hZ
  have h1 := congrArg (fun m : Measure ℝ => m ({1} : Set ℝ)) hXeq
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
      Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)] at h1
  have hpre2 : X2 ⁻¹' ({1} : Set ℝ) = ∅ := by
    ext i
    fin_cases i <;> norm_num [X2]
  have hpre1 : ({2} : Set (Fin 4)) ⊆ X1 ⁻¹' ({1} : Set ℝ) := by
    intro i hi
    simp only [Set.mem_singleton_iff] at hi
    subst hi
    simp [X1]
  rw [hpre2, measure_empty] at h1
  have hpos : (0 : ENNReal) < μ4 (X1 ⁻¹' ({1} : Set ℝ)) := by
    calc (0 : ENNReal) < (4 : ENNReal)⁻¹ := ENNReal.inv_pos.mpr (by norm_num)
      _ = μ4 {2} := (μ4_singleton 2).symm
      _ ≤ μ4 (X1 ⁻¹' ({1} : Set ℝ)) := measure_mono hpre1
  rw [h1] at hpos
  exact lt_irrefl 0 hpos
