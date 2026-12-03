import OMAStatements.S_mo_318814
open MeasureTheory ProbabilityTheory
open scoped NNReal MeasureTheory ProbabilityTheory
open OMA.S_mo_318814
private noncomputable def spike {α : Type*} (t : ℝ≥0) (_ : α) : ℝ := if t = 1 then 1 else 0
private lemma spike_ae {α : Type*} (ω : α) (k : ℕ) : (fun t : ℝ => spike (Real.toNNReal t) ω ^ k) =ᵐ[volume] (fun _ => (0 : ℝ)^k) := by
  filter_upwards [show ∀ᵐ t : ℝ ∂volume, t ≠ 1 by simp [ae_iff]] with t ht
  have h : Real.toNNReal t ≠ 1 := by
    intro he
    have hh := congrArg (fun x : ℝ≥0 => (x : ℝ)) he
    change (t.toNNReal : ℝ) = (1 : ℝ≥0) at hh
    simp only [Real.coe_toNNReal', NNReal.coe_one] at hh
    rcases le_total 0 t with hp | hn
    · rw [max_eq_left hp] at hh
      exact ht hh
    · rw [max_eq_right hn] at hh
      norm_num at hh
  simp [spike, h]
private lemma spi {α : Type*} (s T : ℝ≥0) (k : ℕ) : powerIntegral (spike (α := α)) s T k = powerIntegral (fun _ _ => 0) s T k := by
  funext ω
  exact integral_congr_ae (ae_restrict_of_ae (spike_ae ω k))
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_318814.main) := by
  intro h
  specialize h PUnit (m := ⊤) (Measure.dirac PUnit.unit)
  letI m : MeasurableSpace PUnit := ⊤
  let μ : Measure PUnit := Measure.dirac PUnit.unit
  let F : Filtration ℝ≥0 m := Filtration.const ℝ≥0 m le_rfl
  have rc : F.IsRightContinuous := ⟨by intro t; exact le_top⟩
  have ex0 : momentsExist μ (fun _ _ => 0) := by
    intro s T hs k
    exact ⟨ae_of_all _ (fun _ => integrableOn_const measure_Icc_lt_top.ne), integrable_const _⟩
  have ex1 : momentsExist μ spike := by
    intro s T hs k
    constructor
    · apply ae_of_all
      intro ω
      exact (integrableOn_congr_fun_ae (ae_restrict_of_ae (spike_ae ω k))).mpr (integrableOn_const measure_Icc_lt_top.ne)
    · rw [spi]
      exact (ex0 s T hs k).2
  have eq := h F F (fun _ _ => 0) spike le_rfl rc
    (by intro t N hN; exact MeasurableSpace.measurableSet_top) (adapted_const F 0)
    (by intro t; exact measurable_const) ex0 ex1
    (by intro s T hs k; rw [spi]) 1
  have bad := eq.exists
  simpa [spike] using bad
