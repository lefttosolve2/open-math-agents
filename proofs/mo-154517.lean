import OMAStatements.S_mo_154517
open OMA.S_mo_154517
open MeasureTheory
namespace OMAAux_S_mo_154517
open MeasureTheory
open scoped ENNReal
theorem main_aux : ¬ (∀ (rate : ℝ), 0 < rate →
      ∀ (μ ν : Measure ℝ), IsProbabilityMeasure μ → IsProbabilityMeasure ν →
      (∀ᵐ z ∂μ, 0 ≤ z) → (∀ᵐ z ∂ν, 0 ≤ z) →
      Integrable id μ → Integrable id ν →
      (∫ z, z ∂μ) = (∫ z, z ∂ν) →
      (∃ m, (∀ r, IsMedian μ r ↔ r = m) ∧ (∀ r, IsMedian ν r ↔ r = m)) →
      ∀ t : ℝ, 0 ≤ t → expectedPopulation rate t μ = expectedPopulation rate t ν) := by
  classical
  intro h
  let μ : Measure ℝ := (3⁻¹ : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1 + Measure.dirac 2)
  let ν : Measure ℝ := Measure.dirac 1
  have hμ : IsProbabilityMeasure μ := by
    constructor
    simp only [μ, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
    rw [show (1:ℝ≥0∞) + 1 + 1 = 3 by norm_num, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  have hval : ∀ (f : ℝ → ℝ), Measurable f → Integrable f μ ∧ ∫ z, f z ∂μ = (f 0 + f 1 + f 2) / 3 := by
    intro f hf
    have hi : ∀ x : ℝ, Integrable f (Measure.dirac x) := fun x =>
      integrable_dirac' hf.stronglyMeasurable (by simp)
    have h01 := (hi 0).add_measure (hi 1)
    have h012 := h01.add_measure (hi 2)
    refine ⟨h012.smul_measure (by norm_num), ?_⟩
    simp only [μ]
    rw [integral_smul_measure, integral_add_measure h01 (hi 2), integral_add_measure (hi 0) (hi 1)]
    simp
    ring
  have half : ∀ s : Set ℝ, MeasurableSet s → (ENNReal.ofReal (1/2) ≤ μ s ↔
      ((0:ℝ) ∈ s ∧ (1:ℝ) ∈ s) ∨ ((0:ℝ) ∈ s ∧ (2:ℝ) ∈ s) ∨ ((1:ℝ) ∈ s ∧ (2:ℝ) ∈ s)) := by
    intro s hs
    have e : μ s = ENNReal.ofReal (((if (0:ℝ) ∈ s then 1 else 0) + (if (1:ℝ) ∈ s then 1 else 0)
        + (if (2:ℝ) ∈ s then (1:ℝ) else 0)) / 3) := by
      have h3 : (3⁻¹ : ℝ≥0∞) = ENNReal.ofReal (3⁻¹) := by
        rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
      have hd : ∀ x : ℝ, Measure.dirac x s = ENNReal.ofReal (if x ∈ s then 1 else 0) := by
        intro x
        rw [Measure.dirac_apply' x hs]
        by_cases hx : x ∈ s <;> simp [hx]
      have hnn : ∀ x : ℝ, (0:ℝ) ≤ (if x ∈ s then 1 else 0) := fun x => by split_ifs <;> norm_num
      simp only [μ, Measure.smul_apply, Measure.add_apply, smul_eq_mul, hd]
      rw [← ENNReal.ofReal_add (hnn _) (hnn _), ← ENNReal.ofReal_add (add_nonneg (hnn _) (hnn _)) (hnn _),
        h3, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring
    rw [e, ENNReal.ofReal_le_ofReal_iff (by positivity)]
    by_cases h0 : (0:ℝ) ∈ s <;> by_cases h1 : (1:ℝ) ∈ s <;> by_cases h2 : (2:ℝ) ∈ s <;>
      simp [h0, h1, h2] <;> norm_num
  have halfν : ∀ s : Set ℝ, MeasurableSet s → (ENNReal.ofReal (1/2) ≤ ν s ↔ (1:ℝ) ∈ s) := by
    intro s hs
    simp only [ν]
    rw [Measure.dirac_apply' _ hs]
    by_cases h1 : (1:ℝ) ∈ s
    · simp only [Set.indicator_of_mem h1, Pi.one_apply, h1, iff_true]
      rw [ENNReal.ofReal_le_one]; norm_num
    · simp [Set.indicator_of_notMem h1, h1]
  have hmedμ : ∀ r, IsMedian μ r ↔ r = 1 := by
    intro r
    unfold IsMedian
    rw [half _ measurableSet_Iic, half _ measurableSet_Ici]
    simp only [Set.mem_Iic, Set.mem_Ici]
    constructor
    · rintro ⟨h1, h2⟩
      have a : (1:ℝ) ≤ r := by
        rcases h1 with h | h | h <;> linarith [h.1, h.2]
      have b : r ≤ 1 := by
        rcases h2 with h | h | h <;> linarith [h.1, h.2]
      linarith
    · rintro rfl
      exact ⟨Or.inl ⟨by norm_num, le_refl _⟩, Or.inr (Or.inr ⟨le_refl _, by norm_num⟩)⟩
  have hmedν : ∀ r, IsMedian ν r ↔ r = 1 := by
    intro r
    unfold IsMedian
    rw [halfν _ measurableSet_Iic, halfν _ measurableSet_Ici]
    simp only [Set.mem_Iic, Set.mem_Ici]
    exact ⟨fun ⟨a, b⟩ => le_antisymm b a, fun h => by rw [h]; exact ⟨le_refl _, le_refl _⟩⟩
  have hae : ∀ᵐ z ∂μ, (0:ℝ) ≤ z := by
    rw [ae_iff]
    simp only [μ, Measure.smul_apply, Measure.add_apply, smul_eq_mul]
    have hm : MeasurableSet {z : ℝ | ¬ 0 ≤ z} := (measurableSet_le measurable_const measurable_id).compl
    rw [Measure.dirac_apply' _ hm, Measure.dirac_apply' _ hm, Measure.dirac_apply' _ hm]
    simp
  have haeν : ∀ᵐ z ∂ν, (0:ℝ) ≤ z := by
    have hm : MeasurableSet {z : ℝ | 0 ≤ z} := measurableSet_le measurable_const measurable_id
    exact (ae_dirac_iff hm).2 zero_le_one
  have hiν : Integrable id ν := integrable_dirac' measurable_id.stronglyMeasurable (by simp)
  have key := h 1 one_pos μ ν hμ (by infer_instance) hae haeν (hval id measurable_id).1 hiν
    (by
      have := (hval id measurable_id).2
      simp only [id] at this
      rw [this]
      simp only [ν, integral_dirac]
      norm_num)
    ⟨1, hmedμ, hmedν⟩ 1 zero_le_one
  unfold expectedPopulation at key
  rw [(hval (fun z => min z 1) (measurable_id.min measurable_const)).2] at key
  simp only [ν, integral_dirac] at key
  norm_num at key
end OMAAux_S_mo_154517

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_154517.main) := by exact @OMAAux_S_mo_154517.main_aux
