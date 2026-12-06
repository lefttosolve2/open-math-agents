import OMAStatements.S_mo_289930
open OMA.S_mo_289930
open MeasureTheory
namespace OMAAux_S_mo_289930

theorem main_aux : ¬ (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Ω → ℝ), Measurable X → Measurable Y → (∀ ω, 0 < X ω) → (∀ ω, 0 < Y ω) →
    (∀ x : ℝ, P {ω | x < X ω} ≤ P {ω | x < Y ω}) →
    ∃ N : Set Ω, P N = 0 ∧ ∃ X' Y' Z : Ω → ℝ, Measurable X' ∧ Measurable Y' ∧ Measurable Z ∧
      P.map X' = P.map X ∧ P.map Y' = P.map Y ∧ ∀ ω ∉ N, 0 ≤ Z ω ∧ Y' ω = X' ω + Z ω) := by
  classical
  intro h
  let t : ENNReal := (3 : ENNReal)⁻¹
  have ht0 : t ≠ 0 := by simp [t]
  have ht2 : t ≠ 2 * t := by
    intro h2
    have : t * 1 = t * 2 := by rw [mul_one, mul_comm t 2]; exact h2
    have h3 : (1 : ENNReal) = 2 := (ENNReal.mul_right_inj ht0 (by simp [t])).1 this
    norm_num at h3
  have ht3 : t + 2 * t = 1 := by
    have : t + 2 * t = 3 * t := by ring
    rw [this]; simp only [t]; exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  let P : Measure Bool := t • Measure.dirac true + (2 * t) • Measure.dirac false
  have hP : ∀ S : Set Bool, P S = (if true ∈ S then t else 0) + (if false ∈ S then 2 * t else 0) := by
    intro S
    have hS : MeasurableSet S := MeasurableSpace.measurableSet_top
    simp [P, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ hS, Set.indicator_apply]
  have : IsProbabilityMeasure P := ⟨by rw [hP]; simp [ht3]⟩
  let X : Bool → ℝ := fun b => if b then 5 else 1
  let Y : Bool → ℝ := fun b => if b then 2 else 6
  have ht_le : t ≤ 2 * t := by
    calc t = 1 * t := (one_mul t).symm
      _ ≤ 2 * t := by gcongr; norm_num
  have hXm : Measurable X := Measurable.of_discrete
  have hYm : Measurable Y := Measurable.of_discrete
  have hXpos : ∀ ω, 0 < X ω := by intro ω; cases ω <;> simp [X]
  have hYpos : ∀ ω, 0 < Y ω := by intro ω; cases ω <;> simp [Y]
  have hdom : ∀ x : ℝ, P {ω | x < X ω} ≤ P {ω | x < Y ω} := by
    intro x
    rw [hP, hP]
    simp only [Set.mem_setOf_eq, X, Y]
    simp only [if_true, Bool.false_eq_true, if_false]
    by_cases h1 : x < 1
    · have h2 : x < 2 := by linarith
      have h5 : x < 5 := by linarith
      have h6 : x < 6 := by linarith
      simp [h1, h2, h5, h6]
    · by_cases h2 : x < 2
      · have h5 : x < 5 := by linarith
        have h6 : x < 6 := by linarith
        simp [h1, h2, h5, h6]
      · by_cases h5 : x < 5
        · have h6 : x < 6 := by linarith
          simp [h1, h2, h5, h6, ht_le]
        · by_cases h6 : x < 6
          · simp [h1, h2, h5, h6]
          · simp [h1, h2, h5, h6]
  obtain ⟨N, hN, X', Y', Z, hX', hY', hZ, hlawX, hlawY, hrel⟩ :=
    h Bool P X Y hXm hYm hXpos hYpos hdom
  have e1 := congrArg (fun μ => μ {(5 : ℝ)}) hlawX
  simp only [Measure.map_apply hX' (measurableSet_singleton _),
    Measure.map_apply hXm (measurableSet_singleton _), hP] at e1
  have hX't : X' true = 5 := by
    by_contra hne
    simp only [Set.mem_preimage, Set.mem_singleton_iff, X] at e1
    by_cases hf : X' false = 5
    · simp [hne, hf] at e1
      exact ht2 e1.symm
    · simp [hne, hf] at e1
      exact ht0 e1.symm
  have e2 := congrArg (fun μ => μ {(2 : ℝ)}) hlawY
  simp only [Measure.map_apply hY' (measurableSet_singleton _),
    Measure.map_apply hYm (measurableSet_singleton _), hP] at e2
  have hY't : Y' true = 2 := by
    by_contra hne
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Y] at e2
    by_cases hf : Y' false = 2
    · simp [hne, hf] at e2
      norm_num at e2
      exact ht2 e2.symm
    · simp [hne, hf] at e2
      norm_num at e2
      exact ht0 e2.symm
  have htN : true ∉ N := by
    intro hmem
    rw [hP] at hN
    simp [hmem] at hN
    exact ht0 hN.1
  obtain ⟨hz, hy⟩ := hrel true htN
  rw [hX't, hY't] at hy
  linarith
end OMAAux_S_mo_289930

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_289930.main) := by exact @OMAAux_S_mo_289930.main_aux
