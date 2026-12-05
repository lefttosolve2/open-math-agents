import OMAStatements.S_mo_110972
import Mathlib

/-!
Choose for each `i` an atomless probability measure `ν i` with `ν i (A i) ≠ 0` and take
`μ = ∑ i, 2⁻¹ ^ (i + 1) • ν i`. It is a probability measure, and a measurable set is `μ`-null
iff it is null for every `ν i`. Atomlessness passes to `μ`, and a `μ`-null measurable set
outside `N` would contain some `A i`, contradicting `ν i (A i) ≠ 0`.
-/

open MeasureTheory Set ENNReal in
theorem OMA.solution : type_of% @OMA.S_mo_110972.main := by
  intro X _ N A _ hcov hex
  choose ν hνP hνA hνpos using hex
  let c : ℕ → ℝ≥0∞ := fun i => (2⁻¹ : ℝ≥0∞) ^ (i + 1)
  have hc0 : ∀ i, c i ≠ 0 := fun i => pow_ne_zero _ (by simp)
  let μ : Measure X := Measure.sum fun i => c i • ν i
  have hμ : ∀ E, MeasurableSet E → μ E = ∑' i, c i * ν i E := by
    intro E hE
    simp only [μ, Measure.sum_apply _ hE, Measure.smul_apply, smul_eq_mul]
  have hzero : ∀ E, MeasurableSet E → (μ E = 0 ↔ ∀ i, ν i E = 0) := by
    intro E hE
    rw [hμ E hE, ENNReal.tsum_eq_zero]
    exact forall_congr' fun i => by rw [mul_eq_zero]; exact or_iff_right (hc0 i)
  have h1 : ∀ i, ν i univ = 1 := fun i => (hνP i).measure_univ
  refine ⟨μ, ⟨?_⟩, ?_, ?_⟩
  · rw [hμ univ MeasurableSet.univ]
    simp only [h1, mul_one, c]
    rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two,
      ENNReal.mul_inv_cancel (by simp) (by simp)]
  · unfold OMA.S_mo_110972.Atomless
    intro E hE hE0
    have hn : ¬ ∀ i, ν i E = 0 := fun h => hE0 ((hzero E hE).mpr h)
    obtain ⟨i, hi⟩ := not_forall.mp hn
    obtain ⟨F, hFE, hF, hF1, hF2⟩ := hνA i E hE hi
    exact ⟨F, hFE, hF, fun h => hF1 ((hzero F hF).mp h i),
      fun h => hF2 ((hzero _ (hE.diff hF)).mp h i)⟩
  · intro E hE h0
    by_contra hN
    obtain ⟨i, hi⟩ := hcov E hE hN
    exact hνpos i (measure_mono_null hi ((hzero E hE).mp h0 i))
