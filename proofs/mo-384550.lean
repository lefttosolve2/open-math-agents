import OMAStatements.S_mo_384550
import Mathlib

open MeasureTheory in
open scoped ENNReal in
theorem Y_half {E : Type*} [MetricSpace E] [MeasurableSpace E] (μ ν α β : Measure E)
    (a b : ℝ≥0∞) (ha : OMA.S_mo_384550.W1 μ α ≤ a) (hb : OMA.S_mo_384550.W1 ν β ≤ b) :
    OMA.S_mo_384550.W1 μ ν ≤ OMA.S_mo_384550.W1 α β + (a + b) := by
  unfold OMA.S_mo_384550.W1 at ha hb ⊢
  refine iSup_le fun f => ?_
  have h1 := le_trans (le_iSup (fun f : {f : E → ℝ // LipschitzWith 1 f} =>
    ENNReal.ofReal |(∫ x, f.val x ∂μ) - (∫ x, f.val x ∂α)|) f) ha
  have h2 := le_trans (le_iSup (fun f : {f : E → ℝ // LipschitzWith 1 f} =>
    ENNReal.ofReal |(∫ x, f.val x ∂ν) - (∫ x, f.val x ∂β)|) f) hb
  have h3 := le_iSup (fun f : {f : E → ℝ // LipschitzWith 1 f} =>
    ENNReal.ofReal |(∫ x, f.val x ∂α) - (∫ x, f.val x ∂β)|) f
  set A := ∫ x, f.val x ∂μ
  set B := ∫ x, f.val x ∂α
  set C := ∫ x, f.val x ∂β
  set D := ∫ x, f.val x ∂ν
  have tri : |A - D| ≤ |A - B| + |B - C| + |D - C| := by
    have e1 := abs_sub_le A B D
    have e2 := abs_sub_le B C D
    rw [abs_sub_comm D C]
    linarith
  calc ENNReal.ofReal |A - D| ≤ ENNReal.ofReal (|A - B| + |B - C| + |D - C|) :=
        ENNReal.ofReal_le_ofReal tri
    _ = ENNReal.ofReal |A - B| + ENNReal.ofReal |B - C| + ENNReal.ofReal |D - C| := by
        rw [ENNReal.ofReal_add (by positivity) (abs_nonneg _),
          ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    _ ≤ a + (⨆ f : {f : E → ℝ // LipschitzWith 1 f},
          ENNReal.ofReal |(∫ x, f.val x ∂α) - (∫ x, f.val x ∂β)|) + b := by
        gcongr
    _ = _ := by ring

open MeasureTheory in
open scoped ENNReal in
theorem OMA.solution : type_of% @OMA.S_mo_384550.main := by
  intro E Ω _ _ _ _ _ _ P _ μ ν x₀ _ _ n m _ _ X Y _ _ a b
  refine le_trans (measure_mono (fun ω hω => ?_)) (measure_union_le _ _)
  by_contra hc
  simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_lt] at hc
  have k1 := Y_half _ _ _ _ a b hc.1 hc.2
  have k2 := Y_half (OMA.S_mo_384550.empirical (X ω)) (OMA.S_mo_384550.empirical (Y ω))
    μ.toMeasure ν.toMeasure a b
  have s1 : ∀ (μ' ν' : Measure E), OMA.S_mo_384550.W1 μ' ν' = OMA.S_mo_384550.W1 ν' μ' := by
    intro μ' ν'
    unfold OMA.S_mo_384550.W1
    congr 1
    funext f
    rw [abs_sub_comm]
  rw [s1 (OMA.S_mo_384550.empirical (X ω)), s1 (OMA.S_mo_384550.empirical (Y ω))] at k2
  have k2' := k2 hc.1 hc.2
  rcases hω with h | h
  · exact absurd h (not_lt.2 k1)
  · exact absurd h (not_lt.2 k2')
