import OMAReductions.R_Erdos1002_erdos_1002_R1

/-!
# Step H4 of `Erdos1002.erdos_1002.R1`: measure accounting

For every threshold `c` and every `n`, the volume of `{α ∈ (0,1) : f α n ≤ c}` equals the value on
`Iic c` of the law of `α ↦ f α n` under Lebesgue measure restricted to `(0,1)`, where
`f α n = (1 / log n) * Σ_{k ∈ [1, n]} (1/2 - fract (α k))`. The map `α ↦ f α n` is measurable
(a finite sum of fractional parts of linear maps), so `Measure.map_apply` and
`Measure.restrict_apply` identify the two sides.

Proof by Claude Opus 5.5 (the measurability lemma is the team's G4b, also by Claude Opus 5.5).
-/

open MeasureTheory Set

namespace E1002R1H4

/-- Measurability of `α ↦ f α n` (G4b). -/
theorem measurable_rotationSum (n : ℕ) :
    Measurable (fun α : ℝ =>
      (1 / Real.log n) * ∑ k ∈ Finset.Icc (1 : ℕ) n, (1 / 2 - Int.fract (α * k))) := by
  refine Measurable.const_mul ?_ _
  refine Finset.measurable_sum _ (fun k _ => ?_)
  exact measurable_const.sub (measurable_id.mul_const _).fract

/-- For a measurable `Y`, the volume of `{α ∈ (0,1) : Y α ≤ c}` is the value on `Iic c` of the
law of `Y` under Lebesgue measure restricted to `(0,1)`. -/
theorem volume_eq_map_Iic (Y : ℝ → ℝ) (hY : Measurable Y) (c : ℝ) :
    (volume {α : ℝ | α ∈ Ioo (0 : ℝ) 1 ∧ Y α ≤ c}).toReal =
      (((volume.restrict (Ioo (0 : ℝ) 1)).map Y) (Iic c)).toReal := by
  rw [Measure.map_apply hY measurableSet_Iic, Measure.restrict_apply (hY measurableSet_Iic)]
  congr 2
  ext α
  simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_ofPred_eq, and_comm]

end E1002R1H4

/-- Step H4 of `Erdos1002.erdos_1002.R1`. -/
theorem OMA.solution : OMA.R_Erdos1002_erdos_1002_R1.H4 := by
  unfold OMA.R_Erdos1002_erdos_1002_R1.H4
  intro f c n
  exact E1002R1H4.volume_eq_map_Iic (fun α => f α n) (E1002R1H4.measurable_rotationSum n) c
