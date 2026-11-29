import OMAStatements.S_mo_454906
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_454906.main := by
  intro Ω m F σ τ hσ hτ
  have hle : MeasurableSet[hσ.measurableSpace] {ω | σ ω ≤ τ ω} :=
    hσ.measurableSet_le_stopping_time hτ
  have heq : MeasurableSet[hσ.measurableSpace] {ω | σ ω = τ ω} :=
    hσ.measurableSet_eq_stopping_time hτ
  have hset : {ω | σ ω < τ ω} =
      {ω | σ ω ≤ τ ω} \ {ω | σ ω = τ ω} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_diff, lt_iff_le_and_ne]
  rw [hset]
  exact hle.diff heq
