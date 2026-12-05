import OMAStatements.S_mo_333512
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_333512.main := by
  intro n ι s hc hd
  have hp := Measure.countable_meas_pos_of_disjoint_iUnion (μ := volume) (fun i => (hc i).measurableSet) hd
  refine ⟨hp, ?_⟩
  intro hu hz
  apply hu
  apply Set.Countable.mono _ (hp.union hz)
  intro i _
  by_cases h : volume (s i) = 0
  · exact Or.inr h
  · exact Or.inl (lt_of_le_of_ne bot_le (Ne.symm h))
