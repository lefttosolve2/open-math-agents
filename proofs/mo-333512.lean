import OMAStatements.S_mo_333512
import Mathlib

open Function
open OMA.S_mo_333512


theorem OMA.solution : type_of% @OMA.S_mo_333512.main := by
  intro n ι s hc hd
  have h1 := MeasureTheory.Measure.countable_meas_pos_of_disjoint_iUnion (μ := MeasureTheory.volume)
    (fun i => (hc i).measurableSet) hd
  refine ⟨h1, fun hu hz => hu ?_⟩
  have e : (Set.univ : Set ι) = {i | 0 < MeasureTheory.volume (s i)} ∪ {i | MeasureTheory.volume (s i) = 0} := by
    ext i
    simp only [Set.mem_univ, Set.mem_union, Set.mem_setOf_eq, true_iff]
    rcases eq_or_ne (MeasureTheory.volume (s i)) 0 with h | h
    · exact Or.inr h
    · exact Or.inl (pos_iff_ne_zero.mpr h)
  rw [e]; exact h1.union hz
