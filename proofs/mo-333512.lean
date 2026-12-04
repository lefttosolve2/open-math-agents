import OMAStatements.S_mo_333512
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_333512.main := by
  intro n ι s hc hd
  have h1 : Set.Countable {i | 0 < volume (s i)} :=
    Measure.countable_meas_pos_of_disjoint_iUnion (fun i => (hc i).measurableSet) hd
  refine ⟨h1, fun hu hnull => hu ?_⟩
  have : (Set.univ : Set ι) = {i | 0 < volume (s i)} ∪ {i | volume (s i) = 0} := by
    ext i
    simp only [Set.mem_univ, Set.mem_union, Set.mem_setOf_eq, true_iff]
    rcases eq_or_ne (volume (s i)) 0 with h | h
    · exact Or.inr h
    · exact Or.inl (pos_iff_ne_zero.mpr h)
  rw [this]
  exact h1.union hnull
