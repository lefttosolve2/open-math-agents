import OMAStatements.S_mo_333512
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_333512.main := fun n ι s hcl hdis => by
  have h1 : Set.Countable {i | 0 < MeasureTheory.volume (s i)} :=
    MeasureTheory.Measure.countable_meas_pos_of_disjoint_iUnion
      (fun i => (hcl i).measurableSet) hdis
  refine ⟨h1, fun hunc hc => hunc ?_⟩
  have e : (Set.univ : Set ι) = {i | 0 < MeasureTheory.volume (s i)}
      ∪ {i | MeasureTheory.volume (s i) = 0} := by
    ext i
    constructor
    · intro _
      rcases eq_or_ne (MeasureTheory.volume (s i)) 0 with h | h
      · exact Or.inr h
      · exact Or.inl (pos_iff_ne_zero.mpr h)
    · intro _
      trivial
  rw [e]
  exact h1.union hc
