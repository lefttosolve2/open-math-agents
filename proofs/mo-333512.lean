import OMAStatements.S_mo_333512
open OMA.S_mo_333512
open Function
namespace OMAAux_S_mo_333512

theorem main_aux : ∀ (n : ℕ) (ι : Type*) (s : ι → Set (EuclideanSpace ℝ (Fin n))),
    (∀ i, IsClosed (s i)) → Pairwise (Disjoint on s) →
    Set.Countable {i | 0 < MeasureTheory.volume (s i)} ∧
    (¬ Set.Countable (Set.univ : Set ι) → ¬ Set.Countable {i | MeasureTheory.volume (s i) = 0})  := by
  intro n ι s hc hd
  have h1 : Set.Countable {i | 0 < MeasureTheory.volume (s i)} :=
    MeasureTheory.Measure.countable_meas_pos_of_disjoint_iUnion (fun i => (hc i).measurableSet) hd
  refine ⟨h1, fun hu h0 => hu ?_⟩
  refine (h1.union h0).mono (fun i _ => ?_)
  rcases eq_or_ne (MeasureTheory.volume (s i)) 0 with h | h
  · exact Or.inr h
  · exact Or.inl (pos_iff_ne_zero.mpr h)
end OMAAux_S_mo_333512

theorem OMA.solution : type_of% @OMA.S_mo_333512.main := by exact @OMAAux_S_mo_333512.main_aux
