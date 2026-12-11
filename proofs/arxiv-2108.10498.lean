import OMAStatements.S_arxiv_2108_10498
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2108_10498.main := by
  intro V R _ _ _ valence m n _ _
  funext coeff S
  simp only [Function.comp, OMA.S_arxiv_2108_10498.hollow]
  have key : ∀ (a b : ℕ) (T : Finset V),
      (∑ v, if v ∈ T ∧ valence v = a then
        (∑ w, if w ∈ T.erase v ∧ valence w = b then coeff ((T.erase v).erase w) else 0) else 0)
      = ∑ v, ∑ w, if (v ∈ T ∧ w ∈ T ∧ v ≠ w) ∧ (valence v = a ∧ valence w = b)
          then coeff ((T.erase v).erase w) else 0 := by
    intro a b T
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs with h
    · grind
    · symm
      refine Finset.sum_eq_zero fun w _ => ?_
      grind
  rw [key, key, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.erase_right_comm]
  by_cases hc : (w ∈ S ∧ v ∈ S ∧ w ≠ v) ∧ (valence w = m ∧ valence v = n)
  · grind
  · grind
