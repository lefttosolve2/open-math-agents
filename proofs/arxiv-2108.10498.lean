import OMAStatements.S_arxiv_2108_10498
import Mathlib

/-!
Both composites are the double sum over pairs `(v, w)` of distinct elements of `S`, one of
valence `m` and one of valence `n`, of the coefficient of `S` with `v` and `w` erased. Exchange
the two summations and use that erasing commutes.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2108_10498.main := by
  intro V R _ _ _ valence m n _ _
  have key : ∀ (a b : ℕ) (coeff : Finset V → R) (S : Finset V),
      OMA.S_arxiv_2108_10498.hollow valence a (OMA.S_arxiv_2108_10498.hollow valence b coeff) S
        = ∑ v, ∑ w, if (v ∈ S ∧ valence v = a) ∧ (w ∈ S.erase v ∧ valence w = b)
            then coeff ((S.erase v).erase w) else 0 := by
    intro a b coeff S
    show (∑ v, if v ∈ S ∧ valence v = a
        then (∑ w, if w ∈ S.erase v ∧ valence w = b then coeff ((S.erase v).erase w) else 0)
        else 0) = _
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h : v ∈ S ∧ valence v = a
    · rw [if_pos h]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases h2 : w ∈ S.erase v ∧ valence w = b
      · rw [if_pos h2, if_pos ⟨h, h2⟩]
      · rw [if_neg h2, if_neg (fun hh => h2 hh.2)]
    · rw [if_neg h]
      symm
      refine Finset.sum_eq_zero fun w _ => ?_
      rw [if_neg (fun hh => h hh.1)]
  funext coeff S
  show OMA.S_arxiv_2108_10498.hollow valence m (OMA.S_arxiv_2108_10498.hollow valence n coeff) S
    = OMA.S_arxiv_2108_10498.hollow valence n (OMA.S_arxiv_2108_10498.hollow valence m coeff) S
  rw [key, key, Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.erase_right_comm]
  refine if_congr ?_ rfl rfl
  simp only [Finset.mem_erase]
  constructor
  · rintro ⟨⟨hv, hvm⟩, ⟨hwv, hw⟩, hwn⟩
    exact ⟨⟨hw, hwn⟩, ⟨Ne.symm hwv, hv⟩, hvm⟩
  · rintro ⟨⟨hw, hwn⟩, ⟨hvw, hv⟩, hvm⟩
    exact ⟨⟨hv, hvm⟩, ⟨Ne.symm hvw, hw⟩, hwn⟩
