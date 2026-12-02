import OMAStatements.S_oeis_a036038
import Mathlib

open OMA.S_oeis_a036038

theorem OMA.a036038_sum : ∀ f n m : ℕ, ∀ l ∈ partsAux f n m, l.sum = n := by
  intro f
  induction f with
  | zero =>
    intro n m l hl
    unfold partsAux at hl
    split_ifs at hl with h
    · simp at hl
      subst hl
      simp [h]
    · simp at hl
  | succ f ih =>
    intro n m l hl
    unfold partsAux at hl
    split_ifs at hl with h
    · simp at hl
      subst hl
      simp [h]
    · simp only [List.mem_flatMap, List.mem_reverse, List.mem_range'_1, List.mem_map] at hl
      obtain ⟨j, hj, l', hl', rfl⟩ := hl
      rw [List.sum_cons, ih (n - j) j l' hl']
      omega

theorem OMA.solution : type_of% @OMA.S_oeis_a036038.main := by
  intro n _ k _ l hl
  have hmem : l ∈ partsAux n n n := by
    have := List.mem_of_getElem? hl
    unfold asParts at this
    exact (List.mem_mergeSort).mp this
  have hsum := OMA.a036038_sum n n n l hmem
  have hT : T n k = n.factorial / (l.map Nat.factorial).prod := by
    unfold T asRow
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, hl]
    rfl
  rw [hT, MvPolynomial.coeff_sum_X_pow_of_fintype]
  set d := Finsupp.equivFunOnFinite.symm (fun i : Fin l.length => l[i])
  have hd : ∀ i, d i = l[i] := fun i => by simp [d]
  have hds : d.sum (fun _ m => m) = n := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [hd]
    rw [← List.sum_ofFn]
    simp only [Fin.getElem_fin]
    rw [List.ofFn_getElem, hsum]
  rw [if_pos hds, Nat.cast_id, Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _)]
  unfold Nat.multinomial
  simp only [hd]
  rw [← List.sum_ofFn, ← List.prod_ofFn]
  simp only [Fin.getElem_fin]
  rw [List.ofFn_getElem, hsum, List.ofFn_getElem_eq_map]
