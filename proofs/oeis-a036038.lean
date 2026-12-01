import OMAStatements.S_oeis_a036038
import Mathlib

open OMA.S_oeis_a036038

private theorem auxsum (f n m : ℕ) (l : List ℕ) (h : l ∈ partsAux f n m) : l.sum = n := by
  induction f generalizing n m l with
  | zero =>
    by_cases hn : n = 0 <;> simp_all [partsAux]
  | succ f ih =>
    by_cases hn : n = 0
    · simp_all [partsAux]
    · simp only [partsAux, if_neg hn, List.mem_flatMap, List.mem_reverse, List.mem_map] at h
      obtain ⟨j, hj, t, ht, rfl⟩ := h
      have hs := ih (n-j) j t ht
      simp [List.mem_range'] at hj
      simp only [List.sum_cons]
      omega

theorem OMA.solution : type_of% @OMA.S_oeis_a036038.main := by
  intro n hn k hk l h
  have hm := List.mem_of_getElem? h
  have hs := auxsum n n n l (List.mem_mergeSort.mp hm)
  let d := Finsupp.equivFunOnFinite.symm (fun i : Fin l.length => l[i])
  have hl : List.ofFn (fun i => d i) = l := List.ofFn_getElem
  have hsum : ∑ i, d i = n := by
    rw [← List.sum_ofFn, hl, hs]
  have hp : ∏ i, (d i).factorial = (l.map Nat.factorial).prod := by
    rw [← List.prod_ofFn]
    change (List.ofFn (Nat.factorial ∘ (fun i => d i))).prod = _
    rw [← List.map_ofFn, hl]
  change (asRow n).getD (k-1) 0 = MvPolynomial.coeff d _
  rw [MvPolynomial.coeff_sum_X_pow_of_fintype, Finsupp.sum_fintype _ _ (by simp), hsum, if_pos rfl,
    Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _)]
  simp [Nat.multinomial, hsum, hp, asRow, List.getD_eq_getElem?_getD, List.getElem?_map, h]
