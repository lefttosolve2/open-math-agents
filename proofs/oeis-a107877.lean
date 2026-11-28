import OMAStatements.S_oeis_a107877

namespace TriangleSubpartitions

open OMA.S_oeis_a107877

lemma sumBranchSizes (bound : ℕ) (F : ℕ → List (List ℕ)) :
    ((List.range bound).flatMap F).length = ∑ j ∈ Finset.range bound, (F j).length := by
  induction bound with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih, Finset.sum_range_succ]
    simp

lemma countByDeficit (remaining low high increment : ℕ) (h : low ≤ high) :
    (subparts remaining low high increment).length =
      nested remaining (high + 1 - low) increment := by
  induction remaining generalizing low high increment with
  | zero => rfl
  | succ remaining ih =>
    rw [subparts, sumBranchSizes, nested]
    simp only [List.length_map]
    refine Eq.trans ?_ (Finset.sum_range_reflect
      (fun j => nested remaining (j + 1 + increment) (increment + 1)) (high + 1 - low))
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [ih _ _ _ (by omega)]
    congr 1
    omega

lemma initialTerms : [a 0, a 1, a 2, a 3, a 4, a 5, a 6] =
    [1, 1, 2, 7, 37, 268, 2496] := by
  have h : ∀ n, a n = nested n 1 1 := fun n => countByDeficit n 0 0 1 (by decide)
  simp only [h]
  decide

end TriangleSubpartitions

open OMA.S_oeis_a107877 TriangleSubpartitions in
theorem OMA.solution : type_of% @OMA.S_oeis_a107877.main := by
  intro n
  exact countByDeficit n 0 0 1 (by decide)
