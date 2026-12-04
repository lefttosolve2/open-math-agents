import OMAStatements.S_mo_475391

open OMA.S_mo_475391

-- At the first unequal row, a larger entry in a permutation would have
-- to appear in the sorted tail, contradicting the order of that tail.
private theorem noLargerPermutation {α : Type*} [LinearOrder α]
    {xs ys : List α} (h : List.Lex (· < ·) xs ys) :
    ys.Perm xs → xs.Pairwise (· ≥ ·) → False := by
  induction h with
  | nil =>
    intro hp _
    simpa using hp.length_eq
  | rel h =>
    intro hp hs
    have hm := hp.mem_iff.mp List.mem_cons_self
    rcases List.mem_cons.mp hm with he | he
    · exact h.ne he.symm
    · exact h.not_ge ((List.pairwise_cons.mp hs).1 _ he)
  | cons _ ih =>
    intro hp hs
    exact ih hp.cons_inv (List.pairwise_cons.mp hs).2

theorem OMA.solution : type_of% @OMA.S_mo_475391.main := by
  intro m n A
  constructor
  · intro ρ σ
    refine le_trans (b := bestForColumns A σ) ?_
      (Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ σ)))
    apply le_of_not_gt
    intro h
    have hs : Antitone (rowWord A σ ∘ descendingRows A σ) :=
      Tuple.monotone_sort (fun i => OrderDual.toDual (rowWord A σ i))
    exact noLargerPermutation h
      ((ρ.ofFn_comp_perm (rowWord A σ)).trans
        ((descendingRows A σ).ofFn_comp_perm (rowWord A σ)).symm)
      hs.sortedGE_ofFn.pairwise
  · obtain ⟨σ, _, he⟩ := Finset.mem_image.mp
      (Finset.max'_mem _ (Finset.univ_nonempty.image (bestForColumns A)))
    exact ⟨descendingRows A σ, σ, he.symm⟩
