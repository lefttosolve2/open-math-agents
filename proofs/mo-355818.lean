import OMAStatements.S_mo_355818
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_355818.main := by
  intro X _ ι V W J hVJ hJW hV hW hJc hJcl hfr
  classical
  have hJ : LocallyFinite J := hW.subset hJW
  have h3 : ∀ i, {j | (J j ∩ J i).Nonempty}.Finite := by
    intro i
    refine (hW.finite_nonempty_inter_compact (hJc i)).subset ?_
    intro j hj
    obtain ⟨x, hx1, hx2⟩ := hj
    exact ⟨x, hJW j hx1, hx2⟩
  refine ⟨fun x => ?_, hJ, h3, fun i => ?_⟩
  · obtain ⟨i, hi⟩ := hV x; exact ⟨i, hVJ i hi⟩
  · refine ((h3 i).biUnion (t := fun j => if j = i then ∅ else frontier (J i) ∩ frontier (J j)) (fun j hj => ?_)).subset ?_
    · split_ifs with h
      · exact Set.finite_empty
      · exact hfr i j (Ne.symm h)
    · intro x hx
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hx ⊢
      obtain ⟨j, hj, hx1, hx2⟩ := hx
      refine ⟨j, ⟨x, ?_, ?_⟩, ?_⟩
      · exact (hJcl j).frontier_subset hx2
      · exact (hJcl i).frontier_subset hx1
      · rw [if_neg hj]; exact ⟨hx1, hx2⟩
