import OMAReductions.R_oeis_a360587_R1

-- Step oeis-a360587.R1.H1: hypothesis H1 of reduction oeis-a360587.R1
-- Credit: @walterreade

namespace OeisA360587H1

private def prod31 (k : ℕ) : ℕ :=
  ((List.range 31).map (fun i => k + i)).prod

private lemma finset_prod_eq_list_prod (k n : ℕ) :
    (∏ i ∈ Finset.range n, (k + i)) = ((List.range n).map (fun i => k + i)).prod := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, List.range_succ, List.map_append, List.prod_append]
    simp

private def checkAll : Bool :=
  (List.range 40).all (fun i => (Nat.digits 10 (prod31 (i + 1))).contains 2)

private lemma checkAll_ok : checkAll = true := by decide +kernel

end OeisA360587H1

theorem OMA.solution : OMA.R_oeis_a360587_R1.H1 := by
  intro k h1 h40
  have hall := OeisA360587H1.checkAll_ok
  unfold OeisA360587H1.checkAll at hall
  rw [List.all_eq_true] at hall
  have h := hall (k - 1) (List.mem_range.mpr (by omega))
  have hk : k - 1 + 1 = k := by omega
  rw [hk, List.contains_eq_mem] at h
  rw [OeisA360587H1.finset_prod_eq_list_prod]
  exact of_decide_eq_true h
