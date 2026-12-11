import OMAStatements.S_mo_490637

open OMA.S_mo_490637

private lemma sum_Icc_one (m : ℕ) (f : ℕ → ℚ) :
    (∑ k ∈ Finset.Icc 1 m, f k) = ∑ i ∈ Finset.range m, f (i + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (show 1 ≤ m + 1 by omega), ih,
      Finset.sum_range_succ]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mo_490637.main := by
  intro n hn
  have h1 : 7 ≤ n := (Finset.mem_Icc.mp hn).1
  have h2 : n ≤ 150 := (Finset.mem_Icc.mp hn).2
  interval_cases n <;>
    simp only [E, w, sum_Icc_one, Finset.sum_range_succ] <;>
    norm_num [Nat.choose]
