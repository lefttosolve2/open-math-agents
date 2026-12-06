import OMAReductions.R_oeis_a103783_R1

/-!
# Step `oeis-a103783.R1.H1`

We certify the first `10` primes via `Nat.nth_count` and evaluate `primorial (pr k)` and the
explicit witnesses `n = 1, 1, 2, 1, 1, 2, 2, 3, 6` for `2 ≤ k ≤ 10`, yielding the primes
`5, 29, 419, 2309, 30029, 1021019, 19399379, 669278609, 38818159379`.
-/

namespace A103783R1H1Proof

open OMA.S_oeis_a103783

private def ps : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]

private lemma prime_table :
    ∀ i : Fin 10, Nat.Prime (ps.getD i.val 0) ∧ Nat.count Nat.Prime (ps.getD i.val 0) = i.val := by
  decide

private lemma pr_eq {k : ℕ} (hk1 : 1 ≤ k) (hk10 : k ≤ 10) : pr k = ps.getD (k - 1) 0 := by
  unfold pr
  obtain ⟨hp, hc⟩ := prime_table ⟨k - 1, by omega⟩
  dsimp only at hp hc
  nth_rw 1 [← hc]
  exact Nat.nth_count hp

private lemma prim_3 : primorial 3 = 6 := by decide
private lemma prim_5 : primorial 5 = 30 := by decide
private lemma prim_7 : primorial 7 = 210 := by decide
private lemma prim_11 : primorial 11 = 2310 := by decide
private lemma prim_13 : primorial 13 = 30030 := by decide
private lemma prim_17 : primorial 17 = 510510 := by decide
private lemma prim_19 : primorial 19 = 9699690 := by decide
private lemma prim_23 : primorial 23 = 223092870 := by decide
private lemma prim_29 : primorial 29 = 6469693230 := by decide

end A103783R1H1Proof

set_option maxRecDepth 65536 in
theorem OMA.solution : OMA.R_oeis_a103783_R1.H1 := by
  intro k hlo hhi
  rw [A103783R1H1Proof.pr_eq (by omega) hhi]
  interval_cases k
  · refine ⟨1, by decide, by decide, ?_⟩
    change (primorial 3 * 1 - 1).Prime; rw [A103783R1H1Proof.prim_3]; norm_num
  · refine ⟨1, by decide, by decide, ?_⟩
    change (primorial 5 * 1 - 1).Prime; rw [A103783R1H1Proof.prim_5]; norm_num
  · refine ⟨2, by decide, by decide, ?_⟩
    change (primorial 7 * 2 - 1).Prime; rw [A103783R1H1Proof.prim_7]; norm_num
  · refine ⟨1, by decide, by decide, ?_⟩
    change (primorial 11 * 1 - 1).Prime; rw [A103783R1H1Proof.prim_11]; norm_num
  · refine ⟨1, by decide, by decide, ?_⟩
    change (primorial 13 * 1 - 1).Prime; rw [A103783R1H1Proof.prim_13]; norm_num
  · refine ⟨2, by decide, by decide, ?_⟩
    change (primorial 17 * 2 - 1).Prime; rw [A103783R1H1Proof.prim_17]; norm_num
  · refine ⟨2, by decide, by decide, ?_⟩
    change (primorial 19 * 2 - 1).Prime; rw [A103783R1H1Proof.prim_19]; norm_num
  · refine ⟨3, by decide, by decide, ?_⟩
    change (primorial 23 * 3 - 1).Prime; rw [A103783R1H1Proof.prim_23]; norm_num
  · refine ⟨6, by decide, by decide, ?_⟩
    change (primorial 29 * 6 - 1).Prime; rw [A103783R1H1Proof.prim_29]; norm_num
