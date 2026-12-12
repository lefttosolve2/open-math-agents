import OMAStatements.S_oeis_a376360

-- A gap of twelve is absent from the proposed list. Only the change in
-- count across that gap is needed, so the large prefix is never evaluated.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7e2233e221f062002bbe4773af570aa12a401177/proofs/oeis-a376360.lean (via LTS Wiki)
open OMA.S_oeis_a376360 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a376360.main) := by
  intro h
  let P := fun m => 1 ≤ m ∧ A007961 m % 10 = 3
  have gap : Nat.count P 336403 = Nat.count P 336391 + 1 := by
    rw [show 336403 = 336391 + 12 by rfl, Nat.count_add]
    congr 1
    decide +kernel
  apply (show (12 : ℕ) ∉ ({4,5,6,7,8,9,10,11,13} : Set ℕ) by simp)
  rw [← h]
  refine ⟨Nat.count P 336391 + 1, by omega, ?_⟩
  simp only [a, Nat.add_sub_cancel]
  rw [← gap, Nat.nth_count (by decide +kernel : P 336403),
    Nat.nth_count (by decide +kernel : P 336391)]
