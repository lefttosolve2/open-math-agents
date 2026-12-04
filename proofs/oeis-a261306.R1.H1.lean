import OMAReductions.R_oeis_a261306_R1

-- Recurrence and finite range from OMAStatements.S_oeis_a261306 and
-- OMAReductions.R_oeis_a261306_R1 (Apache-2.0).
open OMA.S_oeis_a261306

-- Between successive exceptional gcd steps, n + a n is constant.
private def segmentSum (n : ℕ) : ℕ :=
  if n ≤ 2 then 2 else if n ≤ 5 then 20 else if n ≤ 16 then 16 else
  if n ≤ 25 then 118 else if n ≤ 36 then 88 else if n ≤ 76 then 76 else
  if n ≤ 111 then 538 else if n ≤ 114 then 478 else if n ≤ 466 then 466 else
  if n ≤ 474 then 3268 else 3258

private def value (n : ℕ) := segmentSum n - n

private def transition (n : ℕ) : Bool :=
  decide (value (n + 1) = Int.natAbs
    ((value n : ℤ) - (Nat.gcd (value n) (6 * n + 5) : ℤ)))

-- Short blocks keep the depth of kernel reduction bounded.
set_option maxHeartbeats 2000000 in
private theorem transitions :
    (List.range 60).all (fun i ↦ (List.range 50).all
      (fun j ↦ transition (50 * i + j + 1))) = true := by decide

private theorem transition_at (n : ℕ) (hn : 1 ≤ n) (ht : n ≤ 3000) :
    transition n = true := by
  have block := List.all_eq_true.mp transitions ((n - 1) / 50)
    (List.mem_range.mpr (by omega))
  have step := List.all_eq_true.mp block ((n - 1) % 50)
    (List.mem_range.mpr (by omega))
  convert step using 1
  congr 1
  omega

private theorem certified (n : ℕ) (hn : 1 ≤ n) :
    n ≤ 3000 → a n = value n := by
  induction n, hn using Nat.le_induction with
  | base => intro _; rfl
  | succ n hn ih =>
    intro ht
    have h := of_decide_eq_true (transition_at n hn (by omega))
    rw [a, if_neg (by omega), ih (by omega)]
    exact h.symm

theorem OMA.solution : OMA.R_oeis_a261306_R1.H1 := by
  intro n hn ht hz
  rw [certified n hn ht] at hz
  simp only [value, segmentSum] at hz
  have cases : n = 2 ∨ n = 16 ∨ n = 76 ∨ n = 466 := by
    split_ifs at hz <;> omega
  rcases cases with rfl | rfl | rfl | rfl <;> norm_num
