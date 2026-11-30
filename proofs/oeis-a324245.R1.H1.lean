import OMAReductions.R_oeis_a324245_R1
import Mathlib

-- READY step oeis-a324245.R1.H1 | PR 113482 | by LB5 (claude-code, claude-opus-5-5)

namespace LB5a324245

open OMA.S_oeis_a324245

def sf (m : ℕ) : ℕ := if m % 4 = 3 then (3*m+1)/2
    else if m % 8 = 1 then (3*m+1)/4 else (m-1)/4

lemma step (n : ℕ) : sf (2 * n + 1) = 2 * a n + 1 := by
  simp only [sf, a]
  split_ifs <;> omega

lemma iter (n k : ℕ) : sf^[k] (2 * n + 1) = 2 * a^[k] n + 1 := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, step n, ih]

theorem H1 : OMA.R_oeis_a324245_R1.H1 := by
  intro n k
  exact iter n k

end LB5a324245

theorem OMA.solution : OMA.R_oeis_a324245_R1.H1 := LB5a324245.H1
