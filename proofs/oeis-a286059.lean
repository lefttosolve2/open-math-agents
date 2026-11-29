import OMAStatements.S_oeis_a286059

-- Problem: A286059: Fixed point of the mapping 00->001, 1->011, starting with 00.
-- Upstream: formal-conjectures statements/oeis-a286059.lean:0 (declaration OMA.S_oeis_a286059.main)
-- Original Lean proof: @agchua (PR #28356).
-- The length recurrence holds for a list of blocks. Strong induction then applies it to each word.

namespace FS5A286059

open OMA.S_oeis_a286059

inductive Tok
  | A
  | B
  | C

/-- Blocks to letters: A is 00, B is 1, C is 01. -/
def flat : List Tok → List Bool
  | [] => []
  | Tok.A :: ts => false :: false :: flat ts
  | Tok.B :: ts => true :: flat ts
  | Tok.C :: ts => false :: true :: flat ts

/-- The mapping on blocks: A -> A B, B -> C B, C -> A B B. -/
def mu : List Tok → List Tok
  | [] => []
  | Tok.A :: ts => Tok.A :: Tok.B :: mu ts
  | Tok.B :: ts => Tok.C :: Tok.B :: mu ts
  | Tok.C :: ts => Tok.A :: Tok.B :: Tok.B :: mu ts

open Tok

theorem key (ts : List Tok) : step (flat ts) = flat (mu ts) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => cases t <;> simp only [flat, mu, step, ih]

theorem w_flat (n : ℕ) : ∃ ts, w n = flat ts := by
  induction n with
  | zero => exact ⟨[A], rfl⟩
  | succ n ih =>
    obtain ⟨ts, h⟩ := ih
    exact ⟨mu ts, by simpa only [w, h] using key ts⟩

theorem len_blocks (ts : List Tok) :
    ((flat (mu (mu (mu ts)))).length : ℤ) = 2 * ((flat (mu (mu ts))).length : ℤ) +
      ((flat (mu ts)).length : ℤ) - ((flat ts).length : ℤ) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => cases t <;> simp [flat, mu] <;> omega

end FS5A286059

open OMA.S_oeis_a286059 FS5A286059 in
theorem OMA.solution : type_of% @OMA.S_oeis_a286059.main := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 | 1 | 2 => decide
    | n + 3 =>
      obtain ⟨ts, ht⟩ := w_flat n
      rw [A286062, ← ih (n + 2) (by omega), ← ih (n + 1) (by omega), ← ih n (by omega)]
      simpa only [w, ht, key] using len_blocks ts
