import OMAStatements.S_oeis_a288752

-- Proof idea (from the first proof): for n >= 1, w n is flat ts followed by a final 0, where ts is a
-- word in the blocks P = 001, Q = 01, R = 1, and step acts on blocks as P -> Q R P, Q -> P, R -> Q.
-- The length recurrence L(n+4) = 2 L(n+3) - L(n) then holds block by block.

open OMA.S_oeis_a288752

namespace FS2A288752

inductive Tok | P | Q | R

open Tok

def flat : List Tok → List Bool
  | [] => []
  | P :: ts => false :: false :: true :: flat ts
  | Q :: ts => false :: true :: flat ts
  | R :: ts => true :: flat ts

def mu : List Tok → List Tok
  | [] => []
  | P :: ts => Q :: R :: P :: mu ts
  | Q :: ts => P :: mu ts
  | R :: ts => Q :: mu ts

theorem key (ts : List Tok) : step (flat ts ++ [false]) = flat (mu ts) ++ [false] := by
  induction ts with
  | nil => rfl
  | cons t ts ih => cases t <;> simp [flat, mu, step, ih]

theorem len (ts : List Tok) : ((flat (mu (mu (mu (mu ts))))).length : ℤ) =
    2 * (flat (mu (mu (mu ts)))).length - (flat ts).length := by
  induction ts with
  | nil => rfl
  | cons t ts ih => cases t <;> simp [flat, mu] <;> omega

theorem wf : ∀ n, ∃ ts, w (n + 1) = flat ts ++ [false]
  | 0 => ⟨[Q, R], rfl⟩
  | n + 1 => let ⟨ts, h⟩ := wf n; ⟨mu ts, by rw [← key, ← h]; rfl⟩

theorem m : ∀ n, ((w n).length : ℤ) = A288465 n
  | 0 | 1 | 2 | 3 | 4 => by decide
  | n + 5 => by
    obtain ⟨ts, h⟩ := wf n
    have h4 : w (n + 4) = flat (mu (mu (mu ts))) ++ [false] := by
      rw [← key, ← key, ← key, ← h]; rfl
    have h5 : w (n + 5) = flat (mu (mu (mu (mu ts)))) ++ [false] := by
      rw [← key, ← h4]; rfl
    have := len ts
    have a := m (n + 4)
    have b := m (n + 1)
    rw [h4] at a
    rw [h] at b
    rw [h5, show A288465 (n + 5) = 2 * A288465 (n + 4) - A288465 (n + 1) from rfl]
    simp at a b ⊢
    omega

end FS2A288752

theorem OMA.solution : type_of% @OMA.S_oeis_a288752.main := FS2A288752.m
