import OMAStatements.S_oeis_a288633

open OMA.S_oeis_a288633

namespace FS2A288633

-- Blocks P = 100, Q = 10, R = 1; the mapping acts on blocks as P -> P R Q, Q -> P, R -> Q.
inductive Tok | P | Q | R

open Tok

def flat : List Tok → List Bool
  | [] => []
  | P :: ts => true :: false :: false :: flat ts
  | Q :: ts => true :: false :: flat ts
  | R :: ts => true :: flat ts

def mu : List Tok → List Tok
  | [] => []
  | P :: ts => P :: R :: Q :: mu ts
  | Q :: ts => P :: mu ts
  | R :: ts => Q :: mu ts

theorem key (ts : List Tok) :
    step (flat ts) = flat (mu ts) ∧ step (false :: flat ts) = false :: flat (mu ts) := by
  induction ts with
  | nil => exact ⟨rfl, rfl⟩
  | cons t ts ih => cases t <;> simp [flat, mu, step, ih]

-- The length recurrence holds block by block.
theorem len (ts : List Tok) : ((flat (mu (mu (mu (mu ts))))).length : ℤ) =
    2 * (flat (mu (mu (mu ts)))).length - (flat ts).length := by
  induction ts with
  | nil => rfl
  | cons t ts ih => cases t <;> simp [flat, mu] <;> omega

theorem wf : ∀ n, ∃ ts, w (n + 1) = false :: flat ts
  | 0 => ⟨[R, Q], rfl⟩
  | n + 1 => let ⟨ts, h⟩ := wf n; ⟨mu ts, by rw [← (key _).2, ← h]; rfl⟩

theorem m : ∀ n, ((w n).length : ℤ) = A288465 n
  | 0 | 1 | 2 | 3 | 4 => by decide
  | n + 5 => by
    obtain ⟨ts, h⟩ := wf n
    have h4 : w (n + 4) = false :: flat (mu (mu (mu ts))) := by
      rw [← (key _).2, ← (key _).2, ← (key _).2, ← h]; rfl
    have h5 : w (n + 5) = false :: flat (mu (mu (mu (mu ts)))) := by
      rw [← (key _).2, ← h4]; rfl
    have := len ts
    have a := m (n + 4)
    have b := m (n + 1)
    rw [h4] at a
    rw [h] at b
    rw [h5, show A288465 (n + 5) = 2 * A288465 (n + 4) - A288465 (n + 1) from rfl]
    simp at a b ⊢
    omega

end FS2A288633

theorem OMA.solution : type_of% @OMA.S_oeis_a288633.main := FS2A288633.m
