import OMAStatements.S_oeis_a288523

open OMA.S_oeis_a288523

namespace G288523

-- Blocks A = 01, B = 001, C = 0001.
inductive T | A | B | C
open T

def bk : T → List Bool
  | A => [false, true]
  | B => [false, false, true]
  | C => [false, false, false, true]

def x : List T → List T
  | [] => []
  | A :: s => B :: x s
  | B :: s => C :: x s
  | C :: s => B :: A :: A :: x s

def V (s : List T) := true :: (s.flatMap bk ++ [false, true])

theorem key (s : List T) : rewrite (true :: (s.flatMap bk ++ [false, true])) =
    false :: true :: ((x s).flatMap bk ++ [false, true]) := by
  induction s with
  | nil => simp [x, rewrite]
  | cons t s ih => cases t <;> simp_all [x, bk, rewrite]

-- A word: one or two leading zeros, then V s.
def W : Bool × List T → List Bool
  | (false, s) => false :: V s
  | (true, s) => false :: false :: V s

def N : Bool × List T → Bool × List T
  | (false, s) => (true, x s)
  | (true, s) => (false, A :: A :: x s)

theorem hs (s) : rewrite (W s) = W (N s) := by
  obtain ⟨_ | _, s⟩ := s <;> simp [W, N, V, bk, rewrite, key]

-- The length recurrence holds block by block.
theorem pb (s : List T) : ((x (x (x (x s)))).flatMap bk).length + 2 * (s.flatMap bk).length =
    ((x (x (x s))).flatMap bk).length + ((x (x s)).flatMap bk).length +
      ((x s).flatMap bk).length := by
  induction s with
  | nil => rfl
  | cons t s ih => cases t <;> simp [x, bk] at * <;> omega

theorem E (s) : (W (N (N (N (N s))))).length + 2 * (W s).length =
    (W (N (N (N s)))).length + (W (N (N s))).length + (W (N s)).length := by
  obtain ⟨_ | _, s⟩ := s <;> have := pb s <;> simp [W, N, V, x, bk] at this ⊢ <;> omega

def st : ℕ → Bool × List T
  | 0 => (false, [])
  | n + 1 => N (st n)

theorem ws : ∀ n, word (n + 1) = W (st n)
  | 0 => by simp [word, st, W, V, rewrite]
  | n + 1 => (congrArg rewrite (ws n)).trans (hs _)

set_option maxRecDepth 8192 in
theorem m : ∀ n, ((W (st n)).length : ℤ) = reference (n + 1)
  | 0 | 1 | 2 | 3 => by decide
  | n + 4 => by
    have := E (st n)
    have := m (n + 3)
    have := m (n + 2)
    have := m (n + 1)
    have := m n
    simp only [st] at *
    rw [show reference (n + 4 + 1) = reference (n + 3 + 1) + reference (n + 2 + 1) +
      reference (n + 1 + 1) - 2 * reference (n + 1) from rfl]
    omega

end G288523

theorem OMA.solution : type_of% @OMA.S_oeis_a288523.main := fun
  | 0 => by decide
  | n + 1 => by rw [G288523.ws]; exact G288523.m n
