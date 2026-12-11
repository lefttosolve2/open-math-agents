import OMAStatements.S_oeis_a288466

open OMA.S_oeis_a288466

namespace G288466

-- Blocks P = 01, Q = 001, R = 0001; tails a, b, c are the words (empty), 0, 00.
inductive B | P | Q | R
inductive T | a | b | c
open B T

def fl : List B → List Bool
  | [] => []
  | P :: s => false :: true :: fl s
  | Q :: s => false :: false :: true :: fl s
  | R :: s => false :: false :: false :: true :: fl s

def sg : List B → List B
  | [] => []
  | P :: s => R :: sg s
  | Q :: s => Q :: P :: P :: sg s
  | R :: s => Q :: P :: Q :: sg s

def z : T → List Bool
  | a => []
  | b => [false]
  | c => [false, false]

def e : T → List B
  | c => [Q, P]
  | _ => []

def nt : T → T
  | a => b
  | b => c
  | c => a

-- A word: a head block, the other blocks, a tail.
def W (x : B × List B × T) := fl (x.1 :: x.2.1) ++ z x.2.2

def N : B × List B × T → B × List B × T
  | (P, s, t) => (Q, sg s ++ e t, nt t)
  | (Q, s, t) => (P, P :: P :: sg s ++ e t, nt t)
  | (R, s, t) => (P, P :: Q :: sg s ++ e t, nt t)

theorem app (x y : List B) : fl (x ++ y) = fl x ++ fl y ∧ sg (x ++ y) = sg x ++ sg y := by
  induction x with
  | nil => exact ⟨rfl, rfl⟩
  | cons h x ih => cases h <;> simp [fl, sg, ih]

-- The last 0 of each block image is carried into the next block.
theorem key (s : List B) (t : T) :
    false :: step (fl s ++ z t) = fl (sg s ++ e t) ++ z (nt t) := by
  induction s with
  | nil => cases t <;> rfl
  | cons h s ih => cases h <;> simp [fl, sg, step, ih]

theorem hs (x) : step (W x) = W (N x) := by
  obtain ⟨h, s, t⟩ := x
  cases h <;> simp [W, N, fl, step, key]

-- The length recurrence holds block by block.
theorem pb (s : List B) : (fl (sg (sg (sg (sg s))))).length + 3 * (fl s).length =
    2 * (fl (sg (sg (sg s)))).length + 2 * (fl (sg s)).length := by
  induction s with
  | nil => rfl
  | cons h s ih => cases h <;> simp [fl, sg] <;> omega

theorem E (x) : (W (N (N (N (N x))))).length + 3 * (W x).length =
    2 * (W (N (N (N x)))).length + 2 * (W (N x)).length := by
  obtain ⟨h, s, t⟩ := x
  have := pb s
  cases h <;> cases t <;> simp [W, N, fl, sg, e, nt, z, app] <;> omega

def st : ℕ → B × List B × T
  | 0 => (P, [P], a)
  | n + 1 => N (st n)

theorem ws : ∀ n, w (n + 1) = W (st n)
  | 0 => rfl
  | n + 1 => (congrArg step (ws n)).trans (hs _)

theorem m : ∀ n, ((W (st n)).length : ℤ) = A288260 (n + 1)
  | 0 | 1 | 2 | 3 => by decide
  | n + 4 => by
    have := E (st n)
    have := m (n + 3)
    have := m (n + 1)
    have := m n
    simp only [st] at *
    rw [show A288260 (n + 4 + 1) =
      2 * A288260 (n + 3 + 1) + 2 * A288260 (n + 1 + 1) - 3 * A288260 (n + 1) from rfl]
    omega

end G288466

theorem OMA.solution : type_of% @OMA.S_oeis_a288466.main := fun
  | 0 => by decide
  | n + 1 => by rw [G288466.ws]; exact G288466.m n
