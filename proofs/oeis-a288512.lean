import OMAStatements.S_oeis_a288512

open OMA.S_oeis_a288512

namespace G

-- Runs P = 10, Q = 100, R = 1000; the word is 0 or 000, runs, then 1s.
inductive B | P | Q | R
-- Ten phases of the last runs before the final 1s.
inductive Ph | a | b | c | d | e | f | g | h | i | j
open B Ph

def fl : List B → List Bool
  | [] => []
  | P :: s => true :: false :: fl s
  | Q :: s => true :: false :: false :: fl s
  | R :: s => true :: false :: false :: false :: fl s

def mu : List B → List B
  | [] => []
  | P :: s => Q :: mu s
  | Q :: s => R :: mu s
  | R :: s => P :: P :: Q :: mu s

-- next phase, head 000?, last runs, runs moved into the body, new final 1s
def D : Ph → Ph × Bool × List B × List B × ℕ
  | a => (b, true, [Q, R], [], 1)
  | b => (c, false, [R, P, P], [P], 1)
  | c => (d, true, [P, Q, Q], [], 0)
  | d => (e, false, [Q, R, P], [R], 1)
  | e => (f, true, [P, P, Q], [], 0)
  | f => (g, false, [Q, Q, P], [], 1)
  | g => (h, true, [R, R], [P, P], 1)
  | h => (i, false, [Q, P, P], [], 1)
  | i => (j, true, [R, Q], [P], 0)
  | j => (a, false, [P, Q, P], [], 1)

def W : Ph × List B × ℕ → List Bool
  | (p, s, m) => (bif (D p).2.1 then [false, false, false] else [false]) ++
    (fl (s ++ (D p).2.2.1) ++ true :: List.replicate m true)

def N : Ph × List B × ℕ → Ph × List B × ℕ
  | (p, s, m) => ((D p).1, (bif (D p).2.1 then [P, R] else []) ++ (mu s ++ (D p).2.2.2.1),
    m + (D p).2.2.2.2)

-- A cut just before a 1 is respected by the mapping.
theorem sa : ∀ A r, step (A ++ true :: r) = step A ++ step (true :: r)
  | [], _ | [false], _ | [true], _ => rfl
  | false :: false :: A, r => congrArg (false :: true :: false :: true :: ·) (sa A r)
  | true :: false :: A, r => congrArg (false :: false :: true :: ·) (sa A r)
  | false :: true :: A, r => congrArg (false :: ·) (sa (true :: A) r)
  | true :: true :: A, r => congrArg (true :: ·) (sa (true :: A) r)

theorem so : ∀ m, step (true :: List.replicate m true) = true :: List.replicate m true
  | 0 => rfl
  | m + 1 => congrArg (true :: ·) (so m)

theorem z1 (s r) : step (false :: (fl s ++ true :: r)) = false :: step (fl s ++ true :: r) := by
  rcases s with _ | ⟨_ | _ | _, _⟩ <;> rfl

-- Each run image starts with 00, carried to the run before.
theorem key (s p m) : step (fl (s ++ (D p).2.2.1) ++ true :: List.replicate m true) =
    false :: false :: (fl (mu s ++ ((D p).2.2.2.1 ++ (D (D p).1).2.2.1)) ++
      true :: List.replicate (m + (D p).2.2.2.2) true) := by
  induction s with
  | nil => rw [List.nil_append, sa, so]; cases p <;> rfl
  | cons x s ih => cases x <;> simp [fl, mu, step, z1, ih]

theorem hs (x) : step (W x) = W (N x) := by
  obtain ⟨p, s, m⟩ := x
  have := key s p m
  have hp : (D (D p).1).2.1 = !(D p).2.1 := by cases p <;> rfl
  simp only [W, N, hp]
  cases (D p).2.1 <;> simp [fl, step, z1, this]

theorem app (x y : List B) : fl (x ++ y) = fl x ++ fl y ∧ mu (x ++ y) = mu x ++ mu y := by
  induction x with
  | nil => exact ⟨rfl, rfl⟩
  | cons h x ih => cases h <;> simp [fl, mu, ih]

def R (f : ℕ → ℤ) : Prop := f 13 = 2 * f 12 - f 11 + 2 * f 10 - 4 * f 9 + 4 * f 8 - 4 * f 7 +
  4 * f 6 - 4 * f 5 + 4 * f 4 - 3 * f 3 + 2 * f 2 - 3 * f 1 + 2 * f 0

-- The length recurrence holds block by block (it is a multiple of t^3 - t - 2).
set_option maxRecDepth 100000 in
theorem pb (s : List B) : R fun k => ((fl (mu^[k] s)).length : ℤ) := by
  induction s with
  | nil => simp [R, fl, mu]
  | cons x s ih => cases x <;> simp [R, fl, mu, add_assoc] at * <;> omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem E (x) : R fun k => ((W (N^[k] x)).length : ℤ) := by
  obtain ⟨p, s, m⟩ := x
  have := pb s
  cases p <;> simp [R, W, N, D, app, fl, mu, add_assoc] at * <;> omega

def st : ℕ → Ph × List B × ℕ
  | 0 => (e, [Q], 3)
  | n + 1 => N (st n)

theorem sk (n k) : st (n + k) = N^[k] (st n) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ← ih]; rfl

theorem ws : ∀ n, w (n + 6) = W (st n)
  | 0 => rfl
  | n + 1 => (congrArg step (ws n)).trans (hs _)

theorem ra (n) : R fun k => A288511 (n + k + 6) := rfl

theorem m : ∀ n, ((W (st n)).length : ℤ) = A288511 (n + 6)
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => by decide +kernel
  | n + 13 => by
    have := E (st n)
    have := ra n
    have := m n
    have := m (n + 1)
    have := m (n + 2)
    have := m (n + 3)
    have := m (n + 4)
    have := m (n + 5)
    have := m (n + 6)
    have := m (n + 7)
    have := m (n + 8)
    have := m (n + 9)
    have := m (n + 10)
    have := m (n + 11)
    have := m (n + 12)
    simp only [R, ← sk, Nat.add_zero] at *
    omega

end G

theorem OMA.solution : type_of% @OMA.S_oeis_a288512.main := fun
  | 0 | 1 | 2 | 3 | 4 | 5 => by decide
  | n + 6 => by rw [G.ws]; exact G.m n
