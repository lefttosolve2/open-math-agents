import OMAStatements.S_oeis_a287530

open OMA.S_oeis_a287530

namespace G

-- Blocks, each starting with 1; H is the pair 100000 1000100101001 (D C, which always occur together).
inductive K | A | B | E | F | G | H
open K

def flU : K → List Bool
  | A => [true, false, false, false]
  | B => [true, false, false, false, true, false, false, true]
  | E => [true, false, false, false, false, false, true]
  | F => [true, false, false, false, false, false, true, false, true, false, false, true]
  | G => [true, false, false, false, false, false, true, false, false, true, false, true, false,
      false, true]
  | H => [true, false, false, false, false, false, true, false, false, false, true, false, false,
      true, false, true, false, false, true]

def fl : List K → List Bool
  | [] => []
  | x :: s => flU x ++ fl s

def mu : List K → List K
  | [] => []
  | A :: s => E :: mu s
  | B :: s => F :: mu s
  | E :: s => A :: B :: mu s
  | F :: s => A :: G :: mu s
  | G :: s => A :: H :: mu s
  | H :: s => A :: E :: H :: mu s

def T : List Bool := [true, false, false, false]

-- A cut just before a 1 is respected by the mapping.
theorem sa : ∀ l r, step (l ++ true :: r) = step l ++ step (true :: r)
  | [], _ | [false], _ | [true], _ => rfl
  | false :: false :: l, r => congrArg (true :: false :: false :: false :: ·) (sa l r)
  | true :: false :: l, r => congrArg (false :: false :: true :: ·) (sa l r)
  | false :: true :: l, r => congrArg (false :: ·) (sa (true :: l) r)
  | true :: true :: l, r => congrArg (true :: ·) (sa (true :: l) r)

theorem ht : ∀ s, ∃ r, fl s ++ T = true :: r
  | [] => ⟨_, rfl⟩
  | x :: _ => by cases x <;> exact ⟨_, rfl⟩

-- Each block image donates its leading 001 to the block before.
theorem key : ∀ s, step (fl s ++ T) = false :: false :: true :: (fl (mu s) ++ T)
  | [] => rfl
  | x :: s => by
    obtain ⟨r, h⟩ := ht s
    simp only [fl, List.append_assoc]
    rw [h, sa, ← h, key s]
    cases x <;> rfl

def W : Bool × List K → List Bool
  | (true, s) => fl s ++ T
  | (false, s) => false :: false :: true :: (fl s ++ T)

def N : Bool × List K → Bool × List K
  | (true, s) => (false, mu s)
  | (false, s) => (true, B :: mu s)

theorem hs : ∀ x, step (W x) = W (N x)
  | (true, s) => key s
  | (false, s) => by
    obtain ⟨r, h⟩ := ht s
    have := key s
    rw [h] at this
    show step (false :: false :: true :: (fl s ++ T)) = _
    rw [h]
    exact congrArg (true :: false :: false :: false :: true :: ·) this

def R (f : ℕ → ℤ) : Prop := f 5 = f 4 + f 3 - f 2 + f 1 + f 0

-- The length recurrence holds block by block.
set_option maxRecDepth 100000 in
theorem pb (s : List K) : R fun k => ((fl (mu^[k] s)).length : ℤ) := by
  induction s with
  | nil => simp [R, fl, mu]
  | cons x s ih => cases x <;> simp [R, fl, flU, mu, add_assoc] at * <;> omega

set_option maxRecDepth 100000 in
theorem E (x) : R fun k => ((W (N^[k] x)).length : ℤ) := by
  obtain ⟨b, s⟩ := x
  have := pb s
  cases b <;> simp [R, W, N, T, fl, flU, mu, add_assoc] at * <;> omega

def st : ℕ → Bool × List K
  | 0 => (true, [])
  | n + 1 => N (st n)

theorem sk (n k) : st (n + k) = N^[k] (st n) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ← ih]; rfl

theorem ws : ∀ n, w (n + 1) = W (st n)
  | 0 => rfl
  | n + 1 => (congrArg step (ws n)).trans (hs _)

theorem ra (n) : R fun k => A287525 (n + k + 1) := rfl

theorem m : ∀ n, ((W (st n)).length : ℤ) = A287525 (n + 1)
  | 0 | 1 | 2 | 3 | 4 => by decide +kernel
  | n + 5 => by
    have := E (st n)
    have := ra n
    have := m n
    have := m (n + 1)
    have := m (n + 2)
    have := m (n + 3)
    have := m (n + 4)
    simp only [R, ← sk, Nat.add_zero] at *
    omega

end G

theorem OMA.solution : type_of% @OMA.S_oeis_a287530.main := fun
  | 0 => by decide
  | n + 1 => by rw [G.ws]; exact G.m n
