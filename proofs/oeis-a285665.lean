import OMAStatements.S_oeis_a285665

open OMA.S_oeis_a285665

namespace G285665

inductive G | a | b | c
inductive E | e | f | g | i | j | k
inductive T | h | p (x : G) | q (x : E)
open G E T

def z (n : ℕ) := List.replicate n false

def o (n : ℕ) := z n ++ [true]

-- A gap p is zeros followed by one; an edge q also carries the final zeros.
def bits : T → List Bool
  | h => []
  | p a => o 2
  | p b => o 5
  | p c => o 6
  | q e => o 5 ++ z 1
  | q f => o 2 ++ z 5
  | q g => o 5 ++ o 2 ++ z 1
  | q i => o 6 ++ z 4
  | q j => o 5 ++ o 2
  | q k => o 6 ++ z 3

def mo : T → List T
  | h => [h, p a]
  | p a => [p b]
  | p b => [p a, p c]
  | p c => [p a, p a, p b]
  | q e => [q f]
  | q f => [q g]
  | q g => [p a, q i]
  | q i => [p a, p a, q j]
  | q j => [p a, q k]
  | q k => [p a, p a, q e]

def x (s : List T) := s.flatMap mo

def y (s : List T) := s.flatMap bits

inductive Bd : List T → Prop
  | l (r) : Bd [q r]
  | c (r) {s} : Bd s → Bd (p r :: s)

theorem cl {s} (hs : Bd s) : Bd (x s) := by
  induction hs with
  | l r => cases r <;> repeat constructor
  | c r _ ih => cases r <;> repeat first | exact ih | constructor

-- Moving 001 across every gap turns one rewrite pass into the substitution.
theorem cm {s} (hs : Bd s) : rewrite (y s) = o 2 ++ y (x s) := by
  induction hs with
  | l r => cases r <;> rfl
  | @c r t _ ih =>
    have hb (v : List Bool) : rewrite (bits (p r) ++ v) = rewrite (bits (p r)) ++ rewrite v := by
      cases r <;> rfl
    change rewrite (bits (p r) ++ y t) = _
    rw [hb, ih]
    cases r <;> rfl

-- The length recurrence holds tile by tile.
set_option maxRecDepth 8192 in
theorem rc (s : List T) : (y (x (x (x (x (x (x (x (x s))))))))).length +
    (y (x (x (x (x (x s)))))).length + (y (x (x (x (x s))))).length + 2 * (y (x s)).length =
    (y (x (x (x (x (x (x (x s)))))))).length + 2 * (y (x (x (x (x (x (x s))))))).length +
    2 * (y (x (x (x s)))).length := by
  induction s with
  | nil => rfl
  | cons t s ih =>
    have : (y (x (x (x (x (x (x (x (x [t]))))))))).length +
        (y (x (x (x (x (x [t])))))).length + (y (x (x (x (x [t]))))).length + 2 * (y (x [t])).length =
        (y (x (x (x (x (x (x (x [t])))))))).length + 2 * (y (x (x (x (x (x (x [t]))))))).length +
        2 * (y (x (x (x [t])))).length := by
      cases t with
      | h => decide
      | p r => cases r <;> decide
      | q r => cases r <;> decide
    rw [← List.singleton_append]
    simp only [x, y, List.flatMap_append, List.length_append] at *
    omega

def bo : ℕ → List T
  | 0 => [p a, q e]
  | n + 1 => p a :: x (bo n)

theorem bd : ∀ n, Bd (bo n)
  | 0 => by repeat constructor
  | n + 1 => .c _ (cl (bd n))

theorem wd : ∀ n, word (n + 3) = y (bo n)
  | 0 => rfl
  | n + 1 => (congrArg rewrite (wd n)).trans (cm (bd n))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem m : ∀ n, ((y (bo n)).length : ℤ) = reference (n + 3)
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => by decide
  | n + 8 => by
    have : (y (bo (n + 8))).length + (y (bo (n + 5))).length + (y (bo (n + 4))).length +
      2 * (y (bo (n + 1))).length = (y (bo (n + 7))).length + 2 * (y (bo (n + 6))).length +
      2 * (y (bo (n + 3))).length := rc (h :: bo n)
    have := m (n + 7)
    have := m (n + 6)
    have := m (n + 5)
    have := m (n + 4)
    have := m (n + 3)
    have := m (n + 1)
    rw [show reference (n + 8 + 3) = reference (n + 7 + 3) + 2 * reference (n + 6 + 3) -
      reference (n + 5 + 3) - reference (n + 4 + 3) + 2 * reference (n + 3 + 3) -
      2 * reference (n + 1 + 3) from rfl]
    omega

end G285665

theorem OMA.solution : type_of% @OMA.S_oeis_a285665.main := fun
  | 0 | 1 | 2 => by decide
  | n + 3 => by rw [G285665.wd]; exact G285665.m n
