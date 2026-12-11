import OMAStatements.S_oeis_a287185

open OMA.S_oeis_a287185

namespace G287185

inductive G | a | b | c | d
inductive E | e | f | g | i | j
inductive T | h | p (x : G) | q (x : E)
open G E T

def z (n : ℕ) := List.replicate n false

def o (n : ℕ) := z n ++ [true]

-- A gap p is zeros followed by one; an edge q also carries the final zeros.
def bits : T → List Bool
  | h => []
  | p a => o 2
  | p b => o 5
  | p c => o 3
  | p d => o 6
  | q e => o 3 ++ z 1
  | q f => z 5
  | q g => o 3 ++ z 2
  | q i => o 6 ++ z 1
  | q j => z 4

def mo : T → List T
  | h => [h, p a]
  | p a => [p b]
  | p b => [p c, p d]
  | p c => [p d]
  | p d => [p c, p c, p b]
  | q e => [q f]
  | q f => [q g]
  | q g => [q i]
  | q i => [p c, p c, q j]
  | q j => [q e]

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
    3 * (y (x s)).length + (y s).length = 3 * (y (x (x (x (x (x (x s))))))).length +
    (y (x (x (x (x (x s)))))).length + (y (x (x (x s)))).length := by
  induction s with
  | nil => rfl
  | cons t s ih =>
    have : (y (x (x (x (x (x (x (x (x [t]))))))))).length +
        3 * (y (x [t])).length + (y [t]).length = 3 * (y (x (x (x (x (x (x [t]))))))).length +
        (y (x (x (x (x (x [t])))))).length + (y (x (x (x [t])))).length := by
      cases t with
      | h => decide
      | p r => cases r <;> decide
      | q r => cases r <;> decide
    rw [← List.singleton_append]
    simp only [x, y, List.flatMap_append, List.length_append] at *
    omega

def bo : ℕ → List T
  | 0 => [p a, p b, q e]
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
    have : (y (bo (n + 8))).length + 3 * (y (bo (n + 1))).length + (y (bo n)).length =
      3 * (y (bo (n + 6))).length + (y (bo (n + 5))).length + (y (bo (n + 3))).length :=
      rc (h :: bo n)
    have := m (n + 6)
    have := m (n + 5)
    have := m (n + 3)
    have := m (n + 1)
    have := m n
    rw [show reference (n + 8 + 3) = 3 * reference (n + 6 + 3) + reference (n + 5 + 3) +
      reference (n + 3 + 3) - 3 * reference (n + 1 + 3) - reference (n + 3) from rfl]
    omega

end G287185

theorem OMA.solution : type_of% @OMA.S_oeis_a287185.main := fun
  | 0 | 1 | 2 => by decide
  | n + 3 => by rw [G287185.wd]; exact G287185.m n
