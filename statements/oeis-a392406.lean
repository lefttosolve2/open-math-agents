import Mathlib

/-!
# OEIS A392406. Termination of runs-resistance extensions

Source: https://oeis.org/A392406 (OEIS Foundation, CC BY-SA 4.0)
Author of the problem and reference algorithm: Frederik G. Faye
Credit: @czm111111

The input seed is in chronological order. For all internal lists we keep
the newest entry first, including the list of run lengths. This convention
turns appending into cons. Each maximal block contributes its length.
The resistance counts the least number of encodings to reach a singleton.
We prove that every nonempty seed reaches the stated stopping test and
that the test and the next entry then remain constant forever.
-/

namespace OMA.S_oeis_a392406

def bump : List ℕ → List ℕ
  | [] => []
  | a :: t => (a + 1) :: t

def runs {α : Type} [DecidableEq α] : List α → List ℕ
  | [] => []
  | x :: xs =>
    if xs.head? = some x then bump (runs xs) else 1 :: runs xs

noncomputable def R (w : List ℕ) : ℕ :=
  sInf {n : ℕ | (runs^[n] w).length ≤ 1}

noncomputable def value (s : List ℤ) : ℤ :=
  if 1 < s.length then 1 + (R (runs s) : ℤ) else 0

noncomputable def extend (s : List ℤ) : List ℤ := value s :: s

def stop (s : List ℤ) : Prop :=
  1 < s.length ∧ s.head? = some (value s) ∧
    ((runs s).length = 1 ∨ ∃ a b t, runs s = b :: a :: t ∧ a < b)

theorem main : ∀ seed : List ℤ, seed ≠ [] →
    ∃ k : ℕ, ∀ j : ℕ, stop (extend^[k + j] seed.reverse) ∧
      value (extend^[k + j] seed.reverse) = value (extend^[k] seed.reverse) := by
  sorry

end OMA.S_oeis_a392406
