import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-! In the integer grid [0,n]² a set meeting each line in at most k points
has at most (n+1)k points. For 2 ≤ k ≤ n, distinct translates of a parabola
over a prime field give a set of at least (⌊n/2⌋+1)⌊k/2⌋ points. Thus the
order of the maximum for k = ⌊n^ε⌋ is n^(1+ε) for fixed 0 < ε < 1.

A line meeting the lattice in two points has an integer equation with
primitive normal vector (a,b), which is how lines are represented below.

Source: https://mathoverflow.net/questions/179424
-/

namespace OMA.S_mo_179424

def onLine (a b c : ℤ) (z : ℕ × ℕ) : Prop := a * z.1 + b * z.2 = c

def admissible (n k : ℕ) (S : Finset (ℕ × ℕ)) : Prop := by
  classical
  exact (∀ z ∈ S, z.1 ≤ n ∧ z.2 ≤ n) ∧
    ∀ a b c : ℤ, a.natAbs.Coprime b.natAbs →
      (S.filter (onLine a b c)).card ≤ k

theorem main :
    ∀ n k : ℕ, 2 ≤ k → k ≤ n →
    (∀ S, admissible n k S → S.card ≤ (n + 1) * k) ∧
    (∃ S, admissible n k S ∧ (n / 2 + 1) * (k / 2) ≤ S.card) := by sorry

end OMA.S_mo_179424
