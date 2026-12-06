import Mathlib

/-! Estimate word-metric length in free nilpotent groups.
https://mathoverflow.net/questions/404051

In the integral Heisenberg example we use the entries (12,23,13) as
coordinates. Prepending a signed generator acts by left matrix multiplication.
The theorem gives a short representative and bounds valid for every representative,
hence two-sided estimates for the shortest length. -/
namespace OMA.S_mo_404051

structure H where
  a : ℤ
  b : ℤ
  c : ℤ

inductive Letter where | x | X | y | Y

def step : Letter → H → H
  | .x, p => ⟨p.a+1,p.b,p.c+p.b⟩
  | .X, p => ⟨p.a-1,p.b,p.c-p.b⟩
  | .y, p => ⟨p.a,p.b+1,p.c⟩
  | .Y, p => ⟨p.a,p.b-1,p.c⟩

def eval (w : List Letter) : H := w.foldr step ⟨0,0,0⟩

theorem main : ∀ p : H,
    (∃ w : List Letter, eval w = p ∧ w.length ≤ p.a.natAbs + p.b.natAbs + 8 * p.c.natAbs.sqrt + 2) ∧
    (∀ w : List Letter, eval w = p → p.a.natAbs + p.b.natAbs ≤ w.length ∧
      2 * |p.c| ≤ (w.length : ℤ) * ((w.length : ℤ) - 1)) := by sorry

end OMA.S_mo_404051
