import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic

namespace OMA.S_mo_236043

/- Source: Igor Makhlin, https://mathoverflow.net/questions/236043
The question is about lattice points of the polar dual cone, as clarified by
the author in comment 588526. Here that dual cone is the two-dimensional cone
spanned by (1,0) and (1,2). Its lattice coordinates are automatically
nonnegative. The theorem computes the absolutely convergent Hilbert series
and the exact complex torus zero locus of its rational continuation away
from the two denominator divisors, including a torus point where it vanishes.
The scope is this explicit nonunimodular cone.
-/

def Lattice := {p : ℕ × ℕ // p.2 ≤ 2 * p.1}

def term (x y : ℂ) (p : Lattice) : ℂ := x ^ p.val.1 * y ^ p.val.2

noncomputable def rationalValue (x y : ℂ) : ℂ :=
  (1 + x * y) / ((1 - x) * (1 - x * y ^ 2))

theorem main :
    (∀ x y : ℂ, ‖x‖ < 1 → ‖x * y ^ 2‖ < 1 →
      (Summable fun p : Lattice => ‖term x y p‖) ∧
        HasSum (term x y) (rationalValue x y)) ∧
    (∀ x y : ℂ, x ≠ 0 → y ≠ 0 → x ≠ 1 → x * y ^ 2 ≠ 1 →
      (rationalValue x y = 0 ↔ x * y = -1)) ∧
    (rationalValue 2 (-(1 / 2)) = 0 ∧ (2 : ℂ) * (-(1 / 2)) ^ 2 ≠ 1) := by
  sorry

end OMA.S_mo_236043