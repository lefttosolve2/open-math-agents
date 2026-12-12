import Mathlib

/-!
# A rational section versus the Brauer residue at its point
Source: https://mathoverflow.net/questions/435577 (oleout)
Credit: @asternberg

Take any rational point of a smooth curve over a number field.
For a constant cyclic extension of degree n and a uniformizer at
the point use the cyclic algebra of that parameter. On the cyclic
quotient the valuation of its factor set is the carry below. Its
boundary character is the class of a/n. We check the cocycle,
its exact order modulo integral coboundaries, and its vanishing
at a point where the parameter is a unit. In particular use n=2,
the origin of ℙ¹ over ℚ and the extension ℚ(i). The point section
is unramified over the integral model even though this residue
is nonzero.
-/
namespace OMA.S_mo_435577
def carry {n : ℕ} [NeZero n] (a b : ZMod n) : ℤ :=
  if a.val + b.val < n then 0 else 1
theorem main : ∀ (n : ℕ) [NeZero n], 1 < n →
    (∀ a b : ZMod n, (n:ℤ)*carry a b = a.val + (b.val:ℤ) - (a+b).val) ∧
    (∀ a b c : ZMod n, carry a b + carry (a+b) c = carry b c + carry a (b+c)) ∧
    ∀ r : ℤ, ((∃ u : ZMod n → ℤ, ∀ a b, r*carry a b = u a+u b-u (a+b)) ↔ (n:ℤ) ∣ r) := by
  sorry
end OMA.S_mo_435577
