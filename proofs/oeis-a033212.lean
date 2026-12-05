import OMAStatements.S_oeis_a033212
import Mathlib

/-!
Item 2 fails at p = 919. The number 919 is prime and 919 = 30 * 30 + 19, but 919 is not of the
form x^2 + x*y + 19*y^2 with x, y nonnegative: such a representation needs y <= 6 and x <= 30,
and none of these 217 pairs works. (Over the integers 919 = (-3)^2 + (-3)*7 + 19*7^2.)
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a033212.main) := by
  intro h
  have h919 := (h 919 (by norm_num)).2.2.1
  obtain ⟨x, y, hxy⟩ := h919.mp (Or.inr (by norm_num))
  have hy : y < 7 := by
    by_contra hc
    rw [not_lt] at hc
    nlinarith [Nat.zero_le (x ^ 2 + x * y)]
  have hx : x < 31 := by
    by_contra hc
    rw [not_lt] at hc
    nlinarith [Nat.zero_le (x * y + 19 * y ^ 2)]
  have key : ∀ y < 7, ∀ x < 31, x ^ 2 + x * y + 19 * y ^ 2 ≠ 919 := by decide
  exact key y hy x hx hxy.symm
