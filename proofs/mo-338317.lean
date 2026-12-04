import OMAStatements.S_mo_338317
import Mathlib

/-!
Counterexample D = -3, m = 10: the divisor sum is jacobi(10,1) + jacobi(10,3) = 2, but no form
(a^2, B, C) of discriminant -3 represents 10. Shorter version of the merged proof: the
representation is ruled out modulo 8 by a finite check. B^2 - 4AC = -3 mod 8 forces B and AC odd, and
then the form is odd unless x and y are both even, in which case it is 0 mod 4, never 10 = 2 mod 8.
-/

open OMA.S_mo_338317 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_338317.main) := by
  intro h
  obtain ⟨a, B, C, -, -, hD, x, y, hv⟩ := (h (-3) (by norm_num) (by norm_num) 10 (by norm_num)).2 (by
    rw [show Nat.divisors (Int.natAbs (-3)) = {1, 3} by decide, Finset.sum_pair (by norm_num),
      jacobiSym.one_right, jacobiSym.mod_left]
    norm_num)
  have h1 := congrArg (Int.cast : ℤ → ZMod 8) hD
  have h2 := congrArg (Int.cast : ℤ → ZMod 8) hv
  push_cast at h1 h2
  exact (by decide +kernel : ∀ A B C x y : ZMod 8, B ^ 2 - 4 * A * C = -3 →
    A * x ^ 2 + B * x * y + C * y ^ 2 ≠ 10) _ _ _ _ _ h1 h2
