import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Coprime.Basic

/-!
# A worst-case obstruction to bounded modular tests for sparse polynomial gcds

Source: https://mathoverflow.net/questions/298698
Credit: @thatoneguy006

Given cutoffs for the prime and the lifting depth, one pair has a common
linear factor and the other is coprime over the rationals. The two pairs
have identical polynomial images in every prime-power ring within those
cutoffs. In particular, modular root searches or finite Hensel lifting
restricted to these rings cannot distinguish the pairs in the worst case.
-/

open Polynomial

namespace OMA.S_mo_298698

noncomputable def sharedInput : ℤ[X] := X ^ 2 + X

noncomputable def shiftedInput (bound depth : ℕ) : ℤ[X] :=
  sharedInput + C ((Nat.factorial bound : ℤ) ^ depth)

theorem main :
    ∀ bound depth : ℕ,
      (X : ℤ[X]) ∣ sharedInput ∧
      IsCoprime (X : ℚ[X]) ((shiftedInput bound depth).map (Int.castRingHom ℚ)) ∧
      ∀ p k : ℕ, p.Prime → p ≤ bound → k ≤ depth →
        (shiftedInput bound depth).map (Int.castRingHom (ZMod (p ^ k))) =
          sharedInput.map (Int.castRingHom (ZMod (p ^ k))) := by
  sorry

end OMA.S_mo_298698
