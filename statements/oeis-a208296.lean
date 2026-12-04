import Mathlib

/-!
# A208296: Smallest positive nontrivial odd solution of the congruence x^2 == 1 (mod A001748(n+2)), n >= 1.

Source: https://oeis.org/A208296
Credit: @bufoproover

For each integer n ≥ 1, let p be prime(n+2), with primes indexed from
prime(1) = 2, and let m = A001748(n+2) = 3*p. Thus the first modulus
is 15. The term a(n) is the least odd integer x with 0 < x < m such
that x^2 ≡ 1 modulo m, excluding the trivial representatives 1 and m-1.

The term a(n) also solves x^2 ≡ 1 (Modd m). In the Modd convention
cited in A203571, for a nonnegative integer with quotient q and
remainder r upon division by m, the Modd residue is r if q is even
and m-r if q is odd. The source notes that floor(a(n)^2 / m) is even,
in fact equal to 8*A024699(n).

For the cyclic multiplicative groups Modd 3*p in this family, a(n)
is the representative of the unique nonidentity class whose square is
the identity. The group identifies each ordinary unit residue with
its negative, and each class is represented by its positive odd
integer below m. In particular, 1 represents the identity class,
which also contains -1. The remaining conjecture is that the Modd
group is cyclic for every modulus 3*p in the stated range.
-/

namespace OMA.S_oeis_a208296

def modd (m x : ℕ) : ℕ :=
  if (x / m) % 2 = 0 then x % m else m - x % m

def signSubgroup (m : ℕ) : Subgroup (ZMod m)ˣ :=
  Subgroup.zpowers (-(1 : (ZMod m)ˣ))

abbrev ModdGroup (m : ℕ) :=
  (ZMod m)ˣ ⧸ signSubgroup m

theorem main :
    ∀ n : ℕ, 1 ≤ n →
      let m := 3 * Nat.nth Nat.Prime (n + 1)
      IsCyclic (ModdGroup m) ∧
        ∃ a : ℕ,
          IsLeast {x : ℕ | 0 < x ∧ x < m ∧ Odd x ∧ x ≠ 1 ∧ x ≠ m - 1 ∧
            Nat.ModEq m (x ^ 2) 1} a ∧
          modd m (a ^ 2) = 1 ∧
          (IsCyclic (ModdGroup m) →
            ∃ u : (ZMod m)ˣ,
              (u : ZMod m) = (a : ZMod m) ∧
              (let c : ModdGroup m := QuotientGroup.mk' (signSubgroup m) u
               c ≠ 1 ∧ c ^ 2 = 1 ∧
                 ∀ g : ModdGroup m, g ≠ 1 → g ^ 2 = 1 → g = c)) := by
  sorry

end OMA.S_oeis_a208296
