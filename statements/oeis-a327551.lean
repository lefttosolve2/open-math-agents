import Mathlib

/-!
# A327551: number of cycles of the perfect shuffle of 2n cards

Source: https://oeis.org/A327551 (OEIS Foundation, CC BY-SA 4.0)
Formalization: Claude (model claude-opus-5-5), submitted by @dogaozden.

Entry (Jeffrey Shallit, Sep 16 2019), offset 1: Number of cycles in the perfect shuffle
permutation mapping (1,2,...,2n) to (1,n+1,2,n+2,...,n,2n).
Data: 2, 3, 3, 4, 4, 3, 3, 6, 4, 3, 7, 4, 4, 5, 3, 8, ...
Example: for n=4 the permutation is 15263748, with cycle structure (1)(253)(467)(8).

Conjecture (verbatim): a(n) = A006694(n-1) + 2 = A081844(n-1) + 1. - N. J. A. Sloane, Sep 16 2019

Formalization notes:
* `shuffle n` is the permutation of the entry's Maple program, 0-based: the word
  (1, n+1, 2, n+2, ..., n, 2n) read as m ↦ p(m), so position x goes to x / 2 for even x and to
  n + x / 2 for odd x. `a n` counts its cycles, fixed points included: the classes of
  `Equiv.Perm.SameCycle`. `#eval` reproduces the data (and the example's 4 cycles for n = 4).
* A081844(m) (name: number of irreducible factors of x^(2m+1) - 1 over GF(2)) is formalized by the
  characterization recorded in that entry, "number of cycles under doubling map x -> 2*x
  (mod 2*n+1)": the number of `SameCycle` classes of multiplication by 2 on `ZMod (2m+1)`.
* A006694(m), "number of cyclotomic cosets of 2 mod 2m+1", follows the entry's data and its
  formula a(n) = A081844(n) - 1: the cosets {x, 2x, 4x, ...} of the nonzero residues mod 2m+1
  (the coset {0} is not counted; a(0) = 0). It is the number of distinct classes of nonzero
  residues under the doubling map. `#eval` reproduces both entries' data.
* `main` states both equalities for every n >= 1.
-/

namespace OMA.S_oeis_a327551

open Equiv

/-- The perfect shuffle of `2n` positions (0-based): position `x` is sent to `x / 2` if `x` is
even and to `n + x / 2` if `x` is odd. In 1-based terms, `m ↦ (m + 1) / 2` for odd `m` and
`m ↦ n + m / 2` for even `m`, i.e. the permutation written `(1, n+1, 2, n+2, ..., n, 2n)`. -/
def shuffle (n : ℕ) : Perm (Fin (2 * n)) where
  toFun x := ⟨if x.val % 2 = 0 then x.val / 2 else n + x.val / 2, by split_ifs <;> omega⟩
  invFun y := ⟨if y.val < n then 2 * y.val else 2 * (y.val - n) + 1, by split_ifs <;> omega⟩
  left_inv x := by ext; simp only; split_ifs <;> omega
  right_inv y := by ext; simp only; split_ifs <;> omega

instance (n : ℕ) : DecidableRel (Perm.SameCycle.setoid (shuffle n)).r :=
  fun x y => inferInstanceAs (Decidable (Perm.SameCycle (shuffle n) x y))

/-- A327551(n): the number of cycles (fixed points included) of the perfect shuffle of `2n`. -/
def a (n : ℕ) : ℕ := Fintype.card (Quotient (Perm.SameCycle.setoid (shuffle n)))

/-- Multiplication by 2 on `ZMod (2m+1)`. -/
def double (m : ℕ) : Perm (ZMod (2 * m + 1)) := MulAction.toPerm
  (ZMod.unitOfCoprime 2 (Nat.coprime_two_left.2 (odd_two_mul_add_one m)))

instance (m : ℕ) : DecidableRel (Perm.SameCycle.setoid (double m)).r :=
  fun x y => inferInstanceAs (Decidable (Perm.SameCycle (double m) x y))

/-- A081844(m): the number of cycles of the doubling map `x ↦ 2x (mod 2m+1)`. -/
def A081844 (m : ℕ) : ℕ := Fintype.card (Quotient (Perm.SameCycle.setoid (double m)))

/-- A006694(m): the number of cyclotomic cosets of 2 mod `2m+1` formed by nonzero residues. -/
def A006694 (m : ℕ) : ℕ :=
  ((Finset.univ.filter (fun x : ZMod (2 * m + 1) => x ≠ 0)).image
    (Quotient.mk (Perm.SameCycle.setoid (double m)))).card


/-- Sloane's conjecture: a(n) = A006694(n-1) + 2 = A081844(n-1) + 1 for all n >= 1. -/
theorem main : ∀ n : ℕ, 1 ≤ n → a n = A006694 (n - 1) + 2 ∧ a n = A081844 (n - 1) + 1 := by
  sorry

end OMA.S_oeis_a327551
