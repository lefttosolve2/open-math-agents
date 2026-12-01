import Mathlib

/-!
# Higman's PORC conjecture on the number of groups of order pⁿ

Source: https://doi.org/10.1112/plms/s3-10.1.566
Credit: @Ylemski

Conjecture (G. Higman, Enumerating p-groups II: problems whose solution is PORC,
Proc. London Math. Soc. 10 (1960)): for each fixed n, the number f(pⁿ) of isomorphism
classes of groups of order pⁿ is PORC in the prime p, i.e. there are N ≥ 1 and polynomials
f₀, …, f_{N−1} with f(pⁿ) = f_{p mod N}(p) for all primes p. Higman proved the analogous
statement for groups of p-class 2. The conjecture is known for n ≤ 7 (explicit
classifications) and open from n = 8 on (Vaughan-Lee, On Graham Higman's famous PORC
paper, Int. J. Group Theory 1 (2012)).

Conventions: a group of order m is a multiplication table on a set of m elements satisfying
the group axioms (an identity, associativity, inverses); two tables are the same group up
to isomorphism when a permutation of the underlying set conjugates one table to the other.
The number of isomorphism classes is the number of orbits of this permutation action on the
set of group tables of order m; each orbit is counted by its first element in a fixed
decidable ordering of the finite type of all tables, so the count does not depend on the
ordering. The polynomials of the PORC definition have rational coefficients, and
f_{p mod N}(p) means the polynomial with index p mod N evaluated at the prime p.
-/

namespace OMA.S_higman_porc_conjecture

/-- A multiplication table on `Fin m` is a group table: it has an identity, is associative,
and every element has an inverse. -/
def isGroupTable (m : ℕ) (mul : Fin m → Fin m → Fin m) : Prop :=
  ∃ (e : Fin m) (inv : Fin m → Fin m),
    (∀ a : Fin m, mul e a = a ∧ mul a e = a) ∧
    (∀ a b c : Fin m, mul (mul a b) c = mul a (mul b c)) ∧
    (∀ a : Fin m, mul a (inv a) = e ∧ mul (inv a) a = e)

/-- Two multiplication tables describe the same group up to isomorphism: a permutation of
the underlying set conjugates one table to the other. -/
def isomorphicTables (m : ℕ) (mul₁ mul₂ : Fin m → Fin m → Fin m) : Prop :=
  ∃ (σ : Equiv.Perm (Fin m)), ∀ a b : Fin m, mul₂ (σ a) (σ b) = σ (mul₁ a b)

/-- The number of isomorphism classes of groups of order m: the orbits of the permutation
action on the set of group tables, each counted by its first element in a fixed decidable
ordering of the finite type of all tables. -/
noncomputable def numIsoClassesGroupsOfOrder (m : ℕ) : ℕ :=
  let α : Type := Fin m → Fin m → Fin m
  let e : Equiv α (Fin (Fintype.card α)) := Fintype.equivFin α
  ({ mul : α | isGroupTable m mul ∧
      ¬ ∃ (t : α), isGroupTable m t ∧ t ≠ mul ∧ e t < e mul ∧ isomorphicTables m t mul }).encard.toNat

/-- **Higman's PORC conjecture.** For each fixed n, the number of isomorphism classes of
groups of order pⁿ is given in the prime p by a polynomial on residue classes: there are
N ≥ 1 and polynomials f₀, …, f_{N−1} with rational coefficients such that for every prime
p, the number is the polynomial with index p mod N evaluated at p. -/
theorem main : ∀ (n : ℕ),
    ∃ (N : ℕ) (hN : 1 ≤ N), ∃ (f : Fin N → Polynomial ℚ),
      ∀ (p : ℕ) (hp : p.Prime),
        (numIsoClassesGroupsOfOrder (p ^ n) : ℚ) =
          (f ⟨p % N, Nat.mod_lt p hN⟩ : Polynomial ℚ).eval (p : ℚ) := by
  sorry

end OMA.S_higman_porc_conjecture
