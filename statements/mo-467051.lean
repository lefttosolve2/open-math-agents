import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# When is the number-theoretic transform of small vectors again small?
Source: https://mathoverflow.net/questions/467051

The post leaves the notions of smallness and the proportion of small coordinates open.
We use its example norms with uniform bounds $1$ for the maximum norm and $\sqrt n$
for the Euclidean norm, expressed by its square. The output bounds hold at every
primitive exponent and hence on any smaller proportion of coordinates.

A residue has shortest-lift magnitude at most $p/4$ precisely when it has an
integer lift whose absolute value multiplied by $4$ is at most $p$.
For every power of two $n$ there are arbitrarily large admissible primes with
a primitive root of order $2n$. At every admissible prime, one short nonzero
vector works for all choices of root with shortest-lift magnitudes at most $1$.
With the stated input bounds and any choice of primitive root, the $p/4$
bound can be attained at every coordinate exactly when $p \ge 5$.
-/

namespace OMA.S_mo_467051

/-- The two uniform input norm bounds, with the zero vector excluded. -/
def Short {n : ℕ} (y : Fin n → ℤ) : Prop :=
  y ≠ 0 ∧ (∀ i, (y i).natAbs ≤ 1) ∧ (∑ i, (y i) ^ 2) ≤ (n : ℤ)

/-- Evaluation at the primitive root indexed by the unit `k` modulo `2 * n`. -/
def ntt {n p : ℕ} (ζ : ZMod p) (y : Fin n → ℤ) (k : (ZMod (2 * n))ˣ) : ZMod p :=
  ∑ i : Fin n, (y i : ZMod p) * ζ ^ (i.val * (k : ZMod (2 * n)).val)

/-- A bound on an integer lift, with the indicated factor clearing any denominator. -/
def HasSmallLift {p : ℕ} (scale bound : ℕ) (x : ZMod p) : Prop :=
  ∃ z : ℤ, (z : ZMod p) = x ∧ scale * z.natAbs ≤ bound

theorem main :
    ∀ n : ℕ, (∃ r : ℕ, n = 2 ^ r) →
      (∀ P : ℕ, ∃ p : ℕ, P < p ∧ 5 ≤ p ∧ p.Prime ∧ p ≡ 1 [MOD 2 * n] ∧
        ∃ ζ : ZMod p, orderOf ζ = 2 * n) ∧
      (∀ p : ℕ, p.Prime → p ≡ 1 [MOD 2 * n] →
        (∃ y : Fin n → ℤ, Short y ∧
          ∀ ζ : ZMod p, orderOf ζ = 2 * n →
            ∀ k : (ZMod (2 * n))ˣ, HasSmallLift 1 1 (ntt ζ y k)) ∧
        (∀ ζ : ZMod p, orderOf ζ = 2 * n →
          ((∃ y : Fin n → ℤ, Short y ∧
            ∀ k : (ZMod (2 * n))ˣ, HasSmallLift 4 p (ntt ζ y k)) ↔ 5 ≤ p))) := by sorry

end OMA.S_mo_467051
