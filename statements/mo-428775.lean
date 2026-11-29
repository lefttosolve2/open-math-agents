import Mathlib

/-!
# Number of square-free (and k-free) monic polynomials over a finite field

Source: https://mathoverflow.net/questions/428775
-- Credit: @max-otc

The question recalls that the number of monic square-free polynomials of degree `n` over the
finite field `F_q` is `q^n - q^(n-1)` (equivalently, the number of monic polynomials that are
not square-free is `q^(n-1)`), and asks for a combinatorial explanation. Its update states,
more generally, that the number of monic polynomials of degree `n` that are not divisible by
any `k`-th power is `q^n - q^(n-k+1)`. The case `k = 2` is the original square-free count.
The theorem below is this general count.

Conventions:
* "`p` has no `k`-th power dividing it" means that every `d` with `d ^ k ∣ p` is a unit,
  i.e. a nonzero constant. Constant `k`-th powers divide every polynomial, so they are ignored.
* The finite field is an arbitrary finite field `F`, and `q` is its cardinality.

Range of parameters: the source does not state one, but the formula requires `k ≤ n`.
If `n < k`, every monic polynomial of degree `n` is `k`-free, so the count is `q^n`.
For example, for `n = 1` and `k = 2` the count is `q`, not `q - 1`. We therefore assume
`1 ≤ k ≤ n`. Under this assumption the natural-number subtractions in `n - k + 1` and
`q ^ n - q ^ (n - k + 1)` do not truncate.

The request for a combinatorial proof is not part of the formal statement. The source's side
remark about a gcd criterion using derivatives is also not included.
-/

namespace OMA.S_mo_428775

open Polynomial

/-- A polynomial is `k`-free if the only polynomials whose `k`-th power divides it are units. -/
def IsKFree {F : Type*} [Field F] (k : ℕ) (p : F[X]) : Prop :=
  ∀ d : F[X], d ^ k ∣ p → IsUnit d

theorem main :
    ∀ (F : Type*) [Field F] [Fintype F] (n k : ℕ), 1 ≤ k → k ≤ n →
      Nat.card {p : F[X] // p.Monic ∧ p.natDegree = n ∧ IsKFree k p} =
        Fintype.card F ^ n - Fintype.card F ^ (n - k + 1) := by
  sorry

end OMA.S_mo_428775
