import Mathlib

/-!
# A sharp two-block decomposition with mixed diagonal entries

Source: https://mathoverflow.net/questions/47312 (Matthew Daws)
Credit: @treybeathard-jpg

In the tensor product, write a, c for the two positive summands of the
upper diagonal entry and b, d for those of the lower one. The theorem
needs only the commutations of a with c and b with d, so it applies to
any C*-tensor norm. Positivity of a Hermitian two-by-two block is written
using its quadratic form on columns over the algebra.

We answer the request for a substitute for the generally impossible split.
The first block gets fractions (1+r)/2 and (1-r)/2 of the first and second
diagonal contributions respectively. The other block gets the complementary
fractions. The original off-diagonal entry can be retained up to a sharp
factor k, where r and k are nonnegative and r² + k² = 1. Equivalently, for
k > 0 one may keep the original off-diagonal by inflating the two prescribed
mixed diagonals by 1/k. The bound is attained universally and is forced
already by a = d = 1, b = c = 0 and x = 1 in the scalar algebra.
-/

open scoped CStarAlgebra ComplexOrder

namespace OMA.S_mo_47312

def BlockPos {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (p y q : A) : Prop :=
  ∀ u v : A, 0 ≤ star u * p * u + star u * y * v + star v * star y * u + star v * q * v

noncomputable def mix {A : Type*} [CStarAlgebra A] (r : ℝ) (a c : A) : A :=
  ((1 + r) / 2) • a + ((1 - r) / 2) • c

theorem main : ∀ r k : ℝ, 0 ≤ r → 0 ≤ k → r ^ 2 + k ^ 2 = 1 →
    (∀ {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
      (a b c d x : A), 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d →
      Commute a c → Commute b d → ‖x‖ ≤ 1 →
      ∃ y z : A, y + z = k • (CFC.sqrt (a + c) * x * CFC.sqrt (b + d)) ∧
        BlockPos (mix r a c) y (mix r b d) ∧ BlockPos (mix (-r) a c) z (mix (-r) b d)) ∧
    (∀ (t : ℝ) (y z : ℂ), y + z = (t : ℂ) →
      BlockPos (((1 + r) / 2 : ℝ) • (1 : ℂ)) y (((1 - r) / 2 : ℝ) • (1 : ℂ)) →
      BlockPos (((1 - r) / 2 : ℝ) • (1 : ℂ)) z (((1 + r) / 2 : ℝ) • (1 : ℂ)) →
      t ≤ k) := by
  sorry

end OMA.S_mo_47312
