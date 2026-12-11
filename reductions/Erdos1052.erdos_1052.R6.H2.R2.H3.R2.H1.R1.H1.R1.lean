import OMAReductions.R_Erdos1052_erdos_1052_R6_H2_R2_H3_R2_H1_R1
import Mathlib

/-!
# Step `Erdos1052…R6.H2.R2.H3.R2.H1.R1.H1.R1`: split the characterization by direction

`H1` of that reduction is the **characterization** of unitary-perfect numbers by the unitary-divisor-sum
condition:

    ∀ n, IsUnitaryPerfect n ↔  0 < n  ∧  ∏ p ∈ primeFactors n, (1 + p ^ factorization p n) = 2 * n

Splitting by **direction of the `↔`** separates the two halves, which carry different content:

* `H1` (⟹) — **necessity**: a unitary-perfect `n` is positive and its unitary divisor sum equals `2n`. This is the
  direction that *unwraps* the definition and extracts the product identity — it must show that the abstract
  unitary-perfect property yields the concrete arithmetic condition.
* `H2` (⟸) — **sufficiency**: if `n > 0` and the unitary divisor sum equals `2n`, then `n` is unitary-perfect. This
  is the direction that *establishes* the abstract property from the arithmetic identity, and it is the one an
  external argument would need in order to certify a number as unitary-perfect by computation.

Neither direction implies the other: a characterization can fail on either side independently. `main` is the
`⟨forward, backward⟩` constructor.

Note the right-hand side is itself a conjunction — that is *not* split further here, because the two directions are
the natural axis for a characterization and each direction must handle the whole conjunction.
-/

-- Reduction Erdos1052.erdos_1052.R6.H2.R2.H3.R2.H1.R1.H1.R1 of step
-- Erdos1052.erdos_1052.R6.H2.R2.H3.R2.H1.R1.H1
-- Credit: @thread3d

namespace OMA.R_Erdos1052_erdos_1052_R6_H2_R2_H3_R2_H1_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R6_H2_R2_H3_R2 hiding H1 H2 H3 main
open Erdos1052

/-- Necessity: unitary-perfect implies positivity and the product identity. -/
def H1 : Prop :=
  ∀ n : ℕ, IsUnitaryPerfect n →
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

/-- Sufficiency: positivity and the product identity imply unitary-perfect. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    IsUnitaryPerfect n

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R6_H2_R2_H3_R2_H1_R1.H1 := by
  intro h1 h2 n
  exact ⟨fun h => h1 n h, fun h => h2 n h.1 h.2⟩

end OMA.R_Erdos1052_erdos_1052_R6_H2_R2_H3_R2_H1_R1_H1_R1
