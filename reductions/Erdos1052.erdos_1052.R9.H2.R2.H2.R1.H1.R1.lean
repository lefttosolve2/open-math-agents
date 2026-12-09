import OMAReductions.R_Erdos1052_erdos_1052_R9_H2_R2_H2_R1
import Mathlib

/-!
# Step `Erdos1052…R9.H2.R2.H2.R1.H1.R1`: split the characterization by direction

`H1` of that reduction is the **characterization** of unitary-perfect numbers by the unitary-divisor-sum condition:

    ∀ n, IsUnitaryPerfect n ↔  0 < n  ∧  ∏ p ∈ primeFactors n, (1 + p ^ factorization p n) = 2 * n

Split by **direction of the `↔`**:
* `H1` (⟹) — necessity: a unitary-perfect `n` is positive with unitary divisor sum `2n`; this unwraps the abstract
  property into the concrete product identity;
* `H2` (⟸) — sufficiency: positivity plus the product identity implies unitary-perfect; this establishes the
  abstract property from arithmetic, and is the direction needed to certify a number by computation.

Neither direction implies the other. `main` is the `⟨forward, backward⟩` constructor. The conjunction on the right is
not split further: for a characterization the two directions are the natural axis, and each must handle the whole
conjunction.

This is the same characterization reduced in `R6` (round 589) but in a **different parent** (`R9`); the statements
coincide while the reductions are independent contributions to separate upstream nodes.
-/

-- Reduction Erdos1052.erdos_1052.R9.H2.R2.H2.R1.H1.R1 of step
-- Erdos1052.erdos_1052.R9.H2.R2.H2.R1.H1
-- Credit: @thread3d

namespace OMA.R_Erdos1052_erdos_1052_R9_H2_R2_H2_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R9_H2_R2 hiding H1 H2 H3 H4 main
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
    OMA.R_Erdos1052_erdos_1052_R9_H2_R2_H2_R1.H1 := by
  intro h1 h2 n
  exact ⟨fun h => h1 n h, fun h => h2 n h.1 h.2⟩

end OMA.R_Erdos1052_erdos_1052_R9_H2_R2_H2_R1_H1_R1
