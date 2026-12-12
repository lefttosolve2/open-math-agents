import OMAReductions.R_oeis_a400171_R2_H1_R1
import Mathlib

/-!
# Step `oeis-a400171.R2.H1.R1.H2.R1`: split the classification from the quotient identity

`H2` of that reduction is a **three-way conclusion-conjunction**: under the prime-power, primorial-log,
squarefreeness and `≤ 3` prime-factor hypotheses on `k > 1`,

    k ∈ {2, 10, 15}  ∧  arithmeticDerivative k / primorialLog k = 1  ∧  Squarefree k

Two of the three conjuncts are substantive and one is already a hypothesis, which makes the split unusually
clean:

* `H1` — the **classification** `k ∈ {2, 10, 15}`: a finite determination;
* `H2` — the **quotient identity** `arithmeticDerivative k / primorialLog k = 1`, an arithmetic identity
  relating the two functions.

The third conjunct, `Squarefree k`, is *assumed* in the hypotheses, so `main` discharges it from context
(`hsq`) rather than making it a separate obligation — this deliberately avoids the round-485 defect of filing a
hypothesis that only restates something already given. Both real hypotheses are consumed by `main`.
-/

-- Reduction oeis-a400171.R2.H1.R1.H2.R1 of step oeis-a400171.R2.H1.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a400171_R2_H1_R1_H2_R1

open OMA.S_oeis_a400171

/-- The finite classification. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 < k →
    (∀ p : ℕ, p.Prime → ¬ p ^ p ∣ k) →
    primorialLog k ∣ arithmeticDerivative k →
    Squarefree k → k.primeFactors.card ≤ 3 →
    k ∈ ({2, 10, 15} : Finset ℕ)

/-- The quotient identity. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 < k →
    (∀ p : ℕ, p.Prime → ¬ p ^ p ∣ k) →
    primorialLog k ∣ arithmeticDerivative k →
    Squarefree k → k.primeFactors.card ≤ 3 →
    arithmeticDerivative k / primorialLog k = 1

theorem main : H1 → H2 → OMA.R_oeis_a400171_R2_H1_R1.H2 := by
  intro h1 h2 k hk hpp hdvd hsq hcard
  exact ⟨h1 k hk hpp hdvd hsq hcard, h2 k hk hpp hdvd hsq hcard, hsq⟩

end OMA.R_oeis_a400171_R2_H1_R1_H2_R1
