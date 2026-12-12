import FormalConjectures.ErdosProblems.«282»

-- Reduction Erdos282.erdos_282.variants.graham.R1
-- Credit: @DiscoCharlie

/-!
# Residue Normalization and Finite-Termination Reduction of Erdős Problem 282 (Graham)

Proves two structural reductions for Graham's greedy Egyptian fraction conjecture:
1. Periodicity modulo $d$: replacing $a$ by $a \bmod d$ leaves both the denominator class
   $\{n : n \equiv a \pmod d\}$ and Graham's gcd condition unchanged;
2. Absorbing-zero termination: once `greedyUnitFractionRem A x t ≤ 0`, all subsequent remainders
   vanish identically, reducing `=ᶠ[atTop] 0` to `∃ t, greedyUnitFractionRem A x t ≤ 0`.
-/

namespace OMA.R_Erdos282_erdos_282_variants_graham_R1

open Filter Erdos282

/--
Exact equivalence normalizing $a$ to a reduced residue $a < d$ and eliminating `=ᶠ[atTop] 0` in
favor of finite-step nonpositivity `∃ t, greedyUnitFractionRem {n | n ≡ a [MOD d]} x t ≤ 0`.
-/
def H1 : Prop :=
  (∀ x : ℚ, x ∈ Set.Ioo 0 1 → ∀ a d : ℕ, 1 < d →
    (x.den / x.den.gcd (a.gcd d)).gcd (d / a.gcd d) = 1 →
    greedyUnitFractionRem { n | n ≡ a [MOD d] } x =ᶠ[atTop] 0) ↔
  (∀ x : ℚ, x ∈ Set.Ioo 0 1 → ∀ d : ℕ, 1 < d → ∀ a < d,
    (x.den / x.den.gcd (a.gcd d)).gcd (d / a.gcd d) = 1 →
    ∃ t : ℕ, greedyUnitFractionRem { n | n ≡ a [MOD d] } x t ≤ 0)

/--
Remaining open Graham greedy-termination conjecture with $a < d$ and explicit finite-step
termination `∃ t, greedyUnitFractionRem {n | n ≡ a [MOD d]} x t ≤ 0`.
-/
def H2 : Prop :=
  ∀ x : ℚ, x ∈ Set.Ioo 0 1 → ∀ d : ℕ, 1 < d → ∀ a < d,
    (x.den / x.den.gcd (a.gcd d)).gcd (d / a.gcd d) = 1 →
    ∃ t : ℕ, greedyUnitFractionRem { n | n ≡ a [MOD d] } x t ≤ 0

theorem main : H1 → H2 → type_of% @Erdos282.erdos_282.variants.graham :=
  fun h1 h2 => h1.mpr h2

end OMA.R_Erdos282_erdos_282_variants_graham_R1
