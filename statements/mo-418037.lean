import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Would you help me to find this expression?

Source: https://mathoverflow.net/questions/418037

The question starts from the one-step estimate (1). With the author's $r_0=2^*$,
its output exponent determines $r_{k+1}=(2^*/2)(r_k-q+2)$. The theorem checks
the proposed formula (6) at every positive index and gives the corrected closed
form. It distinguishes $r_0$ and the iterated norm exponent from the ones
printed in the paper excerpt.

The theorem computes the full product multiplying the initial norm, its limit,
and an explicit upper bound independent of $k$ and $m$. Replacing every
base by the largest base gives (5). Its coefficient diverges, and its full
right-hand side diverges whenever the initial norm is positive. The $L^r$ norms use the restriction of Lebesgue
measure to the open bounded set Ω in real coordinate space. The hypothesis
expresses both integrability propagation and the inequality of (1) at the
exponents used in the iteration. The Sobolev constant enters through (1).
An initial bound $M$ gives the final bound
on all finite-step estimates, uniformly over functions with that initial bound.
-/

open Filter MeasureTheory
open scoped BigOperators Topology

namespace OMA.S_mo_418037

/-- The exponents determined by the one-step Sobolev estimate. -/
noncomputable def exponent (s q : ℝ) : ℕ → ℝ
  | 0 => s
  | k + 1 => (s / 2) * (exponent s q k - q + 2)

/-- The two one-step coefficient bases in (1), combined before taking the power. -/
noncomputable def stepBase (p q α S n r : ℝ) : ℝ :=
  (r - q + 2) ^ 2 / (4 * α * S ^ 2 * (r - q + 1)) * n ^ (p - q)

/-- The iterated coefficient written as an exponential of weighted logarithms. -/
noncomputable def coefficient (a : ℝ) (r A : ℕ → ℝ) (k : ℕ) : ℝ :=
  Real.exp ((∑ j ∈ Finset.range k, a⁻¹ ^ j * Real.log (A j)) / (r k / a ^ k))

/-- The coefficient of (5) at step $k+1$, so every index is defined. -/
noncomputable def largestBaseCoefficient (a : ℝ) (r A : ℕ → ℝ) (k : ℕ) : ℝ :=
  A k ^ ((∑ j ∈ Finset.range (k + 1), a ^ (j + 1)) / r (k + 1))

/-- The closed form and uniform estimate for the Moser iteration in the question. -/
theorem main :
    ∀ (N : ℕ) (γ p q α S t₀ nbar : ℝ),
      let s : ℝ := 2 * (N : ℝ) / ((N : ℝ) - 2)
      let a := s / 2
      let b := a * (q - 2) / (a - 1)
      let d := a * (s - q) / (a - 1)
      let r := exponent s q
      2 < N → 1 < γ → γ + 2 < s →
      γ + 2 < p → p < a * (γ + 2) → γ + 2 < q → q < min p s →
      0 < α → 0 < S → 0 < t₀ → 0 < nbar →
      (∀ k : ℕ, r k = b + d * a ^ k) ∧
      (∀ k : ℕ, r k =
        a ^ k * s + (2 - q) * a * ((1 - a ^ k) / (1 - a))) ∧
      (∀ k : ℕ, r (k + 1) ≠
        a ^ (k + 1) * s + (2 - q) * a * ((1 - a ^ k) / (1 - a))) ∧
      (∀ k : ℕ, (r (k + 1) = a * r k + s / (2 - q)) ↔ (2 - q) ^ 2 = 2) ∧
      r 0 ≠ s - q ∧
      StrictMono r ∧ Tendsto r atTop atTop ∧
      (∀ k : ℕ, a ^ (k + 1) * (s - q) / (r (k + 1)) ^ (k + 1) <
        a ^ (k + 1) * s / r (k + 1)) ∧
      Tendsto (fun k : ℕ => a ^ k * s / r k) atTop (𝓝 (s / d)) ∧
      ∀ n : ℝ, max (t₀ + 1) nbar < n →
        let A := fun j : ℕ => stepBase p q α S n (r j)
        let W := fun j : ℕ => a⁻¹ ^ j * Real.log (A j)
        let C := coefficient a r A
        let K := n ^ (p - q) / (4 * α * S ^ 2)
        let L := 2 * K
        let U := 2 * s * K
        let Cn := Real.exp
          (((|Real.log L| + |Real.log U|) / (1 - a⁻¹) +
            Real.log a * (a⁻¹ / (1 - a⁻¹) ^ 2)) / d)
        Summable W ∧
        Tendsto C atTop (𝓝 (Real.exp ((∑' j : ℕ, W j) / d))) ∧
        (∀ k : ℕ, C k = ∏ j ∈ Finset.range k, A j ^ (a ^ k * a⁻¹ ^ j / r k)) ∧
        (∀ k : ℕ, C k ≤ Cn) ∧
        (∀ k : ℕ, C (k + 1) ≤ largestBaseCoefficient a r A k) ∧
        Tendsto (largestBaseCoefficient a r A) atTop atTop ∧
        ∀ (Ω : Set (Fin N → ℝ)) (m : ℝ),
          IsOpen Ω → Bornology.IsBounded Ω → t₀ + 1 < m →
          ∀ u : (Fin N → ℝ) → ℝ,
            let μ := (volume : Measure (Fin N → ℝ)).restrict Ω
            let normAt := fun t : ℝ => lpNorm u (ENNReal.ofReal t) μ
            MemLp u (ENNReal.ofReal s) μ →
            (∀ k : ℕ, MemLp u (ENNReal.ofReal (r k)) μ →
              MemLp u (ENNReal.ofReal (r (k + 1))) μ ∧
              normAt (r (k + 1)) ≤
                A k ^ (1 / (r k - q + 2)) * normAt (r k) ^ (r k / (r k - q + 2))) →
            Tendsto (fun k : ℕ => C k * normAt s ^ (a ^ k * s / r k)) atTop
              (𝓝 (Real.exp ((∑' j : ℕ, W j) / d) * normAt s ^ (s / d))) ∧
            (0 < normAt s →
              Tendsto (fun k : ℕ => largestBaseCoefficient a r A k *
                normAt s ^ (a ^ (k + 1) * s / r (k + 1))) atTop atTop) ∧
            ∀ k : ℕ,
              MemLp u (ENNReal.ofReal (r k)) μ ∧
              normAt (r k) ≤ C k * normAt s ^ (a ^ k * s / r k) ∧
              normAt (r k) ≤ Cn * normAt s ^ (a ^ k * s / r k) ∧
              (∀ M : ℝ, normAt s ≤ M → normAt (r k) ≤ Cn * max 1 M ^ (s / d)) := by
  sorry

end OMA.S_mo_418037
