import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Data.Fintype.BigOperators

/-!
# A combinatorial CLT for direct product actions, and a limitation
Source: https://mathoverflow.net/questions/57629

For an arbitrary finite group G acting on X, take the componentwise
action of Gⁿ on n disjoint copies of X. Take any real matrix on this
union with the same diagonal block A in every copy. The off-diagonal
blocks are invisible to the action and may be arbitrary. The random
group element consists of n independent uniform draws. We verify its
uniformity, then prove a CLT for the genuine diagonal sum, centered
at n times the one-block mean. If the block variance vanishes the
limiting Gaussian is the point mass at zero.

Conversely, even a transitive action need not force Gaussian behaviour.
In the regular left action every function on G occurs as a diagonal
sum, and the entries can be bounded by max |f| / |G|. For example take
even cyclic groups with f equal to +1 on one half and -1 on the other.
The statistic has variance one and stays two-point for all sizes.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace OMA.S_mo_57629

variable {G X : Type} [Group G] [Fintype G] [Fintype X] [MulAction G X]

noncomputable def score (A : X → X → ℝ) (g : G) := ∑ x, A x (g • x)

noncomputable def diagonal (n : ℕ)
    (M : (Fin n × X) → (Fin n × X) → ℝ) (g : Fin n → G) :=
  ∑ p : Fin n × X, M p (p.1, g p.1 • p.2)

theorem main : ∀ {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace G] [MeasurableSingletonClass G]
    (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (U : ℕ → Ω → G) (A : X → X → ℝ)
    (M : ∀ n : ℕ, (Fin n × X) → (Fin n × X) → ℝ) (Z : Ω' → ℝ),
    (∀ n i x y, M n (i,x) (i,y) = A x y) →
    iIndepFun U P → (∀ i, IdentDistrib (U i) (U 0) P P) →
    (∀ i g, P {ω | U i ω = g} = (Fintype.card G : ℝ≥0∞)⁻¹) →
    HasLaw Z (gaussianReal 0 (variance (score A ∘ U 0) P).toNNReal) P' →
    (∀ n (g : Fin n → G), P {ω | ∀ i : Fin n, U i.val ω = g i} =
      ((Fintype.card G : ℝ≥0∞)⁻¹)^n) ∧
    TendstoInDistribution
      (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ * (diagonal n (M n) (fun i => U i.val ω) -
        n * ∫ ω, score A (U 0 ω) ∂P)) atTop Z (fun _ => P) P' ∧
    (∀ f : G → ℝ, ∃ B : G → G → ℝ,
      (∀ g : G, ∑ x, B x (g * x) = f g) ∧
      ∀ x y, B x y = f (y * x⁻¹) / Fintype.card G) := by
  sorry

end OMA.S_mo_57629
