import Mathlib

/-!
# MathOverflow 441934: a family of classifiers whose expected risk tends to the Bayes risk

Source: https://mathoverflow.net/questions/441934
Credit: @YevhenDiachenko0

The question asks whether there is a learning rule `f_n`, depending only on the i.i.d. training
sample `(X_1,Y_1),…,(X_n,Y_n)` from `ρ` (not on `ρ`), with values classifiers `ℝ^d → {0,1,2}`, such
that `E[R(f_n)] - R(f_B) → 0` for the joint law `ρ` of `(X,Y)` (universal consistency).
Conventions: `{0,1,2}` is `Fin 3`, `ℝ^d` is `Fin d → ℝ` with its Borel structure, the sample is
drawn from the product measure `ρ^n`, `R(f) = ρ{(x,y) | f x ≠ y}`, and the Bayes risk `R(f_B)` is
the infimum of `R` over all measurable classifiers (the standard definition; the Bayes classifier
attains it). The rule must be jointly measurable in (sample, point), and the convergence is required
for every probability measure `ρ`, with one rule for all `ρ`.
-/

namespace OMA.S_mo_441934

open MeasureTheory Filter Topology

/-- Misclassification risk `R(f) = P(f(X) ≠ Y)` of a classifier `f` under the law `ρ` of `(X,Y)`. -/
noncomputable def risk {d : ℕ} (ρ : Measure ((Fin d → ℝ) × Fin 3)) (f : (Fin d → ℝ) → Fin 3) :
    ℝ :=
  (ρ {p | f p.1 ≠ p.2}).toReal

/-- The Bayes risk `R(f_B)`: the infimum of the risk over all measurable classifiers. -/
noncomputable def bayesRisk {d : ℕ} (ρ : Measure ((Fin d → ℝ) × Fin 3)) : ℝ :=
  ⨅ g : {g : (Fin d → ℝ) → Fin 3 // Measurable g}, risk ρ g.1

theorem main : ∀ d : ℕ, ∃ f : (n : ℕ) → (Fin n → (Fin d → ℝ) × Fin 3) → (Fin d → ℝ) → Fin 3,
    (∀ n, Measurable (fun q : (Fin n → (Fin d → ℝ) × Fin 3) × (Fin d → ℝ) => f n q.1 q.2)) ∧
    ∀ ρ : Measure ((Fin d → ℝ) × Fin 3), IsProbabilityMeasure ρ →
      Tendsto (fun n : ℕ => (∫ D, risk ρ (f n D) ∂(Measure.pi fun _ : Fin n => ρ)) - bayesRisk ρ)
        atTop (𝓝 0) := by
  sorry

end OMA.S_mo_441934
