import Mathlib

/-!
# Sequence of subharmonic functions on shrinking domains

Source: https://mathoverflow.net/questions/234848
Credit: @jaredwilder

READING CHOICES (say every choice you made turning the source into Lean, one per line):
- The plane ℝ^2 is ℂ (x = re, y = im) with its Lebesgue measure; dx ∧ dy is volume on ℂ.
- G_η = {(x,y) : -η < x < η, 0 < y < 1}.
- The sequence u_η is a family indexed by the parameter η with 0 < η < 1 (the domains shrink as η → 0).
- Subharmonic on an open set U: upper semicontinuous on U and, for every closed disk in U, the value at the centre is at most the circle average (circleAverage) over its boundary circle.
- u_η ≥ 0 on G_η, the square of u_η is integrable on G_η, and ∫_{G_η} |u_η|^2 ≤ C η with one constant C for all η.
- Uniformly bounded on the line 0 × [1/3, 2/3]: one bound M with u_η(0, y) ≤ M for every η and every y in [1/3, 2/3] (u_η ≥ 0, so this is a bound on |u_η|).
- The question asks whether this always holds; the statement is that universal claim.
-/

namespace OMA.S_mo_234848

open MeasureTheory

/-- The thin rectangle `G_η`. -/
def G (η : ℝ) : Set ℂ := {z | -η < z.re ∧ z.re < η ∧ 0 < z.im ∧ z.im < 1}

/-- Subharmonic on `U`: upper semicontinuous with the sub-mean-value property on circles. -/
def SubharmonicOn (u : ℂ → ℝ) (U : Set ℂ) : Prop :=
  UpperSemicontinuousOn u U ∧
    ∀ c : ℂ, ∀ R : ℝ, 0 < R → Metric.closedBall c R ⊆ U → u c ≤ Real.circleAverage u c R

/-- The exact claim of the source, same quantifiers, ranges and conventions. -/
theorem main : ∀ (C : ℝ) (u : ℝ → ℂ → ℝ),
    (∀ η, 0 < η → η < 1 →
      (∀ z ∈ G η, 0 ≤ u η z) ∧ SubharmonicOn (u η) (G η) ∧
      IntegrableOn (fun z => (u η z) ^ 2) (G η) ∧ ∫ z in G η, (u η z) ^ 2 ≤ C * η) →
    ∃ M : ℝ, ∀ η, 0 < η → η < 1 → ∀ y ∈ Set.Icc (1/3 : ℝ) (2/3), u η ⟨0, y⟩ ≤ M := by
  sorry

end OMA.S_mo_234848
