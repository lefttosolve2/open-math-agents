import Mathlib

/-!
# Conformal mapping and rational function

Source: https://mathoverflow.net/questions/290596
-/

namespace OMA.S_mo_290596

open Filter Metric Set Topology

/-- A function `g : ℂ → ℂ` agrees on `s` with a rational function having at most `k` poles
(counted with multiplicity) in `ℂ` and no poles in `s`. -/
def IsRationalWithPoles (k : ℕ) (g : ℂ → ℂ) (s : Set ℂ) : Prop :=
  ∃ P Q : Polynomial ℂ, Q ≠ 0 ∧ Q.natDegree ≤ k ∧
    ∀ z ∈ s, Q.eval z ≠ 0 ∧ g z = P.eval z / Q.eval z

/-- Exterior conformal equivalence from `ℂ \ E` onto `{w : ℂ | 1 < ‖w‖}` with `Φ(∞) = ∞`
and `Φ'(∞) > 0`, with inverse `Ψ`. -/
def IsExteriorConformal (E : Set ℂ) (Φ Ψ : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ Φ Eᶜ ∧
  DifferentiableOn ℂ Ψ {w : ℂ | 1 < ‖w‖} ∧
  (∀ z ∈ Eᶜ, 1 < ‖Φ z‖ ∧ Ψ (Φ z) = z) ∧
  (∀ w : ℂ, 1 < ‖w‖ → Ψ w ∈ Eᶜ ∧ Φ (Ψ w) = w) ∧
  Tendsto (fun w => ‖Ψ w‖) (cocompact ℂ) atTop ∧
  ∃ c : ℝ, 0 < c ∧ Tendsto (fun z => Φ z / z) (cocompact ℂ) (𝓝 (c : ℂ))

/-- MathOverflow 290596: if the regular part around `0` of `f = F ∘ Ψ` on `1 < |w| ≤ r`
is a rational function with at most `m - 1` poles, then `F` is a rational function with
at most `m - 1` poles. -/
theorem main :
    ∀ (E U : Set ℂ) (Φ Ψ F : ℂ → ℂ) (r : ℝ) (m : ℕ),
      IsCompact E → E.Infinite →
      IsSimplyConnected ((OnePoint.some '' E)ᶜ : Set (OnePoint ℂ)) →
      IsExteriorConformal E Φ Ψ →
      IsOpen U → IsPreconnected U → E ⊆ U →
      DifferentiableOn ℂ F U →
      1 < r → (∀ w : ℂ, 1 < ‖w‖ → ‖w‖ ≤ r → Ψ w ∈ U) →
      (∃ R S : ℂ → ℂ,
        AnalyticOnNhd ℂ R (ball 0 r) ∧
        AnalyticOnNhd ℂ S {w : ℂ | 1 < ‖w‖} ∧
        Tendsto S (cocompact ℂ) (𝓝 0) ∧
        (∀ w : ℂ, 1 < ‖w‖ → ‖w‖ < r → F (Ψ w) = R w + S w) ∧
        IsRationalWithPoles (m - 1) R (ball 0 r)) →
      IsRationalWithPoles (m - 1) F U := by
  sorry

end OMA.S_mo_290596
