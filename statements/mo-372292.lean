import Mathlib

/-!
# Kac-Rice formula and Borell-TIS inequalities for gradient-flow of centered gaussian random field

Source: https://mathoverflow.net/questions/372292
Credit: @bufoproover

Let g be a centered real Gaussian random field and let x₀ be a deterministic
starting point. The dimensions m and n in the source are taken to be the same,
with Euclidean coordinates indexed by `Fin n`. For T ≥ 0, take a jointly
measurable trajectory on [0, T]. Almost surely the field is C¹ and the
trajectory satisfies x′(t) = −∇g(x(t)) and x(0) = x₀, with derivatives taken
within [0, T]. No uniqueness is assumed. Write U(t) = g(x(t)); the energy
identity gives U′(t) = −‖∇g(x(t))‖².

Question 1 asks for a Kac–Rice formula for the number of times U(t) = 0 on
[0, T]. Count all such times, not just sign changes, and count an infinite
zero set as infinity. If the zero set is infinite with positive probability,
the expected count is infinite. Otherwise, the density formula uses the law
of U(t) weighted by ‖∇g(x(t))‖². For almost every interior time t, require
a Lebesgue density q(t, r) for this weighted law only on the level section
at t of an open neighborhood of the interior zero-level line. No absolute
continuity is required away from that neighborhood. The density version is
jointly measurable and is finite and jointly continuous at each interior
point (t, 0). The expected count is the integral of q(t, 0) over (0, T)
plus the probabilities of zeros at the endpoints, counting the single
endpoint only once when T = 0.

Question 2 asks for a Borell–TIS bound for the supremum S of U on [0, T].
For each u > 0 the upper-tail bound for P(S − E[S] > u) uses the variance
of g(x₀), since the supremum is attained at time zero almost surely.
The bound is zero when that variance is zero.

The source gives fields of the form g(x) = wᵀh(x), with w standard Gaussian
in ℝᵏ and h deterministic and C¹, and stationary Gaussian fields as examples.
-/

namespace OMA.S_mo_372292

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

theorem main :
    ∀ (n : ℕ) (g : EuclideanSpace ℝ (Fin n) → Ω → ℝ)
      (x₀ : EuclideanSpace ℝ (Fin n)) (T : ℝ)
      (x : ℝ → Ω → EuclideanSpace ℝ (Fin n)),
      0 ≤ T →
      IsGaussianProcess g P →
      (∀ y, (∫ ω, g y ω ∂P) = 0) →
      Measurable (fun p : ↥(Set.Icc (0 : ℝ) T) × Ω => x p.1.val p.2) →
      (∀ᵐ ω ∂P,
        ContDiff ℝ 1 (fun y => g y ω) ∧
          x 0 ω = x₀ ∧
          IsIntegralCurveOn (fun t => x t ω)
            (fun _ y => -gradient (fun z => g z ω) y) (Set.Icc 0 T)) →
      let U : ℝ → Ω → ℝ := fun t ω => g (x t ω) ω
      let V : ℝ → Ω → ℝ≥0∞ := fun t ω =>
        ENNReal.ofReal (‖gradient (fun y => g y ω) (x t ω)‖ ^ 2)
      let Z : Ω → Set ℝ := fun ω => {t | t ∈ Set.Icc 0 T ∧ U t ω = 0}
      let meanCount : ℝ≥0∞ := ∫⁻ ω, (↑(Set.encard (Z ω)) : ℝ≥0∞) ∂P
      let pInf : ℝ≥0∞ := P {ω | Set.Infinite (Z ω)}
      let S : Ω → ℝ := fun ω => sSup ((fun t => U t ω) '' Set.Icc 0 T)
      let σ2 : ℝ := variance (g x₀) P
      (0 < pInf → meanCount = ⊤) ∧
        (pInf = 0 →
          ∀ (G : Set (ℝ × ℝ)) (q : ℝ × ℝ → ℝ≥0∞),
            IsOpen G →
            (∀ t ∈ Set.Ioo 0 T, (t, (0 : ℝ)) ∈ G) →
            Measurable q →
            (∀ᵐ t ∂((volume : Measure ℝ).restrict (Set.Ioo 0 T)),
              let L : Set ℝ := {r | (t, r) ∈ G}
              (Measure.map (U t) (P.withDensity (V t))).restrict L =
                ((volume : Measure ℝ).restrict L).withDensity (fun r => q (t, r))) →
            (∀ t ∈ Set.Ioo 0 T, q (t, 0) < ⊤ ∧ ContinuousAt q (t, 0)) →
            meanCount =
              (∫⁻ t in Set.Ioo 0 T, q (t, 0) ∂volume) +
                P {ω | U 0 ω = 0} + P {ω | 0 < T ∧ U T ω = 0}) ∧
        (∀ u : ℝ, 0 < u →
          P {ω | u < S ω - (∫ η, S η ∂P)} ≤
            (if σ2 = 0 then 0 else
              ENNReal.ofReal (Real.exp (-(u ^ 2) / (2 * σ2))))) := by
  sorry

end OMA.S_mo_372292
