import Mathlib

/-! # How to estimate the difference between two Ito diffusions?
https://mathoverflow.net/questions/462241

Counterexample formulation: on any space carrying planar standard Brownian motion,
even among equations with constant identity diffusion and a globally Lipschitz drift,
the proposed estimate can fail. In this subclass the Ito integral in the SDE is
exactly the Brownian increment and the common-noise martingale term in (2) is zero.
`Solves` is the integral equation, coordinate by coordinate. `StrongFlow` asks for
a causal solution functional and pathwise uniqueness for every continuous driver.
Times before zero serve only to extend paths for interval-integral notation.
-/
namespace OMA.S_mo_462241
open MeasureTheory ProbabilityTheory
noncomputable section
abbrev V := ℝ × ℝ
abbrev Path := ℝ → V
def radius (v : V) := Real.sqrt (v.1^2 + v.2^2)
def dot (v u : V) := v.1*u.1 + v.2*u.2

def Solves (b : V → V) (x : V) (w u : Path) : Prop :=
  Continuous u ∧ ∀ t : ℝ, 0 ≤ t →
    u t = (x.1 + ((w t).1 - (w 0).1) + ∫ s in (0:ℝ)..t, (b (u s)).1,
           x.2 + ((w t).2 - (w 0).2) + ∫ s in (0:ℝ)..t, (b (u s)).2)

def StrongFlow (b : V → V) (F : V → Path → Path) : Prop :=
  (∀ x w, Continuous w → Solves b x w (F x w)) ∧
  (∀ x w u, Continuous w → Solves b x w u → Set.EqOn u (F x w) (Set.Ici 0)) ∧
  (∀ x w v t, 0 ≤ t → Set.EqOn w v (Set.Icc 0 t) → F x w t = F x v t)

theorem main : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Ω → Path),
    IsBrownianReal (fun t ω => (W ω t).1) P →
    IsBrownianReal (fun t ω => (W ω t).2) P →
    IndepFun (fun ω (t : NNReal) => (W ω t).1) (fun ω (t : NNReal) => (W ω t).2) P →
    (∀ᵐ ω ∂P, Continuous (W ω)) →
    ∃ (b : V → V) (K : ℝ) (ρ : ℝ → ℝ) (F : V → Path → Path) (x y : V),
      Measurable b ∧ (∃ L, LipschitzWith L b) ∧ 0 < K ∧
      (∀ r, 0 ≤ r → 0 ≤ ρ r) ∧
      (∀ u v, 2 * dot (u-v) (b u-b v) ≤ K * radius (u-v) * ρ (radius (u-v))) ∧
      StrongFlow b F ∧ x ≠ y ∧
      ∀ᵐ ω ∂P, ∃ t : ℝ, 0 < t ∧
        (∀ s ∈ Set.Icc 0 t, F x (W ω) s ≠ F y (W ω) s) ∧
        radius (x-y) + (∫ s in (0:ℝ)..t, ρ (radius (F x (W ω) s - F y (W ω) s))) <
          radius (F x (W ω) t - F y (W ω) t) := by sorry
end
end OMA.S_mo_462241
