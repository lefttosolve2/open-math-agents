import Mathlib

/-!
# Integration of strong liftings of bounded functions

Source: https://mathoverflow.net/questions/85591 (Matthew Daws)
Credit: @treybeathard-jpg

For the integration question, characterize the finite positive Radon measures that
work for a given strong lifting by testing lifted characteristic functions. Also
exhibit failure on the real line for Lebesgue measure restricted to the unit
interval. This concerns a given lifting. It leaves aside the separate question
about existence of Borel liftings.

Functions are complex-valued. Measurability is for the completed measure, and
the bound holds everywhere. A total function models the lifting by restriction
to this domain, with no conditions imposed on inputs outside it.
-/

open MeasureTheory Set Filter Topology

namespace OMA.S_mo_85591

def Admissible {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℂ) : Prop :=
  AEMeasurable f μ ∧ ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C

structure StrongLifting {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) (ρ : (X → ℂ) → X → ℂ) : Prop where
  maps : ∀ f, Admissible μ f → Admissible μ (ρ f)
  one : ρ 1 = 1
  add : ∀ f g, Admissible μ f → Admissible μ g → ρ (f + g) = ρ f + ρ g
  smul : ∀ (c : ℂ) f, Admissible μ f → ρ (c • f) = c • ρ f
  mul : ∀ f g, Admissible μ f → Admissible μ g → ρ (f * g) = ρ f * ρ g
  representative : ∀ f, Admissible μ f → ρ f =ᵐ[μ] f
  respects : ∀ f g, Admissible μ f → Admissible μ g → f =ᵐ[μ] g → ρ f = ρ g
  fixes : ∀ f, Admissible μ f → Continuous f → ρ f = f

theorem main :
    (∀ {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
      [MeasurableSpace X] [BorelSpace X] (μ ν : Measure X)
      [μ.Regular] [μ.IsOpenPosMeasure] [ν.Regular] [IsFiniteMeasure ν]
      (ρ : (X → ℂ) → X → ℂ), StrongLifting μ ρ →
      ((∀ f, Admissible μ f → Integrable (ρ f) ν) ↔
        ∀ s : Set X, NullMeasurableSet s μ →
          NullMeasurableSet {x | ρ (s.indicator (1 : X → ℂ)) x ≠ 0} ν)) ∧
    (∃ (μ : Measure ℝ) (ρ : (ℝ → ℂ) → ℝ → ℂ) (s : Set ℝ),
      IsFiniteMeasure μ ∧ μ.Regular ∧ μ.IsOpenPosMeasure ∧ StrongLifting μ ρ ∧
      s.Countable ∧ Admissible μ (s.indicator (1 : ℝ → ℂ)) ∧
      ¬ Integrable (ρ (s.indicator 1)) (volume.restrict (Icc (0 : ℝ) 1))) := by
  sorry

end OMA.S_mo_85591
