import OMAStatements.S_mo_389304

-- Reduction mo-389304.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_389304_R1

open OMA.S_mo_389304

def H1 : Prop := ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      (T : ℝ≥0 → X →L[ℝ] X) (M : ℝ), T 0 = ContinuousLinearMap.id ℝ X →
    (∀ s t, T (s + t) = (T s).comp (T t)) →
    (∀ x, Continuous fun t => T t x) →
    (∀ t, ‖T t‖ ≤ M) →
    (∀ x, ‖x‖ ≤ orbitNorm T x ∧ orbitNorm T x ≤ M * ‖x‖)

def H2 : Prop := ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      (T : ℝ≥0 → X →L[ℝ] X) (M : ℝ), (∀ x y, orbitNorm T (x + y) ≤ orbitNorm T x + orbitNorm T y)

def H3 : Prop := ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      (T : ℝ≥0 → X →L[ℝ] X) (M : ℝ), (∀ (a : ℝ) x, orbitNorm T (a • x) = ‖a‖ * orbitNorm T x)

def H4 : Prop := ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      (T : ℝ≥0 → X →L[ℝ] X) (M : ℝ), (∀ t x, orbitNorm T (T t x) ≤ orbitNorm T x) ∧ (∀ p : X → ℝ, (∀ x, ‖x‖ ≤ p x) →
      (∀ t x, p (T t x) ≤ p x) → ∀ x, orbitNorm T x ≤ p x)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_389304.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_389304_R1
