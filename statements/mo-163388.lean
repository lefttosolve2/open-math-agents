import Mathlib
noncomputable section
namespace OMA.S_mo_163388

/-- Zero on-site potential. Periodic nearest-neighbor hopping on the n-cycle. -/
def eigen (n : ℕ) (z : ℝ) : Prop :=
  ∃ f : ZMod n → ℂ, f ≠ 0 ∧ ∀ x, f (x+1)+f (x-1)=(z:ℂ)*f x

def size (m : ℕ) := 64*(m+1)^2
open MeasureTheory ProbabilityTheory
abbrev law := Measure.dirac ()
def potential {n : ℕ} (_ : ZMod n) (_ : Unit) : ℝ := 0

/-- A single iid law with finite variance for which the uniform microscopic
moment bound fails on the closed compact test interval [-1,1]. Each S is a
set of distinct actual eigenvalues, hence lower-bounds the count with multiplicity. -/
theorem main :
    (∀ n : ℕ, iIndepFun (@potential n) law ∧
      (∀ i j : ZMod n, IdentDistrib (potential i) (potential j) law law) ∧
      (∀ i : ZMod n, (∫ ω, potential i ω ∂law) = 0 ∧ MemLp (potential i) 2 law)) ∧
    (∀ m : ℕ, ∃ E ∈ Set.Ioo (-2:ℝ) 2, ∃ S : Finset ℝ, S.card=m ∧
      ∀ z ∈ S, eigen (size m) z ∧ (size m:ℝ)*(z-E) ∈ Set.Icc (-1:ℝ) 1) ∧
    (∀ p C : ℝ, 1 ≤ p →
      ∃ (n : ℕ) (E : ℝ) (S : Finset ℝ), 0 < n ∧ E ∈ Set.Ioo (-2:ℝ) 2 ∧
      C < (∫ _ : Unit, (S.card:ℝ)^p ∂law) ∧
      ∀ z ∈ S, eigen n z ∧ (n:ℝ)*(z-E) ∈ Set.Icc (-1:ℝ) 1) := by
  sorry
end OMA.S_mo_163388
