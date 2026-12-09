import Mathlib

/-!
# Measure of points with small neighborhood in convex bodies

Source: https://mathoverflow.net/questions/157597 (Nico Döttling).
Credit: @Namedx2

We use the probability formulation in the question. The first two coordinates
are displayed separately. The ambient dimension is `d + 2`, which covers every
dimension relevant to the asymptotic question. Negligible has its usual
cryptographic meaning (eventually smaller than every inverse polynomial).
The proposed bound is allowed to depend on both the body family and the noise
scale. Negligibility of the bad fraction is equivalent to existence of a
negligible strict upper bound.
-/

namespace OMA.S_mo_157597

open Set Filter MeasureTheory ProbabilityTheory

abbrev Space (d : ℕ) := (ℝ × ℝ) × (Fin d → ℝ)

def dimension (d : ℕ) : ℝ := (d : ℝ) + 2

/-- The closed Euclidean unit ball about the indicated center, in coordinates. -/
def unitBall {d : ℕ} (c : Space d) : Set (Space d) :=
  {x | (x.1.1 - c.1.1)^2 + (x.1.2 - c.1.2)^2 + ∑ i, (x.2 i - c.2 i)^2 ≤ 1}

def FatBody {d : ℕ} (K : Set (Space d)) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ ∃ c, unitBall c ⊆ K

/-- Independent standard normal coordinates. Scaling by σ gives variance σ². -/
noncomputable def noise (d : ℕ) : Measure (Space d) :=
  ((gaussianReal 0 1).prod (gaussianReal 0 1)).prod
    (Measure.pi (fun _ : Fin d => gaussianReal 0 1))

noncomputable def localMass {d : ℕ} (K : Set (Space d)) (σ : ℝ) (y : Space d) : ℝ :=
  (noise d).real {g | y + σ • g ∈ K}

noncomputable def badFraction {d : ℕ} (K : Set (Space d)) (σ γ : ℝ) : ℝ :=
  volume.real {y | y ∈ K ∧ localMass K σ y < γ} / volume.real K

def Negligible (f : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, ∀ᶠ d in atTop, f d * dimension d ^ k < 1

/-- Does every fat convex body family at scale O(1/n) admit a non-negligible
threshold with negligible uniform measure of exceptional starting points? -/
theorem main :
    ∀ (K : (d : ℕ) → Set (Space d)), (∀ d, FatBody (K d)) →
    ∀ (σ : ℕ → ℝ), (∀ d, 0 < σ d) →
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ d in atTop, σ d ≤ C / dimension d) →
    ∃ γ : ℕ → ℝ, (∀ d, 0 < γ d ∧ γ d ≤ 1) ∧ ¬ Negligible γ ∧
      Negligible (fun d => badFraction (K d) (σ d) (γ d)) := by
  sorry

end OMA.S_mo_157597
