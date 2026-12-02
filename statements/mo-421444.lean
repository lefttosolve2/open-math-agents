import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conditional gradient on an Aumann integral

Source: https://mathoverflow.net/questions/421444/convex-optimization-over-compact-sets-defined-as-aumann-set-valued-integrals

For a measurable integrable family of finite polytope generators, minimizing
a linear functional over the integral is achieved by integrating a
pointwise minimizing generator. This constructs the linear oracle for the
source's example when its fixed convex set is a finite polytope.

At step t, use step size 2/(t+2). The ordinary Lipschitz-gradient descent
inequality and convex supporting inequality imply a 1/t objective bound.
The general rate also allows a linear oracle error of c/(t+2).
-/

open MeasureTheory Set

namespace AumannFrankWolfe

noncomputable section

def step (t : ℕ) : ℝ := 2/((t:ℝ)+2)

def mix {E : Type*} [Add E] [SMul ℝ E] (x s : E) (γ : ℝ) : E :=
  (1-γ) • x + γ • s

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]

def values (root : Ω → E) (others : List (Ω → E)) (ω : Ω) : Set E :=
  {x | ∃ f ∈ root :: others, f ω = x}

def aumann (μ : Measure Ω) (root : Ω → E) (others : List (Ω → E)) : Set E :=
  { x | ∃ f : Ω → E, Integrable f μ ∧
      (∀ᵐ ω ∂μ, f ω ∈ convexHull ℝ (values root others ω)) ∧
      (∫ ω, f ω ∂μ) = x }

def better (ℓ : E →L[ℝ] ℝ) (first second : Ω → E) (ω : Ω) : E :=
  if ℓ (second ω) ≤ ℓ (first ω) then second ω else first ω

def selectMin (ℓ : E →L[ℝ] ℝ) (first : Ω → E) : List (Ω → E) → Ω → E
  | [] => first
  | next :: rest => selectMin ℓ (better ℓ first next) rest

def iterate (μ : Measure Ω) (root : Ω → E) (others : List (Ω → E))
    (gradient : E → E →L[ℝ] ℝ) (start : E) : ℕ → E
  | 0 => start
  | n+1 =>
    let x := iterate μ root others gradient start n
    let s := ∫ ω, selectMin (gradient x) root others ω ∂μ
    mix x s (step n)

end

end AumannFrankWolfe

namespace OMA.S_mo_421444

open AumannFrankWolfe

theorem main :
    (∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (K : Set E) (convex : Convex ℝ K)
    (f : E → ℝ) (gradient : E → E →L[ℝ] ℝ) (L D c : ℝ) (l0 : 0 ≤ L) (c0 : 0 ≤ c)
    (diam : ∀ x ∈ K, ∀ y ∈ K, ‖y-x‖ ≤ D)
    (support : ∀ x ∈ K, ∀ y ∈ K, f x + gradient x (y-x) ≤ f y)
    (smooth : ∀ x ∈ K, ∀ y ∈ K, f y ≤ f x + gradient x (y-x) + L/2*‖y-x‖^2)
    (x s : ℕ → E) (initial : x 0 ∈ K) (sOK : ∀ t, s t ∈ K)
    (oracle : ∀ t z, z ∈ K → gradient (x t) (s t) ≤ gradient (x t) z+c/((t:ℝ)+2))
    (update : ∀ t, x (t+1) = mix (x t) (s t) (step t)),
      (∀ t, x t ∈ K) ∧
    ∀ opt ∈ K, ∀ t, f (x (t+1))-f opt ≤ 2*(L*D^2+c)/((t:ℝ)+3)) ∧
    (∀ (Ω E : Type*) [MeasurableSpace Ω] [NormedAddCommGroup E]
      [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
      (μ : Measure Ω) (root : Ω → E) (others : List (Ω → E))
    (hroot : Measurable root ∧ Integrable root μ)
    (good : ∀ v ∈ others, Measurable v ∧ Integrable v μ)
    (ℓ : E →L[ℝ] ℝ),
      let s := ∫ ω, selectMin ℓ root others ω ∂μ
    s ∈ aumann μ root others ∧ ∀ x ∈ aumann μ root others, ℓ s ≤ ℓ x) ∧
    (∀ (Ω E : Type*) [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
      (μ : Measure Ω) (root : Ω → E) (others : List (Ω → E))
    (width : Ω → ℝ) (wi : Integrable width μ)
    (wbound : ∀ᵐ ω ∂μ, ∀ a ∈ convexHull ℝ (values root others ω),
      ∀ b ∈ convexHull ℝ (values root others ω), ‖b-a‖ ≤ width ω),
      ∀ a ∈ aumann μ root others, ∀ b ∈ aumann μ root others,
      ‖b-a‖ ≤ ∫ ω, width ω ∂μ) ∧
    (∀ (Ω E : Type*) [MeasurableSpace Ω] [NormedAddCommGroup E]
      [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
      (μ : Measure Ω) (root : Ω → E) (others : List (Ω → E))
    (hroot : Measurable root ∧ Integrable root μ)
    (good : ∀ v ∈ others, Measurable v ∧ Integrable v μ)
    (f : E → ℝ) (gradient : E → E →L[ℝ] ℝ) (L D : ℝ) (l0 : 0 ≤ L)
    (diam : ∀ x ∈ aumann μ root others, ∀ y ∈ aumann μ root others, ‖y-x‖ ≤ D)
    (support : ∀ x ∈ aumann μ root others, ∀ y ∈ aumann μ root others,
      f x + gradient x (y-x) ≤ f y)
    (smooth : ∀ x ∈ aumann μ root others, ∀ y ∈ aumann μ root others,
      f y ≤ f x + gradient x (y-x) + L/2*‖y-x‖^2)
    (x0 : E) (initial : x0 ∈ aumann μ root others),
      let x := iterate μ root others gradient x0
    (∀ t, x t ∈ aumann μ root others) ∧
    ∀ opt ∈ aumann μ root others, ∀ t, f (x (t+1))-f opt ≤ 2*L*D^2/((t:ℝ)+3)) := by
  sorry

end OMA.S_mo_421444
