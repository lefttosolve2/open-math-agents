import Mathlib

/-!
# A question for regularity of solutions to wave equation

Source: https://mathoverflow.net/questions/379187
Credit: @bufoproover

Let T > 0, let Ω be a bounded domain with smooth boundary, and let
g belong to L∞(0,T; H¹(∂Ω)). For the wave equation ∂ₜ²u − Δu = 0
on (0,T) × Ω, prescribe u = g on (0,T) × ∂Ω and zero initial
displacement and velocity on Ω. Is there a unique solution in
C¹(0,T; L²(Ω)) ∩ C(0,T; H¹(Ω)), and does its outward normal
derivative belong to L∞(0,T; H⁻¹ᐟ²(∂Ω))? The statement below
formalizes the affirmative assertion.

The domain is nonempty, open, and connected in real Euclidean space of
any positive finite dimension. Smoothness of the boundary is expressed
by a smooth defining function, negative inside and with nonzero gradient
on the frontier. The measures are Lebesgue measure in space and time and
normalized surface Hausdorff measure on the boundary.

Interior H¹ is represented by the closed graph of the value, gradient,
and Dirichlet trace of smooth functions, in the corresponding L² spaces.
The graph norm is equivalent to the H¹ norm. Boundary H¹ is represented
by the closed graph of the value and tangential gradient of smooth
restrictions. The Dirichlet equality holds almost everywhere in time,
as an equality in boundary L².

The wave equation is tested against smooth compactly supported time
tests and zero-trace H¹ spatial tests. Both initial conditions are
right-hand limits in L²(Ω); no endpoint condition is imposed at T.
Time paths are represented on ℝ, but uniqueness compares them only on
(0,T). The weak outward normal derivative is defined by Green's
identity with unrestricted H¹ spatial tests. Its values in
H⁻¹ᐟ²(∂Ω) are represented by continuous linear functionals on H¹(Ω)
that vanish on zero-trace functions, using the quotient trace norm
for H¹ᐟ²(∂Ω). The L∞ conditions mean Bochner essential boundedness.
-/

namespace OMA.S_mo_379187

open Set Filter MeasureTheory
open scoped ContDiff

abbrev Point (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

def SmoothBoundary (Ω : Set (Point n)) : Prop :=
  ∃ ρ : Point n → ℝ, ContDiff ℝ ∞ ρ ∧
    Ω = {x | ρ x < 0} ∧ ∀ x ∈ frontier Ω, gradient ρ x ≠ 0

noncomputable def outwardNormal (Ω : Set (Point n)) (h : SmoothBoundary Ω)
    (x : Point n) : Point n :=
  let ρ : Point n → ℝ := Classical.choose h
  let v := gradient ρ x
  ‖v‖⁻¹ • v

noncomputable def surfaceMeasure (Ω : Set (Point n)) : Measure (Point n) :=
  (Measure.euclideanHausdorffMeasure (n - 1 : ℕ) : Measure (Point n)).restrict
    (frontier Ω)

abbrev DomainJet (Ω : Set (Point n)) :=
  Lp ℝ 2 (volume.restrict Ω) ×
    Lp (Point n) 2 (volume.restrict Ω) × Lp ℝ 2 (surfaceMeasure Ω)

noncomputable def domainHOneSubmodule (Ω : Set (Point n)) :
    Submodule ℝ (DomainJet Ω) :=
  (Submodule.span ℝ {z : DomainJet Ω |
    ∃ f : Point n → ℝ, ContDiff ℝ ∞ f ∧
      ((fun x => z.1 x) =ᵐ[volume.restrict Ω] f) ∧
      ((fun x => z.2.1 x) =ᵐ[volume.restrict Ω] gradient f) ∧
      ((fun x => z.2.2 x) =ᵐ[surfaceMeasure Ω] f)}).topologicalClosure

abbrev DomainHOne (Ω : Set (Point n)) := ↥(domainHOneSubmodule Ω)

abbrev BoundaryJet (Ω : Set (Point n)) :=
  Lp ℝ 2 (surfaceMeasure Ω) × Lp (Point n) 2 (surfaceMeasure Ω)

noncomputable def boundaryHOneSubmodule (Ω : Set (Point n)) (ν : Point n → Point n) :
    Submodule ℝ (BoundaryJet Ω) :=
  (Submodule.span ℝ {z : BoundaryJet Ω |
    ∃ f : Point n → ℝ, ContDiff ℝ ∞ f ∧
      ((fun x => z.1 x) =ᵐ[surfaceMeasure Ω] f) ∧
      ((fun x => z.2 x) =ᵐ[surfaceMeasure Ω]
        (fun x => gradient f x - (inner ℝ (gradient f x) (ν x)) • ν x))}).topologicalClosure

abbrev BoundaryHOne (Ω : Set (Point n)) (ν : Point n → Point n) :=
  ↥(boundaryHOneSubmodule Ω ν)

noncomputable def timeMeasure (T : ℝ) : Measure ℝ :=
  volume.restrict (Ioo 0 T)

abbrev TimeTest (T : ℝ) :=
  TestFunction (⟨Ioo 0 T, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) ℝ ⊤

noncomputable def displacement (Ω : Set (Point n)) (u : ℝ → DomainHOne Ω) :
    ℝ → Lp ℝ 2 (volume.restrict Ω) :=
  fun t => (u t).val.1

noncomputable def wavePair (T : ℝ) (Ω : Set (Point n)) (u : ℝ → DomainHOne Ω)
    (η : TimeTest T) (z : DomainHOne Ω) : ℝ :=
  ∫ t, (η t * inner ℝ (u t).val.2.1 z.val.2.1 -
    deriv (fun s => η s) t * inner ℝ (deriv (displacement Ω u) t) z.val.1)
    ∂(timeMeasure T)

def IsWaveSolution (T : ℝ) (Ω : Set (Point n))
    (g : ℝ → Lp ℝ 2 (surfaceMeasure Ω)) (u : ℝ → DomainHOne Ω) : Prop :=
  ContinuousOn u (Ioo 0 T) ∧
  ContDiffOn ℝ 1 (displacement Ω u) (Ioo 0 T) ∧
  Tendsto (displacement Ω u) (nhdsWithin 0 (Ioo 0 T)) (nhds 0) ∧
  Tendsto (deriv (displacement Ω u)) (nhdsWithin 0 (Ioo 0 T)) (nhds 0) ∧
  ((fun t => (u t).val.2.2) =ᵐ[timeMeasure T] g) ∧
  ∀ (η : TimeTest T) (z : DomainHOne Ω), z.val.2.2 = 0 → wavePair T Ω u η z = 0

def HasBoundedNormalTrace (T : ℝ) (Ω : Set (Point n)) (u : ℝ → DomainHOne Ω) :
    Prop :=
  ∃ q : ℝ → (DomainHOne Ω →L[ℝ] ℝ),
    MemLp q ⊤ (timeMeasure T) ∧
    (∀ᵐ t ∂(timeMeasure T), ∀ z : DomainHOne Ω, z.val.2.2 = 0 → q t z = 0) ∧
    ∀ (η : TimeTest T) (z : DomainHOne Ω),
      wavePair T Ω u η z = ∫ t, (η t * q t z) ∂(timeMeasure T)

theorem main :
    ∀ (n : ℕ), 0 < n →
    ∀ (T : ℝ), 0 < T →
    ∀ (Ω : Set (Point n)), IsOpen Ω → IsConnected Ω → Bornology.IsBounded Ω →
    ∀ (h : SmoothBoundary Ω) (g : ℝ → BoundaryHOne Ω (outwardNormal Ω h)),
      MemLp g ⊤ (timeMeasure T) →
      ∃ u : ℝ → DomainHOne Ω,
        IsWaveSolution T Ω (fun t => (g t).val.1) u ∧
        (∀ v : ℝ → DomainHOne Ω,
          IsWaveSolution T Ω (fun t => (g t).val.1) v → EqOn v u (Ioo 0 T)) ∧
        HasBoundedNormalTrace T Ω u := by
  sorry

end OMA.S_mo_379187
