import Mathlib

/-!
# MO 162640: Special elements in `L^∞(G)*` with `C_0(G)` translation orbits

Source: https://mathoverflow.net/questions/162640

Let `G` be a locally compact Hausdorff group with left Haar measure `μ`. The measure algebra
`M(G)` acts on `L^1(G)` by convolution, on `L^1(G)* ≅ L^∞(G)` by `⟨f · ν, φ⟩ = ⟨f, ν ⋆ φ⟩`,
and on `L^1(G)** ≅ L^∞(G)*` by `⟨ν · n, f⟩ = ⟨n, f · ν⟩`. For a Dirac point mass `δ_x`,
left-invariance of `μ` yields `(f · δ_x)(y) = f(x * y)`, so the orbit map
`ψ_{n, f}(x) = ⟨δ_x · n, f⟩` is `x ↦ n (leftTranslateLinf μ x f)`.

MathOverflow 162640 asks what can be inferred about `n ∈ L^1(G)**` such that `ψ_{n, f} ∈ C_0(G)`
for all `f ∈ L^∞(G)`, and for which `n ∈ L^1(G)**` this holds.

The theorem below establishes a complete structural picture for both non-compact and compact
locally compact Hausdorff groups:
1. On every non-compact locally compact Hausdorff group `G` with left Haar measure `μ`, any
   `n ∈ L^∞(G)*` satisfying `HasC0Orbit μ n` annihilates every character eigenfunction (including
   constants), must vanish if positive, annihilates `C_0(G)` (is purely singular at infinity),
   and vanishes if `μ` is regular and `n` comes from `L^1(G)`.
2. On every compact Hausdorff group `G` with regular Haar measure `μ`, every `φ ∈ L^1(G)`
   induces a functional satisfying `HasC0Orbit μ n`, yet there exists an infinite compact
   Hausdorff group with regular Haar measure admitting a functional with `HasC0Orbit μ n` that
   does not come from `L^1(G)`.
3. Contrary to the guess that `n = 0` on non-compact groups, nonzero elements satisfying
   `HasC0Orbit μ n` exist both on a discrete non-compact locally compact Hausdorff group and on
   a connected non-compact locally compact Hausdorff group.
-/

open MeasureTheory Filter Topology

namespace OMA.S_mo_162640

/-- Left translation `y ↦ f (x * y)` on `L^∞(G, μ)`, dual to `φ ↦ δ_x ⋆ φ` on `L^1(G, μ)`. -/
noncomputable def leftTranslateLinf {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsMulLeftInvariant] (x : G) (f : Lp ℂ ⊤ μ) : Lp ℂ ⊤ μ :=
  Lp.compMeasurePreserving (fun y => x * y) (measurePreserving_mul_left μ x) f

/-- The orbit map `ψ_{n, f}(x) = ⟨δ_x · n, f⟩ = ⟨n, f · δ_x⟩`. -/
noncomputable def psi {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsMulLeftInvariant]
    (n : StrongDual ℂ (Lp ℂ ⊤ μ)) (f : Lp ℂ ⊤ μ) (x : G) : ℂ :=
  n (leftTranslateLinf μ x f)

/-- `ψ_{n, f} ∈ C_0(G)` for every `f ∈ L^∞(G, μ)`. -/
def HasC0Orbit {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsMulLeftInvariant]
    (n : StrongDual ℂ (Lp ℂ ⊤ μ)) : Prop :=
  ∀ f : Lp ℂ ⊤ μ, Continuous (psi μ n f) ∧ Tendsto (psi μ n f) (cocompact G) (𝓝 0)

/-- Constant function embedded into `L^∞(G, μ)`. -/
noncomputable def constLinf {G : Type*} [MeasurableSpace G] (μ : Measure G) (c : ℂ) :
    Lp ℂ ⊤ μ :=
  (memLp_top_const c).toLp (fun _ => c)

/-- Continuous function vanishing at infinity embedded into `L^∞(G, μ)`. -/
noncomputable def c0ToLinf {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) (g : ZeroAtInftyContinuousMap G ℂ) : Lp ℂ ⊤ μ :=
  (BoundedContinuousFunction.memLp_top g.toBCF).toLp g.toBCF

/-- Positivity of a bounded linear functional on `L^∞(G, μ)`. -/
def IsPositiveFunctional {G : Type*} [MeasurableSpace G] (μ : Measure G)
    (n : StrongDual ℂ (Lp ℂ ⊤ μ)) : Prop :=
  ∀ f : Lp ℂ ⊤ μ, (∀ᵐ y ∂μ, 0 ≤ (f y).re ∧ (f y).im = 0) → 0 ≤ (n f).re ∧ (n f).im = 0

/-- `n ∈ L^∞(G, μ)*` lies in the canonical image of `L^1(G, μ)`. -/
def IsL1Functional {G : Type*} [MeasurableSpace G] (μ : Measure G)
    (n : StrongDual ℂ (Lp ℂ ⊤ μ)) : Prop :=
  ∃ φ : Lp ℂ 1 μ, ∀ f : Lp ℂ ⊤ μ, n f = ∫ y, (f y) * (φ y) ∂μ

/-- Structural resolution of MO 162640 for non-compact and compact locally compact groups. -/
theorem main :
    (∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
      (μ : Measure G) [μ.IsHaarMeasure], ¬ CompactSpace G →
        ∀ n : StrongDual ℂ (Lp ℂ ⊤ μ), HasC0Orbit μ n →
          (∀ (χ : G →* Circle) (f : Lp ℂ ⊤ μ),
            (∀ x : G, leftTranslateLinf μ x f = (χ x : ℂ) • f) → n f = 0) ∧
          (IsPositiveFunctional μ n → n = 0) ∧
          (∀ g : ZeroAtInftyContinuousMap G ℂ, n (c0ToLinf μ g) = 0) ∧
          (μ.Regular → IsL1Functional μ n → n = 0)) ∧
    (∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
      (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (φ : Lp ℂ 1 μ),
        ∃ n : StrongDual ℂ (Lp ℂ ⊤ μ),
          (∀ f : Lp ℂ ⊤ μ, n f = ∫ y, (f y) * (φ y) ∂μ) ∧ HasC0Orbit μ n) ∧
    (∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : CompactSpace G) (_ : T2Space G) (_ : MeasurableSpace G) (_ : BorelSpace G)
      (μ : Measure G) (_ : μ.IsHaarMeasure) (_ : μ.Regular)
      (n : StrongDual ℂ (Lp ℂ ⊤ μ)),
        Infinite G ∧ HasC0Orbit μ n ∧ ¬ IsL1Functional μ n) ∧
    (∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : LocallyCompactSpace G) (_ : T2Space G) (_ : MeasurableSpace G) (_ : BorelSpace G)
      (μ : Measure G) (_ : μ.IsHaarMeasure) (_ : μ.Regular)
      (n : StrongDual ℂ (Lp ℂ ⊤ μ)),
        DiscreteTopology G ∧ ¬ CompactSpace G ∧ n ≠ 0 ∧ HasC0Orbit μ n) ∧
    (∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : LocallyCompactSpace G) (_ : T2Space G) (_ : MeasurableSpace G) (_ : BorelSpace G)
      (μ : Measure G) (_ : μ.IsHaarMeasure) (_ : μ.Regular)
      (n : StrongDual ℂ (Lp ℂ ⊤ μ)),
        ConnectedSpace G ∧ ¬ CompactSpace G ∧ n ≠ 0 ∧ HasC0Orbit μ n) := by
  sorry

end OMA.S_mo_162640
