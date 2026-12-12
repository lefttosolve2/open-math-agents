import Mathlib

/-!
# Dirichlet, Neumann and logarithmic-potential eigenvalues

Source: https://mathoverflow.net/questions/250861
Credit: @treybeathard-jpg

The sign convention is Δu = λu. Principal means the largest eigenvalue.
The largest negative eigenvalue of the logarithmic boundary problem is
always at least the Dirichlet principal eigenvalue. Zero is absent from
the logarithmic problem. Its principal eigenvalue is negative when the
logarithmic capacity is at most one and positive when it exceeds one.
The Neumann principal eigenvalue is zero. The statement also treats
the alternative convention of an eigenvalue of smallest modulus.

The boundary condition is encoded with the one-dimensional Hausdorff
measure on the smooth boundary and its outward unit normal. The
logarithmic capacity uses nonatomic probability measures of finite
logarithmic energy, so the value assigned to the kernel on the diagonal
does not affect the infimum. The volume operator acts on the actual
Euclidean L² space. The Green representation, Dirichlet ground-state
regularity and approximation, and equilibrium energy identities are
explicit analytic hypotheses. The companion proof verifies the
weak-derivative comparison, spectral extrema, and reciprocal ordering.
-/

namespace OMA.S_mo_250861

open MeasureTheory Set Filter Module.End
open scoped InnerProductSpace Topology ContDiff Gradient

noncomputable def form {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →L[ℝ] E) (x : E) : ℝ := ⟪T x, x⟫_ℝ

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable abbrev Density (Ω : Set Plane) := Lp ℝ 2 (volume.restrict Ω)

noncomputable def partialCoord (u : Plane → ℝ) (i : Fin 2) (x : Plane) : ℝ :=
  fderiv ℝ u x (EuclideanSpace.single i 1)

noncomputable def laplacian (u : Plane → ℝ) (x : Plane) : ℝ :=
  ∑ i : Fin 2, partialCoord (partialCoord u i) i x

noncomputable def normalDeriv (u : Plane → ℝ) (ν : Plane → Plane) (x : Plane) : ℝ :=
  fderiv ℝ u x (ν x)

noncomputable def logKernel (x y : Plane) : ℝ :=
  -Real.log ‖x - y‖ / (2 * Real.pi)

noncomputable def doubleKernel (ν : Plane → Plane) (x y : Plane) : ℝ :=
  ⟪x - y, ν y⟫_ℝ / ((2 * Real.pi) * ‖x - y‖ ^ 2)

noncomputable def surface (Ω : Set Plane) : Measure Plane :=
  (Measure.hausdorffMeasure 1).restrict (frontier Ω)

def SmoothOuterNormal (Ω : Set Plane) (ν : Plane → Plane) : Prop :=
  ∀ x ∈ frontier Ω,
    ∃ (g : Plane → ℝ) (U : Set Plane), ContDiff ℝ ∞ g ∧ IsOpen U ∧ x ∈ U ∧
      Ω ∩ U = {y ∈ U | g y < 0} ∧
      ∀ y ∈ frontier Ω ∩ U,
        g y = 0 ∧ ∇ g y ≠ 0 ∧ ν y = ‖∇ g y‖⁻¹ • ∇ g y

def Eigenfunction (Ω : Set Plane) (lam : ℝ) (u : Plane → ℝ) : Prop :=
  ContDiff ℝ 1 u ∧ ContDiffOn ℝ 2 u Ω ∧
    (∃ x ∈ Ω, u x ≠ 0) ∧ ∀ x ∈ Ω, laplacian u x = lam * u x

def DirichletSpectrum (Ω : Set Plane) : Set ℝ :=
  {lam | ∃ u, Eigenfunction Ω lam u ∧ ∀ x ∈ frontier Ω, u x = 0}

def NeumannSpectrum (Ω : Set Plane) (ν : Plane → Plane) : Set ℝ :=
  {lam | ∃ u, Eigenfunction Ω lam u ∧ ∀ x ∈ frontier Ω, normalDeriv u ν x = 0}

def NonlocalSpectrum (Ω : Set Plane) (ν : Plane → Plane) : Set ℝ :=
  {lam | ∃ u, Eigenfunction Ω lam u ∧ ∀ x ∈ frontier Ω,
    -u x / 2 + (∫ y, doubleKernel ν x y * u y ∂surface Ω) -
      (∫ y, logKernel x y * normalDeriv u ν y ∂surface Ω) = 0}

noncomputable def chargeEnergy (η : Measure Plane) : ℝ :=
  ∫ z : Plane × Plane, logKernel z.1 z.2 ∂(η.prod η)

noncomputable def conductorEnergy (Ω : Set Plane) : ℝ :=
  sInf {t | ∃ η : Measure Plane, IsProbabilityMeasure η ∧ η (closure Ω)ᶜ = 0 ∧
    (∀ x, η {x} = 0) ∧ Integrable (fun z : Plane × Plane => logKernel z.1 z.2) (η.prod η) ∧
    t = chargeEnergy η}

noncomputable def logCapacity (Ω : Set Plane) : ℝ :=
  Real.exp (-2 * Real.pi * conductorEnergy Ω)

/-- Real tests with compact support contained in the open domain. -/
structure Test (Ω : Set Plane) where
  value : Plane → ℝ
  smooth : ContDiff ℝ ∞ value
  compact : HasCompactSupport value
  support : tsupport value ⊆ Ω
  square_value : MemLp value 2 (volume.restrict Ω)
  square_partial (i : Fin 2) : MemLp (partialCoord value i) 2 (volume.restrict Ω)

noncomputable def Test.asDensity {Ω : Set Plane} (p : Test Ω) : Density Ω :=
  p.square_value.toLp p.value

noncomputable def Test.partialDensity {Ω : Set Plane} (p : Test Ω) (i : Fin 2) : Density Ω :=
  (p.square_partial i).toLp (partialCoord p.value i)

def WeakPartial {Ω : Set Plane} (i : Fin 2) (u v : Density Ω) : Prop :=
  ∀ p : Test Ω, ⟪u, p.partialDensity i⟫_ℝ = -⟪v, p.asDensity⟫_ℝ

/-- Facts about the smooth-domain Dirichlet ground state and logarithmic volume potential.
The Green representation, equilibrium measure and weak-derivative facts are explicit. -/
structure PotentialFacts (Ω : Set Plane) (ν : Plane → Plane)
    (T : Density Ω →L[ℝ] Density Ω) (M : Density Ω →ₗ[ℝ] ℝ) : Prop where
  kernel : ∀ f, T f =ᵐ[volume.restrict Ω] (fun x => ∫ y in Ω, logKernel x y * f y)
  integral_mass : ∀ f, M f = ∫ x in Ω, f x
  symmetric : T.IsSymmetric
  compact : IsCompactOperator T
  green_repr : ∀ lam, lam ∈ NonlocalSpectrum Ω ν ↔ lam ≠ 0 ∧ HasEigenvalue (T : Density Ω →ₗ[ℝ] Density Ω) (-lam⁻¹)
  neumann_identity : ∀ lam u, Eigenfunction Ω lam u →
    (∀ x ∈ frontier Ω, normalDeriv u ν x = 0) →
      0 < (∫ x in Ω, (u x)^2) ∧
      lam * (∫ x in Ω, (u x)^2) =
        -(∫ x in Ω, ∑ i : Fin 2, (partialCoord u i x)^2)
  ground : ∃ κ > 0, IsGreatest (DirichletSpectrum Ω) (-κ) ∧
    ∃ (u : Density Ω) (v a b : Fin 2 → Density Ω), u ≠ 0 ∧
      (∃ p : ℕ → Test Ω,
        Tendsto (fun n => (p n).asDensity) atTop (𝓝 u) ∧
        ∀ i, Tendsto (fun n => (p n).partialDensity i) atTop (𝓝 (v i))) ∧
      (∀ i, WeakPartial i (v i) (a i) ∧ WeakPartial i (T (v i)) (b i)) ∧
      (∑ i, a i) = (-κ) • u ∧ (∑ i, b i) = -u
  zero_mass_nonneg : ∀ f, M f = 0 → 0 ≤ form T f
  unit_mass_lower : ∀ f, M f = 1 → conductorEnergy Ω ≤ form T f
  unit_mass_approx : ∀ ε > 0, ∃ f, M f = 1 ∧ form T f < conductorEnergy Ω + ε

theorem main :
    ∀ (Ω : Set Plane) (_hOpen : IsOpen Ω) (_hBounded : Bornology.IsBounded Ω)
    (_hConnected : SimplyConnectedSpace Ω) (hΩ : Ω.Nonempty)
    (ν : Plane → Plane) (_hSmooth : SmoothOuterNormal Ω ν)
    (T : Density Ω →L[ℝ] Density Ω) (M : Density Ω →ₗ[ℝ] ℝ)
    (F : PotentialFacts Ω ν T M),
    ∃ d β p : ℝ, IsGreatest (DirichletSpectrum Ω) d ∧ IsGreatest (NeumannSpectrum Ω ν) 0 ∧
      IsGreatest {q ∈ NonlocalSpectrum Ω ν | q < 0} β ∧
      IsGreatest (NonlocalSpectrum Ω ν) p ∧
      d ≤ β ∧ β ≤ p ∧ 0 ∉ NonlocalSpectrum Ω ν ∧
      (logCapacity Ω ≤ 1 → p = β) ∧ (1 < logCapacity Ω → 0 < p) ∧
      (∃ s ∈ NonlocalSpectrum Ω ν, ∀ q ∈ NonlocalSpectrum Ω ν, |s| ≤ |q|) ∧
      ∀ s ∈ NonlocalSpectrum Ω ν, (∀ q ∈ NonlocalSpectrum Ω ν, |s| ≤ |q|) → d ≤ s := by
  sorry

end OMA.S_mo_250861
