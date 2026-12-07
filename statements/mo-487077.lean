import Mathlib.Analysis.Distribution.Sobolev
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Dynamics of Coulomb potential

Source: https://mathoverflow.net/questions/487077

Consider the self-adjoint Coulomb Hamiltonian `H = -Δ + 1 / |x|` on `L²(ℝ³)` with domain `H²(ℝ³)`
and momentum operator `p = -i∇` with domain `H¹(ℝ³)`, generating the strongly continuous unitary
evolution `U(t) = exp(-i H t)`. For every `t ∈ ℝ`, is the Heisenberg Coulomb force integral
`∫_0^t e^{iHs} (x / |x|^3) e^{-iHs} ds` defined on `D(p)` and relatively bounded with respect to
`p`?
-/

noncomputable section

namespace OMA.S_mo_487077

open scoped BigOperators

/-- Three-dimensional Euclidean space `ℝ³`. -/
abbrev Space3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The Hilbert space `L²(ℝ³, ℂ)` with respect to Lebesgue measure. -/
abbrev L2Space : Type :=
  MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure Space3)

/-- The `j`-th standard orthonormal basis vector of `ℝ³`. -/
def stdBasis (j : Fin 3) : Space3 := EuclideanSpace.single j 1

/-- Distributional action of the `j`-th momentum component `p_j = -i ∂_j` on `L²(ℝ³)`:
`w = p_j u` iff `⟪φ, w⟫ = ⟪-i ∂_j φ, u⟫` for every complex Schwartz test function `φ`. -/
def HasMomentum (j : Fin 3) (u w : L2Space) : Prop :=
  ∀ φ : SchwartzMap Space3 ℂ,
    ∫ x : Space3, starRingEnd ℂ (φ x) * w x =
      ∫ x : Space3,
        starRingEnd ℂ (-Complex.I * LineDeriv.lineDerivOp (stdBasis j) φ x) * u x

/-- Membership in the momentum domain `D(p) = H¹(ℝ³)`. -/
def InMomentumDomain (u : L2Space) : Prop :=
  ∀ j : Fin 3, ∃ w : L2Space, HasMomentum j u w

/-- Membership in the second Sobolev space `D(H) = H²(ℝ³)`. -/
def InSobolevH2 (u : L2Space) : Prop :=
  ∃ (w : Fin 3 → L2Space) (w2 : Fin 3 → Fin 3 → L2Space),
    (∀ j : Fin 3, HasMomentum j u (w j)) ∧
    (∀ j k : Fin 3, HasMomentum k (w j) (w2 j k))

/-- Graph of the Coulomb Hamiltonian `H = -Δ + 1 / |x| = ∑_j p_j² + |x|⁻¹` on `D(H) = H²(ℝ³)`. -/
def HasCoulombHamiltonian (u h : L2Space) : Prop :=
  ∃ (w : Fin 3 → L2Space) (w2 : Fin 3 → Fin 3 → L2Space) (v : L2Space),
    (∀ j : Fin 3, HasMomentum j u (w j)) ∧
    (∀ j k : Fin 3, HasMomentum k (w j) (w2 j k)) ∧
    (v =ᵐ[MeasureTheory.volume] fun x : Space3 => ((‖x‖⁻¹ : ℝ) : ℂ) * u x) ∧
    h = (∑ j : Fin 3, w2 j j) + v

/-- `U(t) = exp(-i H t)` is a strongly continuous unitary one-parameter group on `L²(ℝ³)`
whose Stone generator is `-i H`. -/
def IsCoulombEvolution (U : ℝ → L2Space ≃ₗᵢ[ℂ] L2Space) : Prop :=
  U 0 = LinearIsometryEquiv.refl ℂ L2Space ∧
  (∀ s t : ℝ, U (s + t) = (U t).trans (U s)) ∧
  (∀ u : L2Space, Continuous (fun t : ℝ => U t u)) ∧
  (∀ u h : L2Space,
    Filter.Tendsto (fun t : ℝ => ((t : ℂ)⁻¹) • (U t u - u))
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds ((-Complex.I) • h)) ↔
    HasCoulombHamiltonian u h)

/-- Spatial integrand `conj((e^{-iHs} φ)(x)) * (x_j / |x|^3) * (e^{-iHs} u)(x)` of the matrix
element `⟪φ, e^{iHs} (x_j / |x|^3) e^{-iHs} u⟫`. -/
def coulombForceIntegrand (U : ℝ → L2Space ≃ₗᵢ[ℂ] L2Space)
    (j : Fin 3) (φ u : L2Space) (s : ℝ) (x : Space3) : ℂ :=
  starRingEnd ℂ (U s φ x) * ((x j / ‖x‖ ^ 3 : ℝ) : ℂ) * U s u x

/-- Action `q = (∫_0^t e^{iHs} (x_j / |x|^3) e^{-iHs} ds) u` in `L²(ℝ³)`, characterized against
every test vector `φ ∈ D(H) = H²(ℝ³)` with absolute spatial and temporal integrability. -/
def HasCoulombForceIntegral (U : ℝ → L2Space ≃ₗᵢ[ℂ] L2Space)
    (t : ℝ) (j : Fin 3) (u q : L2Space) : Prop :=
  ∀ φ : L2Space, InSobolevH2 φ →
    (∀ s ∈ Set.uIcc (0 : ℝ) t,
      MeasureTheory.Integrable (coulombForceIntegrand U j φ u s) MeasureTheory.volume) ∧
    IntervalIntegrable
      (fun s : ℝ => ∫ x : Space3, coulombForceIntegrand U j φ u s x)
      MeasureTheory.volume 0 t ∧
    inner ℂ φ q =
      ∫ s in (0 : ℝ)..t, ∫ x : Space3, coulombForceIntegrand U j φ u s x

/-- The vector operator `K(t) = ∫_0^t e^{iHs} (x / |x|^3) e^{-iHs} ds` is defined on all of
`D(p)` and relatively bounded with respect to the momentum operator `p = -i∇`. -/
def IsRelativelyMomentumBounded (U : ℝ → L2Space ≃ₗᵢ[ℂ] L2Space) (t : ℝ) : Prop :=
  (∀ u : L2Space, InMomentumDomain u →
    ∀ j : Fin 3, ∃ q : L2Space, HasCoulombForceIntegral U t j u q) ∧
  ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
    ∀ (u : L2Space) (pu q : Fin 3 → L2Space),
      (∀ j : Fin 3, HasMomentum j u (pu j)) →
      (∀ j : Fin 3, HasCoulombForceIntegral U t j u (q j)) →
      Real.sqrt (∑ j : Fin 3, ‖q j‖ ^ 2) ≤
        a * Real.sqrt (∑ j : Fin 3, ‖pu j‖ ^ 2) + b * ‖u‖

theorem main :
    (∃ U : ℝ → L2Space ≃ₗᵢ[ℂ] L2Space, IsCoulombEvolution U) ∧
    ∀ U : ℝ → L2Space ≃ₗᵢ[ℂ] L2Space, IsCoulombEvolution U →
      ∀ t : ℝ, IsRelativelyMomentumBounded U t := by
  sorry

end OMA.S_mo_487077
