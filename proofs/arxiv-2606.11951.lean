import OMAStatements.S_arxiv_2606_11951
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.ContinuousMap.Weierstrass

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal Real

namespace Arxiv260611951

/-! ## Section 1: Core Definitions on `L^2(0, 1)` -/

/-- Lebesgue measure restricted to the open unit interval `(0, 1)`. -/
noncomputable abbrev unitMeasure : Measure ℝ :=
  volume.restrict (Ioo (0 : ℝ) 1)

/-- The real separable Hilbert space `L^2(0, 1)` with its canonical Borel measurable structure. -/
def L2Unit : Type :=
  Lp ℝ 2 unitMeasure

noncomputable instance instNormedAddCommGroupL2Unit : NormedAddCommGroup L2Unit :=
  inferInstanceAs (NormedAddCommGroup (Lp ℝ 2 unitMeasure))

noncomputable instance instInnerProductSpaceL2Unit : InnerProductSpace ℝ L2Unit :=
  inferInstanceAs (InnerProductSpace ℝ (Lp ℝ 2 unitMeasure))

instance instCompleteSpaceL2Unit : CompleteSpace L2Unit :=
  Lp.instCompleteSpace (α := ℝ) (E := ℝ) (p := 2) (μ := unitMeasure) (hp := ⟨one_le_two⟩)

noncomputable instance instMeasurableSpaceL2Unit : MeasurableSpace L2Unit :=
  borel L2Unit

instance instBorelSpaceL2Unit : BorelSpace L2Unit :=
  ⟨rfl⟩

/-- Order-preserving equivalence identifying `L2Unit` with `Lp ℝ 2 unitMeasure`. -/
def ofLp (z : Lp ℝ 2 unitMeasure) : L2Unit := z

/-- Underlying `Lp ℝ 2 unitMeasure` element of `z : L2Unit`. -/
def toLp (z : L2Unit) : Lp ℝ 2 unitMeasure := z

/-- Canonical projection of a function `f : ℝ → ℝ` to `L^2(0, 1)`, returning `0` outside `L^2`. -/
noncomputable def toL2Unit (f : ℝ → ℝ) : L2Unit :=
  @dite L2Unit (MemLp f 2 unitMeasure) (Classical.propDecidable _)
    (fun hf => ofLp (hf.toLp f)) (fun _ => 0)

/-- Covariance kernel `min(s, t) - s * t` of the standard Brownian bridge on `[0, 1]`. -/
def bridgeCov (s t : ℝ) : ℝ :=
  min s t - s * t

/-- A standard Brownian bridge on `[0, 1]`: a probability space carrying a measurable process with
continuous paths vanishing at `0` and `1` and centered Gaussian finite-dimensional distributions of
covariance `bridgeCov s t = min(s, t) - s * t`. -/
def IsBrownianBridgeProcess {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (β : Ω → ℝ → ℝ) : Prop :=
  IsProbabilityMeasure P ∧
    (∀ ω, ContinuousOn (β ω) (Icc 0 1) ∧ β ω 0 = 0 ∧ β ω 1 = 0) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, Measurable (fun ω => β ω t)) ∧
    ∀ (m : ℕ) (c : Fin m → ℝ) (t : Fin m → ℝ), (∀ i, t i ∈ Icc (0 : ℝ) 1) →
      P.map (fun ω => ∑ i, c i * β ω (t i)) =
        gaussianReal 0 (∑ i, ∑ j, c i * c j * bridgeCov (t i) (t j)).toNNReal

/-- A Borel probability measure on `L^2(0, 1)` is the law of the standard Brownian bridge if it is
the pushforward of a standard Brownian bridge process. -/
def IsBrownianBridgeLaw (μ : Measure L2Unit) : Prop :=
  ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) (β : Ω → ℝ → ℝ),
    @IsBrownianBridgeProcess Ω mΩ P β ∧
    μ = @Measure.map Ω L2Unit mΩ instMeasurableSpaceL2Unit (fun ω => toL2Unit (β ω)) P

/-- A Borel probability measure on `L^2(0, 1)` is the law `μ^{|β|}` of the reflected Brownian bridge
on `[0, 1]` if it is the pushforward of `x ↦ |β_x|` for a standard Brownian bridge `β`. -/
def IsReflectedBrownianBridgeLaw (μ : Measure L2Unit) : Prop :=
  ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) (β : Ω → ℝ → ℝ),
    @IsBrownianBridgeProcess Ω mΩ P β ∧
    μ = @Measure.map Ω L2Unit mΩ instMeasurableSpaceL2Unit
      (fun ω => toL2Unit (fun x => |β ω x|)) P

/-- An independent `d`-tuple of standard Brownian bridges on `[0, 1]`, characterized by continuous
paths vanishing at `0` and `1` and joint centered Gaussian law with diagonal covariance
`δ_{r, r'} * bridgeCov s t`. -/
def IsIndepBrownianBridgeTuple (d : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (B : Fin d → Ω → ℝ → ℝ) : Prop :=
  IsProbabilityMeasure P ∧
    (∀ r ω, ContinuousOn (B r ω) (Icc 0 1) ∧ B r ω 0 = 0 ∧ B r ω 1 = 0) ∧
    (∀ r, ∀ t ∈ Icc (0 : ℝ) 1, Measurable (fun ω => B r ω t)) ∧
    ∀ (m : ℕ) (c : Fin d → Fin m → ℝ) (t : Fin m → ℝ), (∀ i, t i ∈ Icc (0 : ℝ) 1) →
      P.map (fun ω => ∑ r, ∑ i, c r i * B r ω (t i)) =
        gaussianReal 0
          (∑ r, ∑ i, ∑ j, c r i * c r j * bridgeCov (t i) (t j)).toNNReal

/-- Euclidean radial profile `x ↦ sqrt(∑_{r < d} B_r(x)^2)` of a `d`-tuple of paths. -/
noncomputable def radialPath {d : ℕ} {Ω : Type*} (B : Fin d → Ω → ℝ → ℝ) (ω : Ω) (x : ℝ) : ℝ :=
  Real.sqrt (∑ r : Fin d, (B r ω x) ^ 2)

/-- The law `μ^{(d)}` on `L^2(0, 1)` of the `d`-dimensional Bessel bridge on `[0, 1]`, realized as
the Euclidean norm of `d` independent standard Brownian bridges (`d = 1` recovers `μ^{|β|}`). -/
def IsBesselBridgeLaw (d : ℕ) (μ : Measure L2Unit) : Prop :=
  ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) (B : Fin d → Ω → ℝ → ℝ),
    @IsIndepBrownianBridgeTuple d Ω mΩ P B ∧
    μ = @Measure.map Ω L2Unit mΩ instMeasurableSpaceL2Unit
      (fun ω => toL2Unit (radialPath B ω)) P

/-- `g ∈ C_b^1(ℝ^k)`: continuously differentiable with bounded values and bounded first
derivative. -/
def IsC1Bounded (k : ℕ) (g : (Fin k → ℝ) → ℝ) : Prop :=
  ContDiff ℝ 1 g ∧ (∃ C : ℝ, ∀ x, |g x| ≤ C) ∧ (∃ C : ℝ, ∀ x, ‖fderiv ℝ g x‖ ≤ C)

/-- `g ∈ C_b^∞(ℝ^k)`: smooth with bounded iterated derivatives of every order `m : ℕ`. -/
def IsSmoothBounded (k : ℕ) (g : (Fin k → ℝ) → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) g ∧ ∀ m : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ m g x‖ ≤ C

/-- Smooth cylinder test functionals `FC_b^1(L^2(0, 1))` of the form
`F(z) = g((η_1, z)_{L^2}, ..., (η_k, z)_{L^2})` with `g ∈ C_b^1(ℝ^k)` and `η_i ∈ L^2(0, 1)`. -/
def IsCylinderFCb1 (F : L2Unit → ℝ) : Prop :=
  ∃ (k : ℕ) (g : (Fin k → ℝ) → ℝ) (η : Fin k → L2Unit),
    IsC1Bounded k g ∧ ∀ z, F z = g (fun i => inner ℝ (η i) z)

/-- Smooth cylinder test functionals `FC_b^∞(L^2(0, 1))` of the form
`F(z) = g((η_1, z)_{L^2}, ..., (η_k, z)_{L^2})` with `g ∈ C_b^∞(ℝ^k)` and `η_i ∈ L^2(0, 1)`. -/
def IsCylinderFCbSmooth (F : L2Unit → ℝ) : Prop :=
  ∃ (k : ℕ) (g : (Fin k → ℝ) → ℝ) (η : Fin k → L2Unit),
    IsSmoothBounded k g ∧ ∀ z, F z = g (fun i => inner ℝ (η i) z)

/-- Test shifts `h ∈ C_c^2(0, 1)`: `C^2` on `ℝ` with compact support contained in `(0, 1)`. -/
def IsCompactlySupportedC2 (h : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 h ∧ HasCompactSupport h ∧ tsupport h ⊆ Ioo 0 1

/-- Test shifts `h ∈ C_c^∞(0, 1)`: `C^∞` on `ℝ` with compact support contained in `(0, 1)`. -/
def IsCompactlySupportedSmooth (h : ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) h ∧ HasCompactSupport h ∧ tsupport h ⊆ Ioo 0 1

/-- Classical Dirichlet Laplacian test functions `D_0^2[0, 1]`: functions admitting a `C^2`
extension to `ℝ` that vanish at the endpoints `0` and `1` (contains both `C_c^2(0, 1)` and all
Dirichlet eigenfunctions `x ↦ sqrt 2 * sin(k * π * x)`). -/
def IsDirichletDomainC2 (h : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 h ∧ h 0 = 0 ∧ h 1 = 0

/-- The integration-by-parts boundary functional
`Λ_h^μ(F) = E_μ[∂_h F] + E_μ[F * (h'', ·)_{L^2(0, 1)}]` associated to a Borel probability measure
`μ` on `L^2(0, 1)`, a shift direction `h`, and a functional `F : L^2(0, 1) → ℝ`. -/
noncomputable def ibpfBoundary (μ : Measure L2Unit) (h : ℝ → ℝ) (F : L2Unit → ℝ) : ℝ :=
  (∫ z, fderiv ℝ F z (toL2Unit h) ∂μ) +
    ∫ z, F z * inner ℝ (toL2Unit (iteratedDeriv 2 h)) z ∂μ

/-- A Borel probability measure `μ` on `L^2(0, 1)` admits a bounded-variation `H'`-valued Borel
vector-measure representation of its integration-by-parts boundary functional (in the sense of
Grothaus and Renner, `arXiv:2606.11951`, Section 1) if there exist a real Hilbert space `H`, an
injective continuous linear embedding `j : H →L[ℝ] L^2(0, 1)` with dense range containing
`C_c^∞(0, 1)`, and an `H'`-valued Borel vector measure `V` on `L^2(0, 1)` of finite total
variation such that `Λ_h^μ(F) = ⟨u, ∫_{L^2(0, 1)} F dV⟩` for all `h ∈ C_c^∞(0, 1)` with
`j u = toL2Unit h` and all `F ∈ FC_b^1(L^2(0, 1))`. -/
def HasBVVectorMeasureRep (μ : Measure L2Unit) : Prop :=
  ∃ (H : Type) (instN : NormedAddCommGroup H),
    letI : NormedAddCommGroup H := instN
    ∃ (instI : InnerProductSpace ℝ H) (_ : CompleteSpace H),
      letI : InnerProductSpace ℝ H := instI
      ∃ (j : H →L[ℝ] L2Unit) (V : VectorMeasure L2Unit (StrongDual ℝ H)),
        Function.Injective j ∧ DenseRange j ∧
          (∀ h : ℝ → ℝ, IsCompactlySupportedSmooth h → toL2Unit h ∈ range j) ∧
          IsFiniteMeasure (VectorMeasure.variation (V := StrongDual ℝ H) V) ∧
          ∀ (h : ℝ → ℝ) (u : H), IsCompactlySupportedSmooth h → j u = toL2Unit h →
            ∀ F : L2Unit → ℝ, IsCylinderFCb1 F →
              ibpfBoundary μ h F = (∫ᵛ z, F z ∂•V) u

/-- Scalar finite signed Borel measure representability of `F ↦ Λ_h^μ(F)` on `FC_b^∞(L^2(0, 1))`,
written via a difference `ν⁺ - ν⁻` of finite Borel measures on `L^2(0, 1)`. -/
def HasSignedMeasureRep (μ : Measure L2Unit) (h : ℝ → ℝ) : Prop :=
  ∃ νPos νNeg : Measure L2Unit, IsFiniteMeasure νPos ∧ IsFiniteMeasure νNeg ∧
    ∀ F : L2Unit → ℝ, IsCylinderFCbSmooth F →
      ibpfBoundary μ h F = (∫ z, F z ∂νPos) - ∫ z, F z ∂νNeg

/-- An `H'`-valued Borel vector measure `V` on `L^2(0, 1)` has bounded Bartle-Dunford-Schwartz
semivariation if for every `u : H` the scalar set function `B ↦ V B u` is the difference of two
finite Borel measures (equivalently `sup_{B ∈ B(L^2)} ‖V B‖ < ∞`). -/
def HasFiniteSemivariation {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (V : VectorMeasure L2Unit (StrongDual ℝ H)) : Prop :=
  ∀ u : H, ∃ νPos νNeg : Measure L2Unit, IsFiniteMeasure νPos ∧ IsFiniteMeasure νNeg ∧
    ∀ B : Set L2Unit, MeasurableSet B → V B u = νPos.real B - νNeg.real B

/-- Predicate asserting that `F : L^2(0, 1) → ℝ` has `α`-Holder norm at most `C` on `L^2(0, 1)`:
`|F z| ≤ C` and `|F z₁ - F z₂| ≤ C * ‖z₁ - z₂‖ ^ α` for all `z, z₁, z₂ ∈ L^2(0, 1)`. -/
def HasHolderBoundL2 (α C : ℝ) (F : L2Unit → ℝ) : Prop :=
  (∀ z, |F z| ≤ C) ∧ ∀ z₁ z₂, |F z₁ - F z₂| ≤ C * ‖z₁ - z₂‖ ^ α

/-- Predicate that `z : L^2(0, 1)` admits a continuous representative `f` on `[0, 1]` vanishing at
`0` and `1` (the subspace `[C_0[0, 1]] ⊂ L^2(0, 1)` of Grothaus and Renner). -/
def HasC0Representative (z : L2Unit) (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Icc 0 1) ∧ f 0 = 0 ∧ f 1 = 0 ∧ z = toL2Unit f

/-- Supremum-norm open ball `{z ∈ [C_0[0, 1]] : ∀ x ∈ [0, 1], |z̄(x) - f(x)| < r}` inside
`L^2(0, 1)`, used to characterize the `(C_0[0, 1], ‖·‖_∞)`-supports of the Grothaus-Renner
total-variation measures `‖σ^{(a)}‖` and `‖ν‖` (`arXiv:2606.11951`, Lemma 5.23 and Remark 5.28). -/
def c0SupBall (f : ℝ → ℝ) (r : ℝ) : Set L2Unit :=
  {z : L2Unit | ∃ g : ℝ → ℝ, HasC0Representative z g ∧ ∀ x ∈ Icc (0 : ℝ) 1, |g x - f x| < r}

/-- The interior-zero-hit set `{z ∈ [C_0[0, 1]] : ∃ a ∈ (0, 1), z̄(a) = 0}` inside `L^2(0, 1)`, a
proper dense subset of `(C_0[0, 1], ‖·‖_∞)` on which `‖ν‖` concentrates while having full
`(C_0[0, 1], ‖·‖_∞)`-support. -/
def c0InteriorZeroSet : Set L2Unit :=
  {z : L2Unit | ∃ g : ℝ → ℝ, HasC0Representative z g ∧ ∃ a ∈ Ioo (0 : ℝ) 1, g a = 0}

/-- Smooth compactly supported symmetric bump `u ↦ φ_1(1 + u) * φ_1(1 - u)` on `(-1, 1)`, equal to
`1` at `0`, built from `Real.smoothTransition`. -/
noncomputable def stdBump (u : ℝ) : ℝ :=
  Real.smoothTransition (1 + u) * Real.smoothTransition (1 - u)

/-- Positive normalizing integral `∫ u : ℝ, stdBump u` of `stdBump`. -/
noncomputable def stdBumpMass : ℝ :=
  ∫ u : ℝ, stdBump u

/-- Unit-mass smooth mollifier `ρ_{a, δ}(x) = (δ * stdBumpMass)⁻¹ * stdBump ((x - a) / δ)` centered
at `a` with support in `[a - δ, a + δ]`. -/
noncomputable def mollifier (a δ x : ℝ) : ℝ :=
  if 0 < δ then (δ * stdBumpMass)⁻¹ * stdBump ((x - a) / δ) else 0

/-- Smooth multipoint boundary cylinder probe
`F_{S, η, δ}(z) = ∏_{a ∈ S} φ_1((ρ_{a, δ}, z)_{L^2(0, 1)} / η)` in `FC_b^∞(L^2(0, 1))`, taking
values in `[0, 1]` everywhere on `L^2(0, 1)`. -/
noncomputable def multipointProbe (S : Finset ℝ) (η δ : ℝ) (z : L2Unit) : ℝ :=
  ∏ a ∈ S, Real.smoothTransition (inner ℝ (toL2Unit (mollifier a δ)) z / η)

/-- Point-positivity density `ρ^a(z) = 1_{[0, ∞)}(z̄_a)` for `z ∈ [C_0[0, 1]]` (extended by `0`
outside `[C_0[0, 1]]`), from Grothaus and Renner, `arXiv:2606.11951`, Abstract and Section 1. -/
noncomputable def rhoPoint (a : ℝ) (z : L2Unit) : ℝ :=
  @dite ℝ (∃ f : ℝ → ℝ, HasC0Representative z f) (Classical.propDecidable _)
    (fun h => if 0 ≤ Classical.choose h a then 1 else 0) (fun _ => 0)

/-- Occupation-time density `ρ(z) = ∫_0^1 1_{[0, ∞)}(z̄_x) dx` for `z ∈ [C_0[0, 1]]` (extended by
`0` outside `[C_0[0, 1]]`), from Grothaus and Renner, `arXiv:2606.11951`, Abstract and Section 1. -/
noncomputable def rhoOccupation (z : L2Unit) : ℝ :=
  @dite ℝ (∃ f : ℝ → ℝ, HasC0Representative z f) (Classical.propDecidable _)
    (fun h => (volume (Ioo (0 : ℝ) 1 ∩ {x : ℝ | 0 ≤ Classical.choose h x})).toReal)
    (fun _ => 0)

/-- The `C_b^1(L^2(0, 1))` class: bounded Fréchet-differentiable functionals with continuous and
bounded derivative. -/
def IsCb1Functional (F : L2Unit → ℝ) : Prop :=
  Differentiable ℝ F ∧ Continuous (fderiv ℝ F) ∧
    (∃ C : ℝ, ∀ z, |F z| ≤ C) ∧ (∃ C : ℝ, ∀ z, ‖fderiv ℝ F z‖ ≤ C)

/-- A finite-rank smooth test vector field `G(z) = ∑_{i < m} g_i(z) * l_i` in `(C_b^1)_{D_0^2[0,1]}`
(Grothaus and Renner, `arXiv:2606.11951`, Section 2.2), paired with its formal Gaussian divergence
`D^* G(z) = ∑_{i < m} (-∂_{l_i} g_i(z) - g_i(z) * (l_i'', z)_{L^2(0, 1)})`. -/
structure TestVectorField where
  /-- Number of summands. -/
  rank : ℕ
  /-- Smooth bounded scalar coefficient functionals `g_i ∈ C_b^1(L^2(0, 1))`. -/
  coeff : Fin rank → L2Unit → ℝ
  /-- Dirichlet-Laplacian direction functions `l_i ∈ D_0^2[0, 1]`. -/
  dir : Fin rank → ℝ → ℝ
  /-- Each coefficient belongs to `FC_b^1(L^2(0, 1))` (hence to `C_b^1(L^2(0, 1))`). -/
  coeff_fcb1 : ∀ i, IsCylinderFCb1 (coeff i)
  /-- Each direction belongs to `D_0^2[0, 1]`. -/
  dir_domain : ∀ i, IsDirichletDomainC2 (dir i)

/-- Evaluation `G(z) ∈ L^2(0, 1)` of a `TestVectorField`. -/
noncomputable def TestVectorField.eval (G : TestVectorField) (z : L2Unit) : L2Unit :=
  ∑ i : Fin G.rank, G.coeff i z • toL2Unit (G.dir i)

/-- Pointwise evaluation `G(z)(x) ∈ ℝ` of a `TestVectorField`. -/
noncomputable def TestVectorField.evalAt (G : TestVectorField) (z : L2Unit) (x : ℝ) : ℝ :=
  ∑ i : Fin G.rank, G.coeff i z * G.dir i x

/-- Formal Brownian-bridge divergence `D^* G(z)` from Equation (6) of `arXiv:2606.11951`
(since `A l = -(1 / 2) l''`, we have `2 ⟨A l, z⟩ = -⟨l'', z⟩`). -/
noncomputable def TestVectorField.divAdj (G : TestVectorField) (z : L2Unit) : ℝ :=
  ∑ i : Fin G.rank,
    (-fderiv ℝ (G.coeff i) z (toL2Unit (G.dir i)) -
      G.coeff i z * inner ℝ (toL2Unit (iteratedDeriv 2 (G.dir i))) z)

/-- Normalized Dirichlet Laplacian eigenfunctions `e_k(x) = sqrt 2 * sin((k + 1) * π * x)` for
`k : ℕ` (corresponding to `j = k + 1 ≥ 1`). -/
noncomputable def dirichletEigenfun (k : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt 2 * Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * x)

/-- Spectral Dirichlet-Sobolev squared norm `‖u‖_{H_s}^2 = ∑_{k ≥ 0} ((k + 1) * π)^{2 s} ⟨e_k, u⟩^2`
on `L^2(0, 1)` (so `s = 0` recovers `‖u‖_{L^2}^2` and `s = 1` recovers the homogeneous `H_0^1`
Dirichlet norm `‖u'‖_{L^2}^2`). -/
noncomputable def spectralSobolevNormSq (s : ℝ) (u : L2Unit) : ℝ :=
  ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) * Real.pi) ^ (2 * s) *
    (inner ℝ (toL2Unit (dirichletEigenfun k)) u) ^ 2

/-- Membership of a bounded Borel density `f : L^2(0, 1) → ℝ` in `BV(L^2(0, 1), L^2(0, 1))`
(Grothaus and Renner, `arXiv:2606.11951`, Section 2.2 and Remark 5.28): uniform boundedness of
`∫ (D^* G)(z) f(z) dμ^β(z)` over all test vector fields `G` with `sup_z ‖G(z)‖_{L^2(0, 1)} ≤ 1`. -/
def InBVL2L2 (μ : Measure L2Unit) (f : L2Unit → ℝ) : Prop :=
  ∃ M : ℝ, ∀ G : TestVectorField, (∀ z, ‖G.eval z‖ ≤ 1) →
    ∫ z, G.divAdj z * f z ∂μ ≤ M

/-- Membership of a bounded Borel density `f : L^2(0, 1) → ℝ` in the fractional Dirichlet-Sobolev
BV class `BV(L^2(0, 1), H_s)` (`s ≥ 0`): uniform boundedness of `∫ (D^* G)(z) f(z) dμ^β(z)` over
all test vector fields `G` with `sup_z ‖G(z)‖_{H_s}^2 ≤ 1`. -/
def InBVSobolev (μ : Measure L2Unit) (s : ℝ) (f : L2Unit → ℝ) : Prop :=
  ∃ M : ℝ, ∀ G : TestVectorField,
    (∀ z, Summable (fun k : ℕ => (((k + 1 : ℕ) : ℝ) * Real.pi) ^ (2 * s) *
        (inner ℝ (toL2Unit (dirichletEigenfun k)) (G.eval z)) ^ 2) ∧
      spectralSobolevNormSq s (G.eval z) ≤ 1) →
    ∫ z, G.divAdj z * f z ∂μ ≤ M

/-- Closed mean-zero submodule `{g ∈ L^2(0, 1) | ⟨1, g⟩_{L^2(0, 1)} = 0}` representing weak
derivatives of elements in the homogeneous Dirichlet Sobolev space `H_0^1(0, 1)`. -/
noncomputable abbrev H01Submodule : Submodule ℝ L2Unit :=
  LinearMap.ker (innerSL ℝ (toL2Unit (fun _ => (1 : ℝ)))).toLinearMap

/-- Homogeneous Dirichlet Sobolev Hilbert space `H_0^1(0, 1)`, endowed with its canonical complete
inner-product structure `‖g‖ = ‖h'‖_{L^2(0, 1)}` inherited from `L^2(0, 1)`. -/
noncomputable abbrev H01Dirichlet : Type :=
  ↥H01Submodule

/-- Continuous representative `x ↦ ∫_{t ∈ (0, x)} g(t) dt` of an element `g ∈ H_0^1(0, 1)`. -/
noncomputable def evalH01 (g : H01Dirichlet) (x : ℝ) : ℝ :=
  ∫ t in Ioo (0 : ℝ) x, (toLp g.1 : ℝ → ℝ) t ∂unitMeasure

/-! ## Section 2: `L^2(0, 1)` Preliminaries, Separability, and Levy-Ciesielski Bridge Laws -/

open Real (log sin cos arccos smoothTransition toNNReal)
open ENNReal (ofReal)
open Complex (I)
open Metric (ball)
open Set (uIcc)
open Function (Injective)
open ContinuousLinearMap (inl inr apply proj)
private abbrev eC:=ℝ
private noncomputable instance {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] :
 ENormedAddCommMonoid (StrongDual ℝ H) :=
 @NormedAddCommGroup.toENormedAddCommMonoid _ ContinuousLinearMap.toNormedAddCommGroup
noncomputable instance instENormedStrongDualH01 :
    ENormedAddCommMonoid (StrongDual ℝ H01Dirichlet) :=
  @NormedAddCommGroup.toENormedAddCommMonoid _ ContinuousLinearMap.toNormedAddCommGroup
instance instIsBoundedSMulStrongDualH01 : IsBoundedSMul ℝ (StrongDual ℝ H01Dirichlet) :=
  @NormedSpace.toIsBoundedSMul ℝ _ _ ContinuousLinearMap.toSeminormedAddCommGroup
    ContinuousLinearMap.toNormedSpace
private abbrev eE : Set eC:=Icc 0 1
private abbrev eF : Set eC:=Ioo 0 1
private alias eM := Filter.Eventually.of_forall
private alias ⟨_, eN⟩ := sub_pos
private noncomputable abbrev eO:=nhdsWithin (0 : ℝ) (Ioi 0)
private alias eP := Real.sqrt_nonneg
private alias ⟨_, eQ⟩ := inv_pos
private alias ⟨_, eR⟩ := inv_nonneg
private alias ⟨_, eS⟩ := Real.sqrt_pos
private alias ⟨_, eT⟩ := abs_lt
private alias ⟨_, eU⟩ := abs_le
private alias ⟨eV, eW⟩ := Finset.mem_range
private noncomputable abbrev e4:=Real.smoothTransition
private noncomputable abbrev eX:=deriv Real.smoothTransition
private noncomputable abbrev e5:=unitMeasure
private noncomputable abbrev e7:=Real.toNNReal
private abbrev e8:=Finset.range
private noncomputable abbrev e0 (f : ℝ -> ℝ) := iteratedDeriv 2 f
private noncomputable abbrev eY {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x y : E) := inner ℝ x y
private noncomputable abbrev eZ {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E -> F) (x : E) := fderiv ℝ f x
private abbrev fa {α β : Type*} [TopologicalSpace β]
    [TopologicalSpace.PseudoMetrizableSpace β] [MeasurableSpace α] (f : α -> β)
    (μ : Measure α) := AEStronglyMeasurable f μ
private abbrev fb {α β : Type*} [MeasurableSpace α] [TopologicalSpace β]
    [ContinuousENorm β] (f : α -> β) (μ : Measure α := by volume_tac) :=
  Integrable f μ
private abbrev fd {α : Type*} [MeasurableSpace α] (s : Set α) := MeasurableSet s
private abbrev fe {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (f : α -> β) := Measurable f
private abbrev ff {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] (f : α -> β)
    (s : Set α) := ContinuousOn f s
private abbrev fg {α : Type*} (p : α -> Prop) (l : Filter α) := Filter.Eventually p l
private abbrev fi {α : Type*} [Preorder α] := Filter.atTop (α:=α)
private abbrev fj (f : ℝ -> ℝ) := MemLp f 2 unitMeasure
private abbrev fk {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] (f : α -> β) :=
  Continuous f
private abbrev fl {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (n : WithTop ℕ∞) (f : E -> F) := ContDiff ℝ n f
private noncomputable abbrev fq {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Set α) := Measure.restrict μ s
private abbrev fr {α β : Type*} [MeasurableSpace α] [TopologicalSpace β]
    [ContinuousENorm β] (f : α -> β) (s : Set α) (μ : Measure α := by volume_tac) :=
  IntegrableOn f s μ
private abbrev fs {α β : Type*} [TopologicalSpace α] [Zero β] (f : α -> β) :=
  HasCompactSupport f
private abbrev ft {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E -> F) (x : E) := DifferentiableAt ℝ f x
private abbrev fu {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E -> F) := Differentiable ℝ f
private abbrev fv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (n : WithTop ℕ∞) (f : E -> F) (x : E) :=
  ContDiffAt ℝ n f x
private abbrev fw {α β : Type*} [UniformSpace α] [UniformSpace β] (f : α -> β)
    (s : Set α) := UniformContinuousOn f s
private abbrev fI (α : Type*) [MeasurableSpace α] := Measure α
private abbrev fF {α : Type*} [MeasurableSpace α] (μ : Measure α) :=
  IsProbabilityMeasure μ
private abbrev fG {α : Type*} [MeasurableSpace α] (μ : Measure α) := IsFiniteMeasure μ
private noncomputable abbrev fJ (v : ℝ≥0) := gaussianPDFReal 0 v
private noncomputable abbrev fy:=gaussianReal 0
private alias fz:=Continuous.intervalIntegrable
private noncomputable abbrev fK {α β : Type*} [Zero β] (s : Set α) (f : α -> β) :=
  Set.indicator s f
private alias fL:=Real.smoothTransition.continuous
private alias fM:=measurable_const
private alias fN:=continuous_const
private alias fO:=continuous_id
private alias fP:=measurable_id
private abbrev fB (f : ℝ -> ℝ) (f' x : ℝ) := HasDerivAt f f' x
private abbrev fC {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E -> F) (f' : E →L[ℝ] F) (x : E) :=
  HasFDerivAt f f' x
private abbrev fD {E : Type*} [NormedAddCommGroup E] (f : ℝ -> E) (μ : Measure ℝ)
    (a b : ℝ) := IntervalIntegrable f μ a b
private noncomputable abbrev fE {α : Type*} [TopologicalSpace α] (x : α) := nhds x
private noncomputable abbrev fQ:=Real.exp
private abbrev fR {α : Type*} [PseudoMetricSpace α] (x : α) (r : ℝ) := Metric.ball x r
private abbrev fS (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] :=
  StrongDual ℝ E
private abbrev fT (α : Type*) [MeasurableSpace α] (M : Type*) [AddCommMonoid M]
    [TopologicalSpace M] := VectorMeasure α M
private abbrev fU {α β : Type*} [TopologicalSpace α] [Zero β] (f : α -> β) := tsupport f
private abbrev fV {α β : Type*} (f : α -> β) := Function.Injective f
private noncomputable abbrev fW:=toL2Unit
private alias fY:=Ioo_subset_Icc_self
private alias fZ:=Real.norm_eq_abs
private alias f1:=Real.smoothTransition.nonneg
private alias f2:=mul_le_mul_of_nonneg_left
private noncomputable abbrev f3:=dirichletEigenfun
private alias f4:=mul_le_mul_of_nonneg_right
private alias f5:=measurableSet_Ioo
private alias f6:=abs_of_nonneg
private alias f7:=integrable_const
private noncomputable abbrev f8:=mollifier
private alias f9:=mul_le_of_le_one_right
private alias ga:=Finset.sum_congr
private alias gb:=integral_congr_ae
private alias gd:=continuousOn_const
private abbrev gf:=L2Unit
private noncomputable abbrev gg:=bridgeCov
private alias gh:=integral_const_mul
private alias gi:=Real.smoothTransition.le_one
private alias gj:=lt_of_lt_of_le
private alias gk:=mul_nonneg
private alias gl:=Real.smoothTransition.contDiff
private alias go:=abs_nonneg
private alias gq:=ae_restrict_mem
private alias gr:=intervalIntegral.integral_of_le
private abbrev gs:=IsDirichletDomainC2
private alias gu:=mul_le_of_le_one_left
private alias gv:=le_max_left
private alias gw:=tendsto_integral_of_dominated_convergence
private alias gx:=Measure.isProbabilityMeasure_map
private alias gz:=integral_map
private alias gA:=tendsto_const_nhds
private alias gB:=le_max_right
private alias gC:=smul_eq_mul
private noncomputable abbrev gD:=multipointProbe
private noncomputable abbrev gE:=Complex.exp
private alias gF:=abs_of_pos
private alias gG:=norm_nonneg
private alias gH:=integral_mono_of_nonneg
private alias gI:=lt_of_le_of_lt
private alias gJ:=Real.dist_eq
private alias gK:=abs_mul
private alias gL:=gaussianPDFReal_nonneg
private alias gM:=intervalIntegral.integral_congr
private alias gN:=Finset.mul_sum
private alias gO:=le_trans
private alias gP:=tendsto_integral_filter_of_dominated_convergence
private alias gQ:=abs_integral_le_integral_abs
private alias gR:=Finset.sum_le_sum
private alias gS:=intervalIntegral.integral_eq_sub_of_hasDerivAt
private alias ⟨_,gT⟩:=measurable_pi_iff
private alias gV:=measureReal_nonneg
private alias gW:=ne_of_gt
private abbrev gX {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (β : Ω -> ℝ -> ℝ) := IsBrownianBridgeProcess P β
private alias gY:=ofReal_integral_eq_lintegral_ofReal
private alias gZ:=integral_Ioc_eq_integral_Ioo
private noncomputable abbrev g0:=stdBumpMass
private alias g3:=le_of_lt
private alias g4:=measurable_pi_apply
private alias g5:=mul_pos
private alias g6:=Finset.sum_range_succ
private alias g7:=Finset.prod_nonneg
private alias g8:=mul_le_mul
private alias g9:=Real.coe_toNNReal
private alias ho:=indicator_of_notMem
private alias hD:=integrable_map_measure
private alias hH:=Real.sq_sqrt
private alias hJ:=Finset.measurable_sum
private alias hO:=intervalIntegral.integral_const_mul
private alias hQ:=Real.smoothTransition.one_of_one_le
private alias hT:=Finset.sum_sub_distrib
private alias hX:=Complex.norm_exp_ofReal_mul_I
private alias h9:=Nat.succ_le_of_lt
private alias ia:=min_le_right
private alias ib:=intervalIntegral.integral_mul_deriv_eq_deriv_mul
private alias ie:=tendsto_nhds_unique
private alias ig:=continuous_fst
private alias ii:=Finset.prod_le_one
private alias ij:=min_eq_left
private noncomputable abbrev ik:=ibpfBoundary
private abbrev il (d : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (B : Fin d -> Ω -> ℝ -> ℝ) := IsIndepBrownianBridgeTuple d P B
private alias io:=Real.pi_pos
private alias ip:=mul_assoc
private alias iq:=integral_nonneg
private alias ir:=Real.sqrt_le_sqrt
private alias iu:=indicator_of_mem
private alias iv:=Finset.mem_range
private alias ⟨_,iw⟩:=sub_nonneg
private alias ix:=ENNReal.toReal_ofReal
private alias iy:=mul_comm
private alias iz:=ENNReal.ofReal_le_ofReal
private alias iA:=max_eq_right
private alias iB:=Real.smoothTransition.zero_of_nonpos
private alias iD:=abs_real_inner_le_norm
private alias iE:=Finset.measurable_prod
private alias iF:=integral_mul_const
private alias iG:=integral_indicator
private alias iH:=one_mul
private alias iJ:=isCompact_Icc
private abbrev iK:=IsCylinderFCbSmooth
private abbrev iL:=IsBrownianBridgeLaw
private alias iM:=measurableSet_le
private alias iO:=Finset.abs_sum_le_sum_abs
private alias iP:=min_le_left
private alias iQ:=sq_nonneg
private alias iR:=min_eq_right
private alias iS:=measurableSet_Ico
private alias iT:=intervalIntegrable_const
private alias iU:=integral_gaussianReal_eq_integral_smul
private alias iV:=image_eq_zero_of_notMem_tsupport
private alias iW:=continuous_snd
private alias iX:=contDiff_const
private alias iY:=Finset.mem_of_mem_erase
private alias iZ:=integral_finsetSum
private alias i0:=half_pos
private alias i1:=intervalIntegral.integral_const
private alias i2:=probReal_univ
private alias i3:=Real.sqrt_mul
private alias i4:=Real.exp_pos
private alias i5:=self_mem_nhdsWithin
private alias i6:=gaussianPDFReal_def
private alias i7:=div_le_div_iff_of_pos_right
private alias i8:=measurable_snd
private alias i9:=integral_add
private alias ja:=measurableSet_Icc
private alias jb:=iteratedDeriv_one
private alias jc:=Real.two_pi_pos
private alias jd:=div_le_one
private alias je:=measurable_fst
private alias jf:=intervalIntegral.integral_mono_on
private alias jg:=dist_eq_norm
private alias jh:=mul_zero
private alias ji:=inter_eq_self_of_subset_left
private alias jj:=memLp_const
private alias ⟨_,jk⟩:=ENNReal.ofReal_pos
private alias jl:=Nat.cast_nonneg
private alias jm:=measurableSet_Ioc
private alias jn:=Finset.mem_filter
private alias jo:=measure_ne_top
private alias jp:=Finset.sum_mul
private alias jq:=div_lt_div_iff_of_pos_right
private alias jr:=sub_zero
private alias ⟨_,js⟩:=Real.toNNReal_pos
private alias jt:=ENNReal.toReal_le_of_le_ofReal
private alias ju:=real_inner_self_eq_norm_sq
private alias jv:=Measure.map_map
private abbrev jw:=H01Dirichlet
private alias jx:=Measure.restrict_restrict
private alias jy:=charFun_gaussianReal
private alias jz:=Metric.ball_mem_nhds
private alias ⟨_,jA⟩:=WithTop.coe_le_coe
private alias jB:=measureReal_le_one
private alias ⟨jC,_⟩:=Metric.uniformContinuousOn_iff
private abbrev jD:=IsReflectedBrownianBridgeLaw
private alias jE:=mul_one
private alias jF:=continuous_norm
private alias jG:=eq_or_lt_of_le
private abbrev jH:=IsCb1Functional
private alias jI:=Finset.sum_const
private alias jJ:=gaussianReal_of_var_ne_zero
private alias jK:=charFunDual_apply
private alias jL:=Measure.map_apply
private alias jM:=max_eq_left
private alias jN:=if_pos
private alias jO:=measurableSet_singleton
private alias jP:=Real.sqrt_sq
private alias jQ:=abs_add_le
private alias jR:=Finset.sum_eq_single
private alias ⟨jS,_⟩:=Finset.mem_filter
private alias jT:=Finset.sum_eq_zero
private alias jU:=Finset.ne_of_mem_erase
private alias jV:=integral_prod
private alias jW:=zero_lt_one
private alias jX:=le_abs_self
private alias jY:=continuous_apply
private alias jZ:=intervalIntegral.integral_sub
private alias j0:=integral_sub
private alias j1:=half_lt_self
private noncomputable abbrev j2:=stdBump
private alias j3:=measureReal_def
private alias j4:=continuousOn_id
private alias j5:=Complex.exp_add
private alias j6:=charFun_apply_real
private alias j7:=measure_mono
private alias j8:=Nat.lt_floor_add_one
private alias j9:=integral_mono_ae
private alias ka:=zero_mul
private alias kb:=one_le_two
private alias ⟨_,kc⟩:=Real.exp_le_exp
private alias kd:=Real.abs_sin_le_one
private alias ke:=lt_or_gt_of_ne
private alias kf:=div_eq_mul_inv
private alias kg:=Finset.sum_comm
private alias kh:=add_le_add
private noncomputable abbrev ki:=rhoOccupation
private alias kj:=le_rfl
private alias ⟨_,kk⟩:=Real.sqrt_le_one
private alias kl:=exists_nat_gt
private alias km:=nsmul_eq_mul
private alias kn:=Finset.sum_le_sum_of_subset_of_nonneg
private alias ko:=sub_self
private alias kp:=integral_const
private alias kq:=continuous_pow
private abbrev kr:=IsCylinderFCb1
private alias ks:=zero_le_two
private alias kt:=tendsto_finsetSum
private alias ku:=Finset.sum_nonneg
private alias ⟨kv,_⟩:=Finset.mem_image
private alias kw:=Finset.induction_on
private abbrev kx:=IsSmoothBounded
private alias ky:=le_total
private alias kz:=mul_lt_of_lt_one_right
private alias kA:=Measure.restrict_apply
private alias kB:=Complex.continuous_exp
private alias kC:=abs_of_neg
private alias ⟨kD,_⟩:=not_lt
private alias kE:=norm_smul
private alias kF:=congr_arg
private alias ⟨_,kG⟩:=Metric.continuousWithinAt_iff'
private alias kH:=hasDerivAt_const
private alias kI:=charFun_apply
private alias kJ:=abs_of_nonpos
private alias kK:=integrable_gaussianPDFReal
private alias kL:=div_le_div_of_nonneg_right
private abbrev kM:=IsCompactlySupportedSmooth
private alias kN:=Real.mul_self_sqrt
private alias kO:=ENNReal.ofReal_lt_top
private alias kP:=le_of_eq
private alias kQ:=continuous_abs
private alias ⟨kR,_⟩:=abs_le
private alias kS:=measurable_coe_real_ereal
private alias kT:=div_le_div_of_nonneg_left
private alias kU:=Complex.continuous_ofReal
private alias kW:=measurable_of_tendsto_metrizable
private noncomputable abbrev kX:=rhoPoint
private alias kY:=continuous_finsetSum
private alias kZ:=Set.indicator_of_mem
private alias k0:=Real.continuous_sqrt
private alias k1:=Nat.pow_le_pow_right
private alias k2:=Metric.tendsto_atTop
private alias k4:=inner_smul_left
private alias k5:=measurableSet_Ioi
private alias k6:=Finset.card_range
private alias k7:=integral_indicator_const
private alias k8:=intervalIntegral.abs_integral_le_integral_abs
private alias k9:=gt_mem_nhds
private alias la:=mul_pow
private alias lb:=dif_pos
private alias lc:=Real.rpow_add
private alias ld:=smul_apply
private alias lf:=one_le_div
private abbrev lg:=HasC0Representative
private alias lh:=continuousOn_fst
private alias li:=intervalIntegral.integral_neg
private alias lj:=ContinuousLinearMap.le_opNorm
private alias ll:=Measure.ext_of_charFun
private alias lm:=Finset.sum_neg_distrib
private alias ln:=integrableOn_const
private alias lo:=Real.sin_pos_of_pos_of_lt_pi
private alias lp:=pow_succ
private alias lq:=lt_trans
private alias lr:=one_ne_zero
private alias ls:=Real.exp_add
private alias lu:=lt_min
private alias lv:=div_pos
private alias lw:=abs_neg
private alias lx:=real_inner_comm
private alias ly:=integral_mono
private alias lz:=Real.sqrt_div
private alias lA:=Real.rpow_mul
private alias lB:=withDensity_apply
private alias lC:=measure_mono_null
private alias lD:=Real.rpow_natCast
private alias lE:=Finset.sum_insert
private alias lF:=add_zero
private alias lG:=Measure.ext_of_charFunDual
private alias ⟨lH,_⟩:=Function.notMem_support
private alias lI:=Real.rpow_pos_of_pos
private alias lK:=le_of_sq_le_sq
private alias lL:=Measure.restrict_apply_le
private alias lM:=ContinuousLinearMap.lsmul
private alias lN:=measurableSet_lt
private alias lO:=uIcc_of_le
private alias ⟨_,lP⟩:=not_le
private alias lQ:=integral_neg
private alias lR:=Nat.floor_le
private alias lS:=Real.abs_cos_le_one
private alias lT:=Ioc_subset_Icc_self
private alias lU:=zero_add
private alias lV:=ContinuousLinearMap.opNorm_lsmul_le
private alias lW:=Measure.restrict_le_self
private alias lX:=Real.sin_nonneg_of_nonneg_of_le_pi
private alias lY:=sq_pos_of_pos
private alias lZ:=Real.rpow_neg
private alias l0:=nhdsWithin_le_nhds
private alias l1:=measure_Icc_lt_top
private alias l2:=iteratedDeriv_succ
private alias l3:=add_left_injective
private alias l4:=if_neg
private alias l5:=Set.indicator_of_notMem
private alias l6:=measurePreserving_eval_infinitePi
private alias l8:=abs_zero
private alias ⟨_,l9⟩:=abs_pos
private alias ⟨ma,_⟩:=Metric.continuousWithinAt_iff
private alias mb:=tendsto_rpow_neg_atTop
private alias mc:=Filter.mem_of_superset
private alias md:=setLIntegral_mono
private alias me:=setIntegral_const
private alias mf:=Real.sqrt_eq_rpow
private alias mg:=Fin.sum_univ_succ
private alias ⟨_,mh⟩:=mem_iUnion
private alias ml:=div_eq_inv_mul
private alias mm:=le_of_not_ge
private alias mn:=setIntegral_congr_fun
private alias ⟨mo,_⟩:=nonpos_iff_eq_zero
private alias ⟨_,mq⟩:=mem_inf_principal
private alias mr:=setIntegral_one_eq_measureReal
private alias ms:=norm_integral_le_integral_norm
private alias mt:=div_nonpos_of_nonpos_of_nonneg
private alias mu:=Real.one_sub_inv_le_log_of_pos
private alias mv:=Measure.integral_comp_mul_left
private alias mw:=Finset.card_image_of_injective
private alias mx:=zero_sub
private alias my:=one_smul
private alias mz:=inner_smul_right
private alias mA:=continuousOn_snd
private alias mC:=integrable_finsetSum
private alias mD:=Real.rpow_one
private alias mE:=mem_iUnion
private alias ⟨mG,_⟩:=abs_lt
private alias mH:=tendsto_measure_iInter_atTop
private alias mI:=Finset.measurableSet_biInter
private alias mJ:=two_ne_zero
private alias mK:=contDiff_id
private alias mL:=Nat.le_succ
private alias ⟨_,mM⟩:=sub_ne_zero
private alias ⟨_,mN⟩:=neg_lt_zero
private alias mP:=innerSL_apply_apply
private alias mQ:=eventually_ge_atTop
private alias mR:=ENNReal.toReal_mono
private alias mS:=Complex.ofReal_zero
private alias mT:=one_div
private alias mU:=abs_lt
private alias mV:=Nat.cast_sub
private alias mW:=nonpos_of_mul_nonpos_right
private alias mX:=nonneg_of_mul_nonneg_right
private alias mY:=Real.log_le_sub_one_of_pos
private alias ⟨mZ,_⟩:=Metric.continuousOn_iff
private alias ⟨m0,_⟩:=Metric.continuousAt_iff
private alias m4:=Finset.prod_eq_one
private alias m5:=ENNReal.ofReal_mul
private alias ⟨_,m6⟩:=sub_nonpos
private alias ⟨_,m7⟩:=neg_nonpos
private alias m8:=inner_sub_left
private alias m9:=Real.two_le_pi
private alias na:=lt_irrefl
private alias nc:=mem_iInter
private alias nd:=div_pow
private alias nf:=map_smul
private alias ng:=integrable_indicator_iff
private alias nh:=lt_mem_nhds
private alias ni:=le_antisymm
private alias nj:=mem_inter_iff
private alias nk:=Real.sqrt_inv
private alias nl:=setIntegral_le_integral
private alias nm:=mul_lt_mul_of_pos_right
private alias ⟨_,np⟩:=Real.exp_le_one_iff
private alias ns:=add_le_add_right
private alias nt:=Finset.sum_image
private alias nu:=Finset.sum_apply
private alias nv:=neg_mul
private alias nw:=mul_inv
private alias nx:=tendsto_inv_atTop_zero
private alias ny:=norm_tsum_le_tsum_norm
private alias nz:=mul_lt_mul_of_pos_left
private alias nA:=measurable_gaussianPDF
private alias nB:=abs_sub_abs_le_abs_sub
private alias nC:=norm_sub_rev
private alias nD:=abs_sub_comm
private alias nE:=Prod.dist_eq
private alias nF:=Lp.coeFn_sub
private alias nG:=subset_tsupport
private alias nH:=Real.volume_Icc
private alias nI:=Real.log_le_log
private alias nJ:=Nat.le_add_left
private alias ⟨_,nK⟩:=Nat.cast_lt
private alias nL:=not_and_or
private alias nM:=neg_le_abs
private alias nO:=neg_div
private alias nP:=mem_Icc
private alias nQ:=iIndepFun_infinitePi
private alias ⟨_,nR⟩:=Real.one_le_sqrt
private alias nS:=Metric.mem_ball_self
private alias nU:=not_le
private alias nV:=ofReal_norm
private alias nW:=neg_one_mul
private alias nX:=Lp.norm_def
private alias nY:=iteratedDeriv_const
private alias ⟨_,nZ⟩:=continuousOn_pi
private alias n0:=Real.sin_nat_mul_pi
private alias n1:=Real.hasDerivAt_sin
private alias n2:=ENNReal.toReal_zero
private alias n3:=zero_pow
private alias n4:=min_self
private alias n5:=mem_univ
private alias n6:=div_self
private alias n7:=zero_smul
private alias n8:=mul_add
private alias n9:=Nat.log
private alias oa:=setLIntegral_const
private alias ob:=integral_prod_symm
private alias oc:=innerSL_apply_norm
private alias od:=Nat.one_le_two_pow
private alias oe:=Nat.eq_zero_or_pos
private alias og:=Metric.isOpen_ball
private alias oh:=ENNReal.toReal_pos
private alias oi:=Complex.ofReal_one
private alias oj:=le_top
private alias ok:=pow_nonneg
private alias ol:=squeeze_zero_norm
private alias om:=lintegral_mono_ae
private alias oo:=integral_prod_mul
private alias op:=Nat.le_succ_of_le
private alias oq:=Finset.prod_congr
private alias ⟨_,os⟩:=sq_le_sq
private alias ot:=mem_preimage
private alias ou:=Real.log_exp
private alias ov:=Nat.floor_lt
private alias ow:=Nat.cast_one
private abbrev ox:=c0InteriorZeroSet
private alias oy:=neg_zero
private alias oz:=measure_union_le
private alias oA:=eLpNorm_sub_comm
private alias oB:=eLpNorm_congr_ae
private alias oC:=Nat.succ_ne_zero
private alias oD:=Fintype.card_coe
private alias oE:=Finset.mem_sigma
private alias oF:=Fin.sum_univ_two
private alias oG:=Fin.sum_univ_one
private lemma ef : e5 univ=1:=by simp[e5,Real.volume_Ioo]
private instance instIsProbabilityMeasureUnit : IsProbabilityMeasure unitMeasure := ⟨ef⟩
private lemma eu (y z : gf) : @inner ℝ (Lp eC 2 e5) _ (toLp y) (toLp z)=eY y z:=rfl
private lemma aa {f : eC -> eC} (hf : ff f (eE)) : fj f:=by
 obtain⟨C,b⟩:=iJ.exists_bound_of_continuousOn hf;refine MemLp.of_bound ?_ C ?_
 · exact (hf.mono fY).aestronglyMeasurable f5
 · filter_upwards[gq f5] with x hx
   exact b x (fY hx)
private lemma az {f : eC -> eC} (hf : fj f) : fW f=ofLp (hf.toLp f) := lb hf
private lemma bF {f : eC -> eC} (hf : fj f) : (toLp (fW f):eC->eC) =ᵐ[e5] f:=by
 rw[az hf];exact hf.coeFn_toLp
private lemma bj : fW (fun _=>(0:eC))=0:=by
 have hf:MemLp (fun _:eC=>(0:eC)) 2 e5:=jj 0;rw[az hf];change hf.toLp _ = (0:Lp eC 2 e5);simp
private lemma bv {f g : eC -> eC} (hf : fj f) (hg : fj g) : fW (fun x=>f x+g x)=fW f+fW g:=by
 have b:fj (fun x=>f x+g x):=hf.add hg;rw[az b,az hf,az hg];change b.toLp _ = hf.toLp f+hg.toLp g
 exact MemLp.toLp_add hf hg
private lemma aM {f g : eC -> eC} (hf : fj f) (hg : fj g) : fW (fun x=>f x-g x)=fW f-fW g:=by
 have b:fj (fun x=>f x-g x):=hf.sub hg;rw[az b,az hf,az hg];change b.toLp _ = hf.toLp f-hg.toLp g
 exact MemLp.toLp_sub hf hg
private lemma ay (c : eC) {f : eC -> eC} (hf : fj f) : fW (fun x=>c*f x)=c•fW f:=by
 have b:fj (fun x=>c*f x):=hf.const_mul c;rw[az b,az hf];change b.toLp _ = c•hf.toLp f
 exact MemLp.toLp_const_smul c hf
private lemma aC {f g : eC -> eC} (e : EqOn f g (eF)) : fW f=fW g:=by
 have b:f =ᵐ[e5] g:=by filter_upwards[gq f5] with x hx using e hx
 by_cases hf:fj f
 · have hg:fj g:=hf.ae_eq b;rw[az hf,az hg];change hf.toLp f=hg.toLp g
   exact MemLp.toLp_congr hf hg b
 · have hg:¬fj g:=fun hg=>hf (hg.ae_eq b.symm)
   simp[toL2Unit,hf,hg]
private lemma aq {f g : eC -> eC} (hf : fj f) (hg : fj g) : eY (fW f) (fW g)=∫ x,f x*g x∂e5:=by
 rw[<-eu,L2.inner_def];refine gb ?_
 filter_upwards[bF hf,bF hg] with x hfx hgx
 simp[hfx,hgx,mul_comm]
private lemma cq (z : gf) {g : eC -> eC} (hg : fj g) : eY z (fW g)=∫ x,(toLp z:eC->eC) x*g x∂e5:=by
 rw[<-eu,L2.inner_def];refine gb ?_
 filter_upwards[bF hg] with x hgx
 simp[hgx,mul_comm]
private lemma aR {f : eC -> eC} (hf : fj f) : ‖fW f‖^2=∫ x,(f x)^2∂e5:=by
 rw[<-ju];rw[<-eY,aq hf hf];refine gb ?_
 filter_upwards with x using by ring
private lemma aA {f : eC -> eC} (hf : fj f) {C : eC} (n : 0 ≤ C) (o : ∀ x ∈ eF, |f x| ≤ C) :
 ‖fW f‖<=C:=by
 have e:‖fW f‖^2<=C^2:=by
  rw[aR hf];have b:fb (fun x=>(f x)^2) e5:=hf.integrable_sq
  calc ∫ x,(f x)^2∂e5
    _ <= ∫ _,C^2∂e5:=by
       refine j9 b (f7 _) ?_
       filter_upwards[gq f5] with x hx
       exact sq_le_sq.mpr (by simpa[abs_of_nonneg n] using o x hx)
    _ = C^2:=by simp
 exact lK e n
private noncomputable def bk (M : ℕ) (v : Fin M -> eC) (x : eC) : eC :=
 ∑ j:Fin M,fK (Ico ((j:eC)/M) (((j:ℕ)+1:eC)/M)) (fun _=>v j) x
private lemma d3 (M : ℕ) (v : Fin M -> eC) : fj (bk M v):=by
 unfold bk;refine memLp_finsetSum Finset.univ fun j _ => ?_
 exact (jj (v j)).indicator iS
private lemma a0 {f : eC -> eC} (hf : ff f (eE)) :
 Tendsto (fun M:ℕ=>fW (bk (M+1) (fun j=>f ((j:eC)/(M+1:ℕ))))) fi (fE (fW f)):=by
 rw[k2];intro U J;have K:UniformContinuousOn f (eE):=iJ.uniformContinuousOn_of_continuous hf
 rw[Metric.uniformContinuousOn_iff] at K;obtain⟨δ,Q,v⟩:=K (U/2) (i0 J);obtain⟨N,W⟩:=kl (1/δ)
 refine⟨N,fun M hM => ?_⟩
 rw[jg,<-aM (d3 _ _) (aa hf)];have b:(0:eC)<((M+1:ℕ):eC):=by positivity
 have T:(1:eC)/(M+1:ℕ)<δ:=by
  rw[div_lt_iff₀ b];have h1:1/δ<(M+1:ℕ):=by
   calc 1/δ<N:=W
     _<=M:=by exact_mod_cast hM
     _ < (M+1:ℕ):=by exact_mod_cast Nat.lt_succ_self M
  rwa[div_lt_iff₀ Q,iy] at h1
 refine gI (aA ((d3 _ _).sub (aa hf)) (by positivity) ?_) (j1 J)
 intro x O;let k:ℕ:=Nat.floor (x*(M+1:ℕ));have p:k<M+1:=by
  rw[ov (gk (g3 O.1) (g3 b))]
  calc x*(M+1:ℕ)<1*(M+1:ℕ):=nm O.2 b
    _ = (M+1:ℕ):=iH _
 let e:Fin (M+1):=⟨k,p⟩;have n:x∈Ico ((e:eC)/(M+1:ℕ)) (((e:ℕ)+1:eC)/(M+1:ℕ)):=by
  refine⟨?_,?_⟩
  · rw[div_le_iff₀ b];exact lR (gk (g3 O.1) (g3 b))
  · rw[lt_div_iff₀ b];exact j8 _
 have E:bk (M+1) (fun j=>f ((j:eC)/(M+1:ℕ))) x = f ((e:eC)/(M+1:ℕ)):=by
  unfold bk;rw[jR e]
  · exact iu n _
  · intro j _ R;refine ho (fun q=>R (Fin.ext ?_)) _
    have h1:(j:eC)<(e:ℕ)+1:=by have:=gI q.1 n.2;rwa[jq b] at this
    have h2:(e:eC)<(j:ℕ)+1:=by have:=gI n.1 q.2;rwa[jq b] at this
    have h1':(j:ℕ)<(e:ℕ)+1:=by exact_mod_cast h1
    have h2':(e:ℕ)<(j:ℕ)+1:=by exact_mod_cast h2
    omega
  · simp
 change |bk (M+1) (fun j=>f ((j:eC)/(M+1:ℕ))) x-f x|<=U/2;rw[E];have o:((e:eC)/(M+1:ℕ))∈eE :=
  ⟨by positivity,(jd b).mpr (by exact_mod_cast g3 p)⟩
 have w:dist ((e:eC)/(M+1:ℕ)) x<δ:=by
  rw[gJ,mU];have h1:=n.1;have h2:x<(e:eC)/(M+1:ℕ)+1/(M+1:ℕ):=by simpa[add_div] using n.2
  constructor<;>linarith
 exact le_of_lt (by simpa[Real.dist_eq] using v _ o x (fY O) w)
private instance instSeparableSpaceL2Unit : TopologicalSpace.SeparableSpace L2Unit:=by
 let e:(Σ n:ℕ,Fin n->ℚ)->eC->eC:=fun q x=>∑ i:Fin q.1,(q.2 i:eC)*x^(i:ℕ)
 refine⟨Set.range fun q=>fW (e q),Set.countable_range _,
  fun z=>Metric.mem_closure_iff.mpr fun o O => ?_⟩
 obtain⟨f,_,J,R⟩:=(Lp.memLp (toLp z)).exist_eLpNorm_sub_le
  (by norm_num:(2:ℝ≥0∞) ≠ ⊤) kb (by positivity:0<o/4)
 have v:=aa J.continuous.continuousOn;have Y:dist z (fW f)<o/3:=by
  rw[dist_comm,jg]; change ‖toLp (fW f)-toLp z‖<o/3;rw[az v,nX]
  refine (jt (b:=o/4) (by positivity) ?_).trans_lt (by linarith)
  have U:(↑(toLp (ofLp (v.toLp f))-toLp z):eC->eC) =ᵐ[e5] (f-(toLp z:eC->eC)) :=
   (nF _ _).trans (v.coeFn_toLp.sub (EventuallyEq.refl _ _))
  rw[oB U,oA]; exact R
 obtain⟨p,hp⟩:=exists_polynomial_near_of_continuousOn 0 1 f J.continuous.continuousOn
  (o/3) (by positivity)
 let N:=p.natDegree+1;have W:(0:eC)<N:=by positivity
 have w:∀i:Fin N,∃r:ℚ,|(r:eC)-p.coeff i| < o/(3*(N:eC)):=fun i=>by
  have hd:0<o/(6*(N:eC)):=by positivity
  have Z:o/(6*(N:eC))<o/(3*(N:eC)):=by
   rw[show (6:eC)*N=2*(3*N) by ring,div_mul_eq_div_div]
   exact div_lt_div_of_pos_right (j1 O) (by positivity)
  obtain⟨r,h1,h2⟩:=exists_rat_btwn (show p.coeff i-o/(6*(N:eC)) <
   p.coeff i+o/(6*(N:eC)) by linarith)
  exact⟨r,eT ⟨by linarith,by linarith⟩⟩
 choose r hr using w;let q:Σ n:ℕ,Fin n->ℚ:=⟨N,r⟩
 have E:=aa (show fk (e q) by dsimp only[e]; fun_prop).continuousOn
 refine⟨fW (e q),⟨q,rfl⟩,(dist_triangle z (fW f) _).trans_lt ?_⟩
 have X:dist (fW f) (fW (e q))<=2*o/3:=by
  rw[jg,<-aM v E];refine aA (v.sub E) (by positivity) fun x K => ?_
  have Q:|e q x-p.eval x|<=o/3:=by
   have T:e q x-p.eval x=∑ i:Fin N,((r i:eC)-p.coeff i)*x^(i:ℕ):=by
    dsimp only[e,q];rw[Polynomial.eval_eq_sum_range,<-Fin.sum_univ_eq_sum_range _ N, <-hT]
    exact ga rfl fun _ _=>(sub_mul _ _ _).symm
   rw[T];refine (iO _ _).trans ((gR (g:=fun _:Fin N=>o/(3*(N:eC))) fun i _ => ?_).trans_eq (by
     rw[jI,Finset.card_univ,Fintype.card_fin,km];field_simp[W.ne']))
   rw[gK,f6 (ok K.1.le _)];exact (f9 (go _) (pow_le_one₀ K.1.le K.2.le)).trans (hr i).le
  have h1:|f x-p.eval x|<=o/3:=by rw[nD]; exact (hp x (fY K)).le
  have h2:|p.eval x-e q x|<=o/3:=by rw[nD]; exact Q
  exact (show |f x-e q x|<=_ from by
   rw[show f x-e q x=(f x-p.eval x)+(p.eval x-e q x) by ring];exact (jQ _ _).trans (by linarith))
 linarith
private instance instSecondCountableTopologyL2Unit : SecondCountableTopology L2Unit :=
 UniformSpace.secondCountable_of_separable gf
private lemma a4 (M : ℕ) : fe (fun v:Fin M->eC=>fW (bk M v)):=by
 refine Continuous.measurable ?_
 have p:(fun v:Fin M->eC=>fW (bk M v)) = fun v=>∑ j:Fin M,v j•fW
   (fK (Ico ((j:eC)/M) (((j:ℕ)+1:eC)/M)) (fun _=>(1:eC))):=by
  ext1 v
  unfold bk;have b:∀s:Finset (Fin M), fW (fun x=>∑ j∈s,
    fK (Ico ((j:eC)/M) (((j:ℕ)+1:eC)/M)) (fun _=>v j) x) =
   ∑ j∈s,v j•fW (fK (Ico ((j:eC)/M) (((j:ℕ)+1:eC)/M)) (fun _=>(1:eC))):=by
   intro s;induction s using kw with
   | empty=>simpa using bj
   | @insert a s ha ih =>
    simp_rw[lE ha];have n:MemLp (fK (Ico ((a:eC)/M) (((a:ℕ)+1:eC)/M))
     (fun _=>v a)) 2 e5:=(jj _).indicator iS
    have e:MemLp (fun x=>∑ j∈s, fK (Ico ((j:eC)/M) (((j:ℕ)+1:eC)/M)) (fun _=>v j) x) 2 e5 :=
     memLp_finsetSum s fun j _=>(jj _).indicator iS
    rw[bv n e,ih];congr 1;have o:MemLp (fK (Ico ((a:eC)/M) (((a:ℕ)+1:eC)/M))
     (fun _=>(1:eC))) 2 e5:=(jj _).indicator iS
    rw[<-ay (v a) o];refine aC fun x _ => ?_
    by_cases hx:x∈Ico ((a:eC)/M) (((a:ℕ)+1:eC)/M)<;>simp[hx]
  exact b Finset.univ
 rw[p];exact kY Finset.univ fun j _=>(jY j).smul fN
private lemma ah {p : Type*} [MeasurableSpace p] {X : p -> eC -> eC} (n : ∀ b, ff (X b) (eE))
 (e : ∀ t ∈ eE, fe (fun b => X b t)) :
 fe (fun b=>fW (X b)):=by
 refine kW (f:=fun M b =>
  fW (bk (M+1) (fun j=>X b ((j:eC)/(M+1:ℕ))))) (fun M => ?_) ?_
 · refine (a4 (M+1)).comp (gT fun j => ?_)
   refine e _ ⟨by positivity,?_⟩
   have o:(0:eC)<((M+1:ℕ):eC):=by positivity
   exact (jd o).mpr (by exact_mod_cast g3 j.2)
 · rw[tendsto_pi_nhds];exact fun b=>a0 (n b)
private noncomputable def bt (u : eC) : eC := max 0 (1 - |2*u-1|)
private noncomputable def ar (n k : ℕ) (t : eC) : eC := ((2:eC)^n)⁻¹.sqrt*(2:eC)⁻¹*bt ((2:eC)^n*t-k)
private noncomputable def eB (n k : ℕ) (u : eC) : eC := ((2:eC)^n).sqrt *
  (fK (Ico ((k:eC)/(2:eC)^n) ((k+1/2:eC)/(2:eC)^n)) (fun _=>1) u -
   fK (Ico ((k+1/2:eC)/(2:eC)^n) ((k+1:eC)/(2:eC)^n)) (fun _=>1) u)
private lemma db (n k : ℕ) : fk (ar n k):=by
 unfold ar bt
 fun_prop
private lemma el (u : eC) : 0<=bt u:=gv _ _
private lemma en (u : eC) : bt u<=1:=by unfold bt;exact max_le zero_le_one (by linarith[go (2*u-1)])
private lemma bC {u : eC} (hu : u ≤ 0) : bt u=0:=by
 unfold bt;have:1<=|2*u-1|:=by rw[kC (by linarith)]; linarith
 exact jM (by linarith)
private lemma bU {u : eC} (hu : 1 ≤ u) : bt u=0:=by
 unfold bt;have:1<=|2*u-1|:=by rw[gF (by linarith)]; linarith
 exact jM (by linarith)
private lemma d4 (n k : ℕ) : ar n k 0=0:=by
 have b:(2:eC)^n*0-(k:eC)<=0:=by linarith[jl (α:=eC) k]
 rw[ar,bC b,jh]
private lemma d9 (n : ℕ) {k : ℕ} (e : k < 2 ^ n) : ar n k 1=0:=by
 have b:(k:eC)+1<=(2:eC)^n:=by exact_mod_cast h9 e
 simp[ar,bU (by linarith:(1:ℝ)<=(2:ℝ)^n-k)]
private lemma b1 (n k : ℕ) (t : eC) : 0<=ar n k t:=by
 unfold ar;exact gk (gk (eP _) (by norm_num)) (el _)
private lemma dT (n : ℕ) (t : eC) : ∑ k∈e8 (2^n),bt ((2:eC)^n*t-k)<=1:=by
 by_cases ht:0<=(2:eC)^n*t
 · let b:ℕ:=Nat.floor ((2:eC)^n*t);have e:∀k∈e8 (2^n),k≠b -> bt ((2:eC)^n*t-k)=0:=by
    intro k _ o;rcases ke o with hlt | hgt
    · have h1:(k:eC)+1<=(b:eC):=by exact_mod_cast h9 hlt
      have h2:(b:eC)<=(2:eC)^n*t:=lR ht;exact bU (by linarith)
    · have h1:(2:eC)^n*t<(b:eC)+1:=j8 _;have h2:(b:eC)+1<=(k:eC):=by exact_mod_cast h9 hgt
      exact bC (by linarith)
   by_cases hk₀:b∈e8 (2^n)
   · rw[jR b (fun k p o=>e k p o) (fun h=>absurd hk₀ h)];exact en _
   · rw[jT (fun k p=>e k p (fun q=>hk₀ (q ▸ p)))];exact zero_le_one
 · rw[jT]
   · exact zero_le_one
   · intro k _;exact bC (by linarith[jl (α:=eC) k])
private lemma c5 (n : ℕ) (t : eC) : ∑ k∈e8 (2^n),ar n k t<=((2:eC)^n)⁻¹.sqrt*(2:eC)⁻¹:=by
 unfold ar;rw[<-gN];exact f9 (by positivity) (dT n t)
private lemma dn (n : ℕ) {k : ℕ} (_hk : k < 2 ^ n) {t : eC} (_ht : t ∈ eE) :
 ∫ u in Ico (0:eC) t,eB n k u=ar n k t:=by
 have e:(0:eC)<(2:eC)^n:=by positivity
 let a:eC:=(k:eC)/(2:eC)^n;let m:eC:=((k:eC)+1/2)/(2:eC)^n;let b:eC:=((k:eC)+1)/(2:eC)^n
 have R:0<=a:=by positivity
 have J:a<m:=(jq e).mpr (by linarith);have E:m<b:=(jq e).mpr (by linarith)
 have inter_len:∀p q:eC,0<=p->p<=q -> ∫ u in Ico (0:eC) t,fK (Ico p q) (fun _=>(1:eC)) u =
   max 0 (min t q-p):=by
  intro p q hp Z;rw[iG iS,jx iS];have K:Ico p q∩Ico 0 t=Ico p (min q t):=by
   ext u;simp only[nj,mem_Ico,lt_min_iff];exact⟨fun⟨⟨h1,h2⟩,⟨_,h4⟩⟩=>⟨h1,h2,h4⟩,
    fun⟨h1,h2,h4⟩=>⟨⟨h1,h2⟩,⟨gO hp h1,h4⟩⟩⟩
  simp only[me,gC,jE,Measure.real,K,Real.volume_Ico, min_comm q t];by_cases h:p<=min t q
  · rw[iA (iw h),ix (iw h)]
  · rw[jM (by linarith),ENNReal.ofReal_eq_zero.mpr (by linarith),n2]
 unfold eB;rw[gh,j0 ((f7 _).indicator iS) ((f7 _).indicator iS),
  inter_len a m R (g3 J),inter_len m b (gO R (g3 J)) (g3 E)]
 unfold ar bt;have o:max 0 (min t m-a)-max 0 (min t b-m) =
  ((2:eC)^n)⁻¹*(2:eC)⁻¹*max 0 (1 - |2*((2:eC)^n*t-k)-1|):=by
  have w:t-a=((2:eC)^n)⁻¹*((2:eC)^n*t-k):=by simp only[a]; field_simp[gW e]
  have v:t-m=((2:eC)^n)⁻¹*((2:eC)^n*t-k-1/2):=by simp only[m]; field_simp[gW e]; ring
  have O:t-b=((2:eC)^n)⁻¹*((2:eC)^n*t-k-1):=by simp only[b]; field_simp[gW e]; ring
  have Q:m-a=((2:eC)^n)⁻¹*(1/2):=by simp only[a,m]; field_simp[gW e]; ring
  have X:b-m=((2:eC)^n)⁻¹*(1/2):=by simp only[b,m]; field_simp[gW e]; ring
  set u:eC:=(2:eC)^n*t-k;rcases ky t a with h1 | h1
  · have hu:u<=0:=by
     have:t-a<=0:=by linarith
     rw[w] at this;exact mW this (eQ e)
    rw[ij (gO h1 (g3 J)),ij (gO h1 (by linarith)), jM (by linarith),jM (by linarith),ko,
     kJ (by linarith),jM (by linarith),jh]
  · rcases ky t m with h2 | h2
    · have Y:0<=u:=by
       have:0<=t-a:=by linarith
       rw[w] at this;exact mX this (eQ e)
      have U:u<=1/2:=by
       have:t-m<=0:=by linarith
       rw[v] at this;linarith[mW this (eQ e)]
      rw[ij h2,ij (gO h2 (g3 E)), iA (by linarith),jM (by linarith),jr,w,
       kJ (by linarith),iA (by linarith)]
      ring
    · rcases ky t b with h3 | h3
      · have U:1/2<=u:=by
         have:0<=t-m:=by linarith
         rw[v] at this;linarith[mX this (eQ e)]
        have T:u<=1:=by
         have:t-b<=0:=by linarith
         rw[O] at this;linarith[mW this (eQ e)]
        rw[iR h2,ij h3,iA (by linarith), iA (by linarith),Q,v,f6 (by linarith), iA (by linarith)]
        ring
      · have T:1<=u:=by
         have:0<=t-b:=by linarith
         rw[O] at this;linarith[mX this (eQ e)]
        rw[iR (gO (g3 E) h3),iR h3, iA (by linarith),iA (by linarith),Q,X,ko,
         f6 (by linarith),jM (by linarith),jh]
 rw[o];simp only[<-ip];have N:((2:eC)^n).sqrt*((2:eC)^n)⁻¹=((2:eC)^n)⁻¹.sqrt:=by
  rw[nk];have W:0<((2:eC)^n).sqrt:=eS e;field_simp[gW W,gW e];exact hH (g3 e)
 rw[N]
private noncomputable def bg (n : ℕ) (s t : eC) : eC := (2:eC)^n*∑ k∈e8 (2^n),
  max 0 (min s (((k:eC)+1)/(2:eC)^n)-(k:eC)/(2:eC)^n) *
  max 0 (min t (((k:eC)+1)/(2:eC)^n)-(k:eC)/(2:eC)^n)
private lemma eg {s t : eC} (hs : s ∈ eE) (ht : t ∈ eE) : bg 0 s t=s*t:=by
 simp[bg,min_eq_left hs.2,min_eq_left ht.2,max_eq_right hs.1,max_eq_right ht.1]
private lemma eh (n : ℕ) {s t : eC} (hs : s ∈ eE) (ht : t ∈ eE) : bg (n+1) s t-bg n s t =
  ∑ k∈e8 (2^n),ar n k s*ar n k t:=by
 have e:(0:eC)<(2:eC)^n:=by positivity
 have O:∀m:ℕ,∑ j∈e8 (2*m), max 0 (min s (((j:eC)+1)/(2:eC)^(n+1))-(j:eC)/(2:eC)^(n+1)) *
  max 0 (min t (((j:eC)+1)/(2:eC)^(n+1))-(j:eC)/(2:eC)^(n+1)) =
  ∑ k∈e8 m, (max 0 (min s (((2*k:ℕ)+1:eC)/(2:eC)^(n+1)) - ((2*k:ℕ):eC)/(2:eC)^(n+1)) *
    max 0 (min t (((2*k:ℕ)+1:eC)/(2:eC)^(n+1)) - ((2*k:ℕ):eC)/(2:eC)^(n+1)) +
    max 0 (min s (((2*k+1:ℕ)+1:eC)/(2:eC)^(n+1)) - ((2*k+1:ℕ):eC)/(2:eC)^(n+1)) *
     max 0 (min t (((2*k+1:ℕ)+1:eC)/(2:eC)^(n+1)) - ((2*k+1:ℕ):eC)/(2:eC)^(n+1))):=by
  intro m;induction m with
  | zero=>simp
  | succ m ih =>
   rw[Nat.mul_succ,g6,g6,ih,g6];ring
 unfold bg;have R:2^(n+1)=2*2^n:=by ring
 rw[R,O (2^n),gN,gN,<-hT];refine ga rfl fun k hk => ?_
 have T:k<2^n:=eV hk;let a:eC:=(k:eC)/(2:eC)^n;let mid:eC:=((k:eC)+1/2)/(2:eC)^n
 let b:eC:=((k:eC)+1)/(2:eC)^n
 have Y:((2*k:ℕ):eC)/(2:eC)^(n+1)=a:=by push_cast; simp only[a,lp]; field_simp[gW e]
 have X:(((2*k:ℕ):eC)+1)/(2:eC)^(n+1)=mid:=by push_cast; simp only[mid,lp]; field_simp[gW e]
 have W:((2*k+1:ℕ):eC)/(2:eC)^(n+1)=mid:=by push_cast; simp only[mid,lp]; field_simp[gW e]
 have U:(((2*k+1:ℕ):eC)+1)/(2:eC)^(n+1)=b:=by push_cast; simp only[b,lp]; field_simp[gW e]; ring
 rw[Y,X,W,U];set sL:=max 0 (min s mid-a);set sR:=max 0 (min s b-mid);set tL:=max 0 (min t mid-a)
 set tR:=max 0 (min t b-mid);have o:∀x:eC,max 0 (min x b-a) =
  max 0 (min x mid-a)+max 0 (min x b-mid):=by
  intro x;have K:a<mid:=(jq e).mpr (by linarith);have J:mid<b:=(jq e).mpr (by linarith)
  have u2:a<b:=lq K J;rcases ky x a with h1 | h1
  · have E:min x b=x:=ij (gO h1 (g3 u2));have w:min x mid=x:=ij (gO h1 (g3 K))
    rw[E,w,jM (by linarith),jM (by linarith),lF]
  · rcases ky x mid with h2 | h2
    · have E:min x b=x:=ij (gO h2 (g3 J));have w:min x mid=x:=ij h2
      rw[E,w,iA (by linarith),jM (by linarith),lF]
    · rcases ky x b with h3 | h3
      · have E:min x b=x:=ij h3;have w:min x mid=mid:=iR h2
        rw[E,w,iA (by linarith),iA (by linarith), iA (by linarith)];ring
      · have E:min x b=b:=iR h3;have w:min x mid=mid:=iR (gO (g3 J) h3)
        rw[E,w,iA (by linarith),iA (by linarith), iA (by linarith)];ring
 have v:∀x∈eE, ar n k x=((2:eC)^n).sqrt*(max 0 (min x mid-a)-max 0 (min x b-mid)):=by
  intro x hx;rw[<-dn n T hx];unfold eB;rw[gh,j0 ((f7 _).indicator iS) ((f7 _).indicator iS)];congr 1
  have N:∀p q:eC,0<=p->p<=q -> ∫ u in Ico (0:eC) x,fK (Ico p q) (fun _=>(1:eC)) u =
    max 0 (min x q-p):=by
   intro p q hp u3;rw[iG iS,jx iS];have Q:Ico p q∩Ico 0 x=Ico p (min q x):=by
    ext u; simp only[nj,mem_Ico,lt_min_iff];exact⟨fun⟨⟨h1,h2⟩,⟨_,h4⟩⟩=>⟨h1,h2,h4⟩,
     fun⟨h1,h2,h4⟩=>⟨⟨h1,h2⟩,⟨gO hp h1,h4⟩⟩⟩
   simp only[me,gC,jE,Measure.real,Q,Real.volume_Ico, min_comm q x];by_cases h:p<=min x q
   · rw[iA (iw h),ix (iw h)]
   · rw[jM (by linarith),ENNReal.ofReal_eq_zero.mpr (by linarith), n2]
  have h0:0<=a:=by positivity
  have K:a<=mid:=(i7 e).mpr (by linarith);have J:mid<=b:=(i7 e).mpr (by linarith)
  rw[N a mid h0 K,N mid b (gO h0 K) J]
 rw[o s,o t,v s hs,v t ht];have u1:((2:eC)^n).sqrt*((2:eC)^n).sqrt=(2:eC)^n := kN (g3 e)
 have Z:(2:eC)^(n+1)=2*(2:eC)^n:=by ring
 rw[Z]
 calc 2*(2:eC)^n*(sL*tL+sR*tR)-(2:eC)^n*((sL+sR)*(tL+tR))
   _ = (2:eC)^n*((sL-sR)*(tL-tR)):=by ring
   _ = (((2:eC)^n).sqrt*((2:eC)^n).sqrt)*((sL-sR)*(tL-tR)):=by rw[u1]
   _ = (((2:eC)^n).sqrt*(sL-sR))*(((2:eC)^n).sqrt*(tL-tR)):=by ring
private lemma dU (N : ℕ) {s t : eC} (hs : s ∈ eE) (ht : t ∈ eE) :
 ∑ n∈e8 N,∑ k∈e8 (2^n),ar n k s*ar n k t = bg N s t-s*t:=by
 induction N with
 | zero=>simp[eg hs ht]
 | succ N ih =>
  rw[g6,ih,<-eh N hs ht];ring
private lemma dW {s t : eC} (hs : s ∈ eE) (ht : t ∈ eE) :
 Tendsto (fun N:ℕ=>bg N s t) fi (fE (min s t)):=by
 suffices hbound:∀N:ℕ,|bg N s t-min s t|<=((2:eC)⁻¹)^N by
  have Z:Tendsto (fun N:ℕ=>bg N s t-min s t) fi (fE 0) :=
   ol (fun N=>by simpa only[fZ] using hbound N)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  simpa only[sub_add_cancel,lU] using Z.add_const (min s t)
 intro N;rw[inv_pow]
 wlog hst:s<=t generalizing s t
 · have Q:bg N s t=bg N t s:=by
    unfold bg; congr 1; refine Finset.sum_congr rfl fun k _=>mul_comm _ _
   rw[Q,min_comm s t];exact this ht hs (mm hst)
 rw[ij hst];have e:(0:eC)<(2:eC)^N:=by positivity
 let b:ℕ:=Nat.floor ((2:eC)^N*s);have o:s=∑ k∈e8 (2^N),
  max 0 (min s (((k:eC)+1)/(2:eC)^N)-(k:eC)/(2:eC)^N):=by
  have O:∀m:ℕ,∑ k∈e8 m, max 0 (min s (((k:eC)+1)/(2:eC)^N)-(k:eC)/(2:eC)^N) =
   min s ((m:eC)/(2:eC)^N):=by
   intro m;induction m with
   | zero=>simp[min_eq_right hs.1]
   | succ m ih =>
    rw[g6,ih];have h6:(0:eC)<=(m:eC)/(2:eC)^N:=by positivity
    have R:(m:eC)/(2:eC)^N<=((m:eC)+1)/(2:eC)^N := (i7 e).mpr (by linarith);simp only[Nat.cast_succ]
    rcases ky s ((m:eC)/(2:eC)^N) with h1 | h1
    · rw[ij h1,ij (gO h1 R),jM (by linarith),lF]
    · rw[iR h1,iA (iw (le_min h1 R))];ring
  have v:((2^N:ℕ):eC)/(2:eC)^N=1:=by push_cast; exact n6 (gW e)
  rw[O (2^N),v,ij hs.2]
 have J:bg N s t-s=∑ k∈e8 (2^N), max 0 (min s (((k:eC)+1)/(2:eC)^N)-(k:eC)/(2:eC)^N) *
  ((2:eC)^N*max 0 (min t (((k:eC)+1)/(2:eC)^N)-(k:eC)/(2:eC)^N)-1):=by
  calc bg N s t-s
    _ = (∑ k∈e8 (2^N),(2:eC)^N *
       (max 0 (min s (((k:eC)+1)/(2:eC)^N)-(k:eC)/(2:eC)^N) *
        max 0 (min t (((k:eC)+1)/(2:eC)^N)-(k:eC)/(2:eC)^N))) -
       ∑ k∈e8 (2^N),
        max 0 (min s (((k:eC)+1)/(2:eC)^N)-(k:eC)/(2:eC)^N):=by
       rw[bg,gN,<-o]
    _ = _:=by
       rw[<-hT]
       exact ga rfl fun k _=>by ring
 rw[J];have p:∀k∈e8 (2^N),k≠b -> max 0 (min s (((k:eC)+1)/(2:eC)^N)-(k:eC)/(2:eC)^N) *
  ((2:eC)^N*max 0 (min t (((k:eC)+1)/(2:eC)^N)-(k:eC)/(2:eC)^N)-1) = 0:=by
  intro k _ K;rcases ke K with hlt | hgt
  · have X:((k:eC)+1)/(2:eC)^N<=s:=by
     rw[div_le_iff₀ e];have h1:(k:eC)+1<=(b:eC):=by exact_mod_cast h9 hlt
     linarith[lR (gk (g3 e) hs.1)]
    have U:((k:eC)+1)/(2:eC)^N<=t:=gO X hst;have q:(0:eC)<=((k:eC)+1)/(2:eC)^N-(k:eC)/(2:eC)^N :=
     iw ((i7 e).mpr (by linarith))
    rw[iR U,iA q];have:(2:eC)^N*(((k:eC)+1)/(2:eC)^N-(k:eC)/(2:eC)^N)-1=0:=by field_simp[gW e]; ring
    rw[this,jh]
  · have W:s<=(k:eC)/(2:eC)^N:=by
     rw[le_div_iff₀ e];have h1:(b:eC)+1<=(k:eC):=by exact_mod_cast h9 hgt
     linarith[j8 ((2:eC)^N*s)]
    have Y:min s (((k:eC)+1)/(2:eC)^N)<=(k:eC)/(2:eC)^N := gO (iP _ _) W;rw[jM (by linarith),ka]
 by_cases hk₀:b∈e8 (2^N)
 · rw[jR b (fun k T K=>p k T K) (fun h=>absurd hk₀ h),gK];have n:∀x:eC,
    max 0 (min x (((b:eC)+1)/(2:eC)^N)-(b:eC)/(2:eC)^N) <= ((2:eC)^N)⁻¹:=by
    intro x;refine max_le (by positivity) ?_
    have:min x (((b:eC)+1)/(2:eC)^N)<=((b:eC)+1)/(2:eC)^N := ia _ _
    have h7:((b:eC)+1)/(2:eC)^N-(b:eC)/(2:eC)^N=((2:eC)^N)⁻¹:=by field_simp[gW e]; ring
    linarith
   have E:|max 0 (min s (((b:eC)+1)/(2:eC)^N)-(b:eC)/(2:eC)^N)| <= ((2:eC)^N)⁻¹:=by
    rw[f6 (gv _ _)]; exact n s
   have w:|(2:eC)^N * max 0 (min t (((b:eC)+1)/(2:eC)^N)-(b:eC)/(2:eC)^N)-1|<=1:=by
    rw[abs_le];have Z:0<=(2:eC)^N *
     max 0 (min t (((b:eC)+1)/(2:eC)^N)-(b:eC)/(2:eC)^N):=by positivity
    have h1:(2:eC)^N * max 0 (min t (((b:eC)+1)/(2:eC)^N)-(b:eC)/(2:eC)^N)<=1:=by
     calc (2:eC)^N*max 0 (min t (((b:eC)+1)/(2:eC)^N)-(b:eC)/(2:eC)^N)
       _ <= (2:eC)^N*((2:eC)^N)⁻¹ :=
          f2 (n t) (g3 e)
       _ = 1:=mul_inv_cancel₀ (gW e)
    constructor<;>linarith
   calc |max 0 (min s (((b:eC)+1)/(2:eC)^N)-(b:eC)/(2:eC)^N)| *
         |(2:eC)^N *
          max 0 (min t (((b:eC)+1)/(2:eC)^N)-(b:eC)/(2:eC)^N)-1|
     _ <= ((2:eC)^N)⁻¹*1 :=
        g8 E w (go _) (by positivity)
     _ = ((2:eC)^N)⁻¹:=jE _
 · rw[jT (fun k T=>p k T (fun he=>hk₀ (he ▸ T))),l8];positivity
private lemma cX {s t : eC} (hs : s ∈ eE) (ht : t ∈ eE) : Tendsto (fun N:ℕ =>
  ∑ n∈e8 N,∑ k∈e8 (2^n),ar n k s*ar n k t)
  fi (fE (gg s t)):=by
 simp_rw[dU _ hs ht,gg];exact (dW hs ht).sub_const (s*t)
private lemma br {m : ℕ} (c : Fin m -> eC) {t : Fin m -> eC} (ht : ∀ i, t i ∈ eE) :
 0<=∑ i,∑ j,c i*c j*gg (t i) (t j):=by
 have b:Tendsto (fun N:ℕ=>∑ i,∑ j,c i*c j * (∑ n∈e8 N,∑ k∈e8 (2^n),ar n k (t i)*ar n k (t j)))
  fi (fE (∑ i,∑ j,c i*c j*gg (t i) (t j))) :=
  kt _ fun i _=>kt _ fun j _ =>
   (cX (ht i) (ht j)).const_mul _
 refine ge_of_tendsto b (eM fun N => ?_)
 have e:∑ i,∑ j,c i*c j * (∑ n∈e8 N,∑ k∈e8 (2^n), ar n k (t i)*ar n k (t j)) =
  ∑ n∈e8 N,∑ k∈e8 (2^n), (∑ i,c i*ar n k (t i))^2:=by
  trans ∑ n∈e8 N,∑ i,∑ k∈e8 (2^n),∑ j, c i*c j*(ar n k (t i)*ar n k (t j))
  · have h1:∀i,∑ j,c i*c j * (∑ n∈e8 N,∑ k∈e8 (2^n), ar n k (t i)*ar n k (t j)) =
     ∑ n∈e8 N,∑ k∈e8 (2^n),∑ j, c i*c j*(ar n k (t i)*ar n k (t j)):=fun i=>by
     simp_rw[gN];rw[kg];exact ga rfl fun _ _=>kg
    simp_rw[h1];exact kg
  · refine ga rfl fun n _ => ?_
    rw[kg];refine ga rfl fun k _ => ?_
    simp_rw[sq,jp,gN];exact ga rfl fun i _=>ga rfl fun j _=>by ring
 rw[e];exact ku fun n _=>ku fun k _=>iQ _
private def al (n k : ℕ) : ℕ := 2^n-1+k
private lemma cN {n k N : ℕ} (b : n < N) (hk : k < 2 ^ n) : al n k<2^N-1:=by
 unfold al;have h1:2^(n+1)<=2^N:=k1 (by norm_num) (h9 b);have h2:1<=2^n:=od
 have h3:2^(n+1)=2*2^n:=by ring
 omega
private lemma c6 {n₁ k₁ n₂ k₂ : ℕ} (e : k₁ < 2 ^ n₁) (b : k₂ < 2 ^ n₂)
 (n : al n₁ k₁ = al n₂ k₂) : n₁=n₂/\k₁=k₂:=by
 unfold al at n;have o:n₁=n₂:=by
  by_contra hne
  rcases ke hne with hlt | hgt
  · have h1:2^(n₁+1)<=2^n₂:=k1 (by norm_num) hlt;have h2:1<=2^n₁:=od
    have h3:2^(n₁+1)=2*2^n₁:=by ring
    omega
  · have h1:2^(n₂+1)<=2^n₁:=k1 (by norm_num) hgt;have h2:1<=2^n₂:=od
    have h3:2^(n₂+1)=2*2^n₂:=by ring
    omega
 subst o;exact⟨rfl,by omega⟩
private abbrev af : Type:=ℕ->eC
private noncomputable def ad : fI af := Measure.infinitePi (fun _:ℕ=>fy 1)
private instance instIsProbGaussProd : IsProbabilityMeasure ad:=by unfold ad; infer_instance
private lemma ey (u : eC) (hu : 0 ≤ u) : (fy 1) {x:eC | u < |x|}<=ofReal (2*fQ (-(u^2/2))):=by
 have R:(1:ℝ≥0)≠0:=lr;have b:Integrable (fun x:eC=>fQ (u*x)*fJ 1 x) volume:=by
  have o:(fun x:eC=>fQ (u*x)*fJ 1 x) = fun x=>fQ (u^2/2)*gaussianPDFReal u 1 x:=by
   ext x;simp only[i6,NNReal.coe_one,jE,jr];rw[iy (rexp (u*x)),ip,<-ls, iy (rexp (u^2/2)),ip,<-ls]
   congr 2; ring
  rw[o];exact (kK u 1).const_mul _
 have E:∫ x:eC,fQ (u*x)∂fy 1=fQ (u^2/2):=by
  rw[iU R];have o:(fun x:eC=>fJ 1 x•fQ (u*x)) = fun x=>fQ (u^2/2)*gaussianPDFReal u 1 x:=by
   ext x;simp only[gC,i6,NNReal.coe_one,jE,jr];rw[ip,<-ls,iy (rexp (u^2/2)),ip,<-ls];congr 2; ring
  rw[o,gh,integral_gaussianPDFReal_eq_one u R,jE]
 have e:Integrable (fun x:eC=>fQ (u*x)) (fy 1):=by
  unfold fy;rw[jJ 0 R,integrable_withDensity_iff (nA 0 1) (eM fun _=>gaussianPDF_lt_top)]
  refine b.congr (eM fun x => ?_)
  dsimp only;rw[toReal_gaussianPDF x]
 have N:(fy 1) {x:eC | u<x}<=ofReal (fQ (-(u^2/2))):=by
  have p:ofReal (fQ (u^2))*(fy 1) {x:eC | u<x} <= ofReal (fQ (u^2/2)):=by
   rw[<-E,gY e (eM fun _=>g3 (i4 _))]
   calc ofReal (fQ (u^2))*(fy 1) {x:eC | u<x}
     _ = ∫⁻ _ in {x:eC | u<x},ofReal (fQ (u^2))∂fy 1:=by
        rw[lintegral_const,kA MeasurableSet.univ,univ_inter]
     _<=∫⁻ x in {x:eC | u<x},ofReal (fQ (u*x))∂fy 1:=by
        refine md (by fun_prop) fun x Q => ?_
        have O:u<x:=Q
        exact iz (kc
         (by rw[sq]; exact f2 (g3 O) hu))
     _<=∫⁻ x,ofReal (fQ (u*x))∂fy 1 :=
        lintegral_mono' lW kj
  have n:ofReal (fQ (u^2))≠0 := (jk (i4 _)).ne'
  have K:fQ (-(u^2/2))=fQ (u^2/2)/fQ (u^2):=by rw[<-Real.exp_sub]; congr 1; ring
  rw[K,ENNReal.ofReal_div_of_pos (i4 _)]
  exact (ENNReal.le_div_iff_mul_le (Or.inl n) (Or.inl ENNReal.ofReal_ne_top)).mpr (by rwa[iy])
 have q:{x:eC | u < |x|} ⊆ {x:eC | u<x} ∪ {x:eC | u < -x} :=
  fun x (Q:u < |x|)=>by rcases lt_abs.mp Q with h | h; exacts [Or.inl h,Or.inr h]
 have w:(fy 1) {x:eC | u < -x} = (fy 1) {x:eC | u<x}:=by
  have J:(fy 1).map (fun x:eC=>-x)=fy 1:=by
   simpa using (gaussianReal_map_neg (μ:=(0:eC)) (v:=(1:ℝ≥0)))
  conv_lhs=>rw[<-J]
  rw[jL measurable_neg (lN fM measurable_neg)];congr 1; ext x; change u < - -x<->u<x; rw[neg_neg]
 calc (fy 1) {x:eC | u < |x|}
   _ <= (fy 1) {x:eC | u<x} + (fy 1) {x:eC | u < -x} :=
      (j7 q).trans (oz _ _)
   _ = 2*(fy 1) {x:eC | u<x}:=by rw[w,two_mul]
   _<=2*ofReal (fQ (-(u^2/2))):=by gcongr
   _ = ofReal (2*fQ (-(u^2/2))):=by rw[m5 (by norm_num),ENNReal.ofReal_ofNat]
private noncomputable def aG (n : ℕ) (b : af) (t : eC) : eC := ∑ k∈e8 (2^n),b (al n k)*ar n k t
private def aE : Set af := {b:af | ∃N:ℕ,∀ n ≥  N,∀k<2^n,
  |b (al n k)|<=2*√(((n:eC)+1)*log 2)}
private lemma cW (n : ℕ) (b : af) (t : eC) {B : eC} (p : 0 ≤ B)
 (e : ∀ k < 2 ^ n, |b (al n k)| ≤ B) :
 |aG n b t|<=B*(((2:eC)^n)⁻¹.sqrt*(2:eC)⁻¹):=by
 unfold aG
 calc |∑ k∈e8 (2^n),b (al n k)*ar n k t|
   _ <= ∑ k∈e8 (2^n),|b (al n k)| * ar n k t:=by
      refine (iO _ _).trans (gR fun k _ => ?_)
      rw[gK,f6 (b1 n k t)]
   _<=∑ k∈e8 (2^n),B*ar n k t :=
      gR fun k o =>
       f4 (e k (eV o)) (b1 n k t)
   _ = B*∑ k∈e8 (2^n),ar n k t:=(gN _ _ _).symm
   _<=B*(((2:eC)^n)⁻¹.sqrt*(2:eC)⁻¹) :=
      f2 (c5 n t) p
private noncomputable def bc (n : ℕ) : eC := 2*√(((n:eC)+1)*log 2)*(((2:eC)^n)⁻¹.sqrt*(2:eC)⁻¹)
private lemma a5 : Summable bc:=by
 let r:eC:=(4/3:eC)*(2:eC)⁻¹.sqrt;have J:0<=r:=gk (by norm_num) (eP _);have E:r<1:=by
  have w:r^2<1:=by dsimp only[r];rw[la,hH (by norm_num:(0:eC)<=2⁻¹)];norm_num
  nlinarith
 have N:∀n:ℕ,(n:eC)+1<=3*(4/3:eC)^n:=fun n=>by
  induction n with
  | zero=>norm_num
  | succ m ih =>
   have h1:(1:eC)<=(4/3:eC)^m:=one_le_pow₀ (by norm_num);push_cast; rw[lp]; linarith
 have b:∀n:ℕ,((2:eC)^n)⁻¹.sqrt=((2:eC)⁻¹.sqrt)^n:=fun n=>by
  induction n with
  | zero=>simp
  | succ m ih =>
   rw[lp,nw,i3 (eR (ok (by norm_num) m)), ih,lp]
 have K:Summable (fun n:ℕ=>3*(log 2).sqrt*r^n) := (summable_geometric_of_lt_one J E).mul_left _
 refine Summable.of_nonneg_of_le (fun n=>by
  dsimp only[bc];exact gk (gk ks (eP _)) (gk (eP _) (by norm_num)))
  (fun n => ?_) K
 dsimp only[bc];have v:(0:eC)<=(n:eC)+1:=by positivity
 have e:((n:eC)+1).sqrt<=3*(4/3:eC)^n := (Real.sqrt_le_iff.mpr ⟨v,by nlinarith⟩).trans (N n)
 rw[i3 v,b n];have p:((n:eC)+1).sqrt*((log 2).sqrt*((2:eC)⁻¹.sqrt)^n) <=
  (3*(4/3:eC)^n)*((log 2).sqrt*((2:eC)⁻¹.sqrt)^n) :=
  f4 e (gk (eP _) (ok (eP _) n))
 have q:2*(((n:eC)+1).sqrt*(log 2).sqrt)*(((2:eC)⁻¹.sqrt)^n*2⁻¹) =
  ((n:eC)+1).sqrt*((log 2).sqrt*((2:eC)⁻¹.sqrt)^n):=by ring
 have o:(3*(4/3:eC)^n)*((log 2).sqrt*((2:eC)⁻¹.sqrt)^n) = 3*(log 2).sqrt*r^n:=by
  dsimp only[r]; rw[la]; ring
 rw[q,<-o];exact p
private lemma dp : fd aE:=by
 have b:aE = ⋃ N:ℕ,⋂ n:ℕ,⋂ (_:N<=n),⋂ k:ℕ,⋂ (_:k<2^n),
  {e:af | |e (al n k)|<=2*√(((n:eC)+1)*log 2)}:=by
  ext e; simp[aE]
 rw[b];refine MeasurableSet.iUnion fun N=>MeasurableSet.iInter fun n =>
  MeasurableSet.iInter fun _=>MeasurableSet.iInter fun k=>MeasurableSet.iInter fun _ => ?_
 exact iM ((g4 _).abs) fM
private lemma cY (n : ℕ) : ad (⋃ k∈e8 (2^n), {b:af | 2*√(((n:eC)+1)*log 2) <
   |b (al n k)|})<=((2:ENNReal)⁻¹)^n:=by
 let u:eC:=2*√(((n:eC)+1)*log 2)
 calc ad (⋃ k∈e8 (2^n),{b | u < |b (al n k)|})
   _ <= ∑ k∈e8 (2^n),ad {b | u < |b (al n k)|} :=
      measure_biUnion_finset_le _ _
   _<=∑ _k∈e8 (2^n),ofReal (2*((2:eC)⁻¹)^(2*n+2)) :=
      gR fun k _=>by
       rw[show ad {b:af | u < |b (al n k)|} =
        (fy 1) {x:eC | u < |x|} from
        (l6 (μ:=fun _:ℕ=>fy 1)
         (al n k)).measure_preimage (s:={x:eC | u < |x|})
         (lN fM fP.abs).nullMeasurableSet]
       refine (ey u (by positivity)).trans (iz ?_)
       rw[show -(u^2/2) = -(((2*n+2:ℕ):eC)*log 2) by
        dsimp only[u]; rw[la,hH (by positivity)]; push_cast; ring,
        fQ,Real.exp_neg,Real.exp_nat_mul,Real.exp_log two_pos,<-inv_pow]
   _ = ofReal ((2:eC)^n*(2*((2:eC)⁻¹)^(2*n+2))):=by
      simp[ENNReal.ofReal_mul (by positivity:(0:ℝ)<=(2:ℝ)^n)]
   _<=((2:ENNReal)⁻¹)^n:=by
      rw[show (2:eC)^n*(2*((2:eC)⁻¹)^(2*n+2)) =
       (2:eC)⁻¹*((2:eC)⁻¹)^n by rw[show 2*n+2=n+n+2 by omega,pow_add,pow_add,inv_pow]; field_simp]
      exact (iz (gu (by positivity) (by norm_num))).trans
       (by rw[ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_inv_of_pos two_pos,
            ENNReal.ofReal_ofNat])
private lemma cr : ad aEᶜ = 0:=by
 let p:ℕ->Set af:=fun n =>
  ⋃ k∈e8 (2^n), {q:af | 2*√(((n:eC)+1)*log 2) < |q (al n k)|}
 have b:aEᶜ ⊆ limsup p fi:=by
  intro q e;have hω':∀N:ℕ,∃ n ≥  N,∃k<2^n, 2*√(((n:eC)+1)*log 2) < |q (al n k)|:=by
   simpa[aE] using e
  rw[limsup_eq_iInf_iSup_of_nat];refine mem_iInter.mpr fun N=>mh ?_
  obtain⟨n,v,k,w,o⟩:=hω' N;exact⟨n,mh ⟨v,mem_iUnion₂.mpr ⟨k,eW w,o⟩⟩⟩
 refine lC b (measure_limsup_atTop_eq_zero ?_)
 refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum cY)
 rw[ENNReal.tsum_geometric];norm_num
private noncomputable def ab (b : af) (t : eC) : eC :=
 @ite eC (b∈aE) (Classical.propDecidable _) (∑' n:ℕ,aG n b t) 0
private lemma bu {e : af} (b : e ∈ aE) (t : eC) : Summable (fun n:ℕ=>aG n e t):=by
 obtain⟨N,o⟩:=b;rw[<-summable_nat_add_iff N]
 refine Summable.of_norm_bounded (a5.comp_injective (l3 N)) fun m => ?_
 simpa[Real.norm_eq_abs,bc] using cW (m+N) e t (by positivity) (o (m+N) (nJ N m))
private lemma aj (b : af) : fk (ab b):=by
 by_cases o:b∈aE
 · have p:ab b=fun t=>∑' n:ℕ,aG n b t:=by
    ext t; simp[ab,o]
   rw[p];rcases o with ⟨N,q⟩
   have hω':b∈aE:=⟨N,q⟩;have e:(fun t=>∑' n:ℕ,aG n b t) =
    fun t=>(∑ n∈e8 N,aG n b t)+∑' m:ℕ,aG (m+N) b t:=by
    ext t;exact ((bu hω' t).sum_add_tsum_nat_add N).symm
   rw[e];refine Continuous.add ?_ ?_
   · refine kY _ fun n _=>kY _ fun k _ =>
      fN.mul (db n k)
   · refine continuous_tsum (fun m=>kY _ fun k _ =>
      fN.mul (db (m+N) k))
      (a5.comp_injective (l3 N)) fun m t => ?_
     simpa[Real.norm_eq_abs,bc] using cW (m+N) b t (by positivity) (q (m+N) (nJ N m))
 · have p:ab b=fun _=>0:=by ext t; simp[ab,o]
   rw[p]; exact fN
private lemma bS (b : af) : ab b 0=0:=by
 by_cases hω:b∈aE
 · simp[ab,hω,aG,d4]
 · simp[ab,hω]
private lemma b3 (b : af) : ab b 1=0:=by
 by_cases hω:b∈aE
 · have o:∀n:ℕ,aG n b 1=0:=fun n =>
    jT fun k e=>by simp[d9 n (Finset.mem_range.mp e)]
   simp[ab,hω,o]
 · simp[ab,hω]
private lemma ag (t : eC) : fe (fun b=>ab b t):=by
 have o:(fun b=>ab b t) = aE.indicator (fun b=>∑' n:ℕ,aG n b t):=by
  ext b; by_cases h:b∈aE<;>simp[ab,h]
 rw[o];refine kW (f:=fun N b=>aE.indicator (fun e=>∑ n∈e8 N,aG n e t) b)
  (fun N=>Measurable.indicator (hJ _ fun n _ =>
   hJ _ fun k _ =>
    (g4 _).mul fM) dp) ?_
 rw[tendsto_pi_nhds];intro b;by_cases hω:b∈aE
 · simpa[indicator_of_mem hω] using (bu hω t).hasSum.tendsto_sum_nat
 · simp only[ho hω];exact gA (x:=(0:eC))
private lemma dv (N : ℕ) (a : ℕ -> eC) : ad.map (fun b:af=>∑ idx∈e8 N,a idx*b idx) =
  fy (∑ idx∈e8 N,(a idx)^2).toNNReal:=by
 have o:iIndepFun (fun idx (b:af)=>b idx) ad:=by
  simpa[ad] using nQ (P:=fun _:ℕ=>fy 1) (X:=fun _ (x:eC)=>x) (fun _=>fP)
 have p:∀idx:ℕ,fe (fun b:af=>a idx*b idx) := fun idx=>fM.mul (g4 idx)
 have hindep':iIndepFun (fun idx (b:af)=>a idx*b idx) ad :=
  o.comp (fun idx x=>a idx*x) (fun _=>measurable_const_mul _)
 have v:∀idx:ℕ,ad.map (fun b:af=>a idx*b idx) = fy ((a idx)^2).toNNReal:=by
  intro idx;have K:=(l6 (μ:=fun _:ℕ=>fy 1) idx).map_eq;have q:ad.map (fun b:af=>a idx*b idx) =
   (fy 1).map (fun x:eC=>a idx*x):=by
   rw[<-K,jv (measurable_const_mul (a idx)) (g4 idx)];rfl
  rw[q,gaussianReal_map_const_mul];congr 1
  · ring
  · ext; simp[Real.coe_toNNReal _ (sq_nonneg _)]
 induction N with
 | zero=>simp[Measure.map_const]
 | succ m ih =>
  simp_rw[g6];have n:=hindep'.indepFun_finsetSum_of_notMem p (i:=m) Finset.notMem_range_self
  have e:(∑ idx∈e8 m,fun b:af=>a idx*b idx) = fun b:af=>∑ idx∈e8 m,a idx*b idx:=by
   ext b; simp[Finset.sum_apply]
  rw[e] at n;have w:IndepFun (fun b:af=>∑ idx∈e8 m,a idx*b idx) (fun b:af=>a m*b m) ad:=n
  have J:=gaussianReal_add_gaussianReal_of_indepFun w ih (v m)
  have E:((fun b:af=>∑ idx∈e8 m,a idx*b idx) + (fun b:af=>a m*b m)) =
   fun b=>(∑ idx∈e8 m,a idx*b idx)+a m*b m:=rfl
  rw[<-E,J,lF];congr 1;rw[Real.toNNReal_add (ku fun _ _=>iQ _) (iQ _)]
private lemma dd {R : Type*} [AddCommMonoid R] (N : ℕ) (F : ℕ -> ℕ -> R) :
 ∑ n∈e8 N,∑ k∈e8 (2^n),F n k = ∑ v∈e8 (2^N-1), (@dite R (∃p:ℕ × ℕ,p.1<N/\p.2<2^p.1/\al p.1 p.2=v)
    (Classical.propDecidable _)
    (fun h=>F (Classical.choose h).1 (Classical.choose h).2) (fun _=>0)):=by
 classical
 rw[Finset.sum_sigma'];refine Finset.sum_bij_ne_zero (fun p _ _=>al p.1 p.2) ?_ ?_ ?_ ?_
 · intro p o _;simp only[oE,iv] at o;exact eW (cN o.1 o.2)
 · intro K e _ J b _ Q;simp only[oE,iv] at e b;obtain⟨T,U⟩:=c6 e.2 b.2 Q;cases K; cases J; simp_all
 · intro v _ w;by_cases h:∃p:ℕ × ℕ,p.1<N/\p.2<2^p.1/\al p.1 p.2=v
   · have E:=Classical.choose_spec h
     refine⟨⟨(Classical.choose h).1,(Classical.choose h).2⟩,?_,?_,E.2.2⟩
     · exact Finset.mem_sigma.mpr ⟨eW E.1,eW E.2.1⟩
     · rw[lb h] at w; exact w
   · exact absurd (dif_neg h) w
 · intro p o _;simp only[oE,iv] at o;have O:∃q:ℕ × ℕ,q.1<N/\q.2<2^q.1/\al q.1 q.2=al p.1 p.2 :=
    ⟨(p.1,p.2),o.1,o.2,rfl⟩
   rw[lb O];have E:=Classical.choose_spec O;obtain⟨T,U⟩:=c6 E.2.1 o.2 E.2.2;rw[T,U]
private lemma ak : gX ad ab:=by
 refine⟨inferInstance,fun b=>⟨(aj b).continuousOn, bS b,b3 b⟩,fun t _=>ag t,?_⟩
 intro m c t ht
 classical
 let X:af->eC:=fun b=>∑ i,c i*ab b (t i)
 let R:ℕ->af->eC:=fun N b =>
  ∑ n∈e8 N,∑ k∈e8 (2^n), (∑ i,c i*ar n k (t i))*b (al n k)
 let v:eC:=∑ i,∑ j,c i*c j*gg (t i) (t j);let vN:ℕ->eC:=fun N =>
  ∑ n∈e8 N,∑ k∈e8 (2^n),(∑ i,c i*ar n k (t i))^2
 have O:fe X := hJ _ fun i _=>fM.mul (ag (t i))
 have o:∀N,fe (R N):=fun N =>
  hJ _ fun n _=>hJ _ fun k _ =>
   fM.mul (g4 _)
 have K:∀N:ℕ,ad.map (R N)=fy (vN N).toNNReal:=by
  intro N;let a:ℕ->eC:=fun idx =>
   if h:∃p:ℕ × ℕ,p.1<N/\p.2<2^p.1/\al p.1 p.2=idx then
    ∑ i,c i*ar (Classical.choose h).1 (Classical.choose h).2 (t i)
   else 0
  have h6:R N=fun b=>∑ idx∈e8 (2^N-1),a idx*b idx:=by
   ext b;dsimp only[R];rw[dd N (fun n k =>
    (∑ i,c i*ar n k (t i))*b (al n k))]
   refine ga rfl fun idx _ => ?_
   by_cases h:∃p:ℕ × ℕ,p.1<N/\p.2<2^p.1/\al p.1 p.2=idx
   · have hs:=Classical.choose_spec h;simp only[a,lb h,hs.2.2]
   · simp only[a,dif_neg h,ka]
  have W:vN N=∑ idx∈e8 (2^N-1),(a idx)^2:=by
   dsimp only[vN];rw[dd N (fun n k=>(∑ i,c i*ar n k (t i))^2)];refine ga rfl fun idx _ => ?_
   by_cases h:∃p:ℕ × ℕ,p.1<N/\p.2<2^p.1/\al p.1 p.2=idx
   · simp only[a,lb h]
   · simp only[a,dif_neg h,n3 mJ]
  rw[h6,W];exact dv (2^N-1) a
 have q:Tendsto vN fi (fE v):=by
  have h7:Tendsto (fun N:ℕ=>∑ i,∑ j,c i*c j * (∑ n∈e8 N,∑ k∈e8 (2^n),
    ar n k (t i)*ar n k (t j))) fi (fE v) :=
   kt _ fun i _=>kt _ fun j _ =>
    (cX (ht i) (ht j)).const_mul _
  refine h7.congr fun N => ?_
  dsimp only[vN]
  trans ∑ n∈e8 N,∑ i,∑ k∈e8 (2^n),∑ j, c i*c j*(ar n k (t i)*ar n k (t j))
  · have h1:∀i,∑ j,c i*c j * (∑ n∈e8 N,∑ k∈e8 (2^n), ar n k (t i)*ar n k (t j)) =
     ∑ n∈e8 N,∑ k∈e8 (2^n),∑ j, c i*c j*(ar n k (t i)*ar n k (t j)):=fun i=>by
     simp_rw[gN];rw[kg];exact ga rfl fun _ _=>kg
    simp_rw[h1];exact kg
  · refine ga rfl fun n _ => ?_
    rw[kg];refine ga rfl fun k _ => ?_
    simp_rw[sq,jp,gN];exact ga rfl fun i _=>ga rfl fun j _=>by ring
 have Q:∀ᵐ b∂ad,Tendsto (fun N=>R N b) fi (fE (X b)):=by
  have Z:∀ᵐ b∂ad,b∈aE:=by rw[ae_iff]; exact cr
  filter_upwards[Z] with b hω
  have h7:Tendsto (fun N=>∑ i,c i*(∑ n∈e8 N,aG n b (t i))) fi (fE (X b)):=by
   refine kt _ fun i _ => ?_
   have hs:ab b (t i)=∑' n:ℕ,aG n b (t i):=jN hω;rw[hs]
   exact ((bu hω (t i)).hasSum.tendsto_sum_nat).const_mul (c i)
  refine h7.congr fun N => ?_
  dsimp only[R,aG];simp_rw[gN,jp];rw[kg];refine ga rfl fun n _ => ?_
  rw[kg];exact ga rfl fun k _=>ga rfl fun i _=>by ring
 refine ll (funext fun w => ?_)
 have J:Tendsto (fun N=>charFun (ad.map (R N)) w) fi (fE (charFun (ad.map X) w)):=by
  have e:∀(Y:af->eC),fe Y -> charFun (ad.map Y) w=∫ b,gE ((w*Y b:eC)*I)∂ad:=by
   intro Y hY;rw[j6,gz hY.aemeasurable (by fun_prop)];refine gb (eM fun b => ?_)
   push_cast; ring
  simp_rw[e _ (o _),e X O];refine gw (fun _=>(1:eC)) (fun N=>by have:=o N; fun_prop) (f7 1)
   (fun _=>eM fun _=>kP (hX _)) ?_
  filter_upwards[Q] with b hω
  have hc:Continuous (fun r:eC=>gE ((w*r:eC)*I)):=by fun_prop
  exact hc.continuousAt.tendsto.comp hω
 have E:Tendsto (fun N=>charFun (ad.map (R N)) w) fi (fE (charFun (fy v.toNNReal) w)):=by
  have u0:0<=v:=br c ht;have U:∀N,0<=vN N:=fun _ =>
   ku fun _ _=>ku fun _ _=>iQ _
  have u1:∀N,charFun (ad.map (R N)) w = gE (-((vN N:ℂ)*(w:ℂ)^2/2)):=fun N=>by
   rw[K N,jy,g9 _ (U N)];simp
  have T:charFun (fy v.toNNReal) w = gE (-((v:ℂ)*(w:ℂ)^2/2)):=by rw[jy,g9 _ u0];simp
  simp_rw[u1,T];have h0:fk (fun r:eC=>gE (-((r:ℂ)*(w:ℂ)^2/2))):=by fun_prop
  exact h0.continuousAt.tendsto.comp q
 exact ie J E
private abbrev cd (d : ℕ) : Type:=Fin d->af
private noncomputable def ba (d : ℕ) : fI (cd d) := Measure.pi (fun _:Fin d=>ad)
private instance instIsProbTupleProd (d : ℕ) : IsProbabilityMeasure (ba d):=by
 unfold ba; infer_instance
private noncomputable def aS (d : ℕ) (r : Fin d) (b : cd d) (t : eC) : eC := ab (b r) t
private lemma aK (d : ℕ) : il d (ba d) (aS d):=by
 refine⟨inferInstance, fun r ω=>⟨(aj _).continuousOn,bS _,b3 _⟩, fun r t _=>(ag t).comp (g4 r),?_⟩
 intro m c t ht;let f:Fin d->af->eC:=fun r g=>∑ i,c r i*ab g (t i)
 have b:∀r,fe (f r):=fun r =>
  hJ _ fun i _=>fM.mul (ag (t i))
 let Y:Fin d->cd d->eC:=fun r ω=>f r (ω r)
 have p:∀r,fe (Y r):=fun r=>(b r).comp (g4 r)
 have e:iIndepFun Y (ba d):=by
  simpa[Y,ba] using iIndepFun_pi (μ:=fun _:Fin d=>ad) (X:=f) (fun r=>(b r).aemeasurable)
 have q:∀r,(ba d).map (Y r) = fy (∑ i,∑ j,c r i*c r j*gg (t i) (t j)).toNNReal:=by
  intro r;have K:=(measurePreserving_eval (fun _:Fin d=>ad) r).map_eq
  have N:(ba d).map (Y r)=ad.map (f r):=by rw[<-K,jv (b r) (g4 r)];rfl
  rw[N];exact ak.2.2.2 m (c r) t ht
 have J:∀r,0<=∑ i,∑ j,c r i*c r j*gg (t i) (t j) := fun r=>br (c r) ht
 have w:∀s:Finset (Fin d), (ba d).map (fun ω=>∑ r∈s,Y r ω) = fy
    (∑ r∈s,∑ i,∑ j,c r i*c r j*gg (t i) (t j)).toNNReal:=by
  intro s;induction s using kw with
  | empty=>simp[Measure.map_const]
  | @insert r₀ s hr₀ ih =>
   simp_rw[lE hr₀];have o:=e.indepFun_finsetSum_of_notMem p hr₀
   have n:(∑ r∈s,Y r)=fun ω=>∑ r∈s,Y r ω:=by ext ω; simp[Finset.sum_apply]
   rw[n] at o;have E:=gaussianReal_add_gaussianReal_of_indepFun o.symm (q r₀) ih
   have v:(Y r₀+fun ω=>∑ r∈s,Y r ω) = fun ω=>Y r₀ ω+∑ r∈s,Y r ω:=rfl
   rw[<-v,E,lF];congr 1;rw[<-Real.toNNReal_add (J r₀) (ku fun r _=>J r)]
 exact w Finset.univ
private lemma cf {d M : ℕ} {w : Type*} [MeasurableSpace w] {P : fI w} {B : Fin d -> w -> eC -> eC}
 (n : il d P B) {t : Fin M -> eC} (ht : ∀ j, t j ∈ eE)
 (L : fS (Fin d × Fin M -> eC)) :
 charFunDual (P.map (fun e (p:Fin d × Fin M)=>B p.1 e (t p.2))) L = charFun (fy (∑ r,∑ i,∑ j,
   L (Pi.single (r,i) 1)*L (Pi.single (r,j) 1)*gg (t i) (t j)).toNNReal) 1:=by
 have:fF P:=n.1;let c:Fin d->Fin M->eC:=fun r j=>L (Pi.single (r,j) 1)
 have E:∀v:Fin d × Fin M->eC,L v=∑ r,∑ j,c r j*v (r,j):=fun v=>by
  conv_lhs=>rw[show v=∑ p:Fin d × Fin M,v p•Pi.single p (1:eC) from by
   ext q; simp[Finset.sum_apply,Pi.single_apply]]
  rw[map_sum,Fintype.sum_prod_type];exact ga rfl fun r _=>ga rfl fun j _=>by simp[c,mul_comm]
 have o:fe (fun e (p:Fin d × Fin M)=>B p.1 e (t p.2)) := gT fun p=>n.2.2.1 p.1 (t p.2) (ht p.2)
 have b:fe (fun e=>∑ r,∑ j,c r j*B r e (t j)) := hJ _ fun r _=>hJ _ fun j _ =>
   fM.mul (n.2.2.1 r (t j) (ht j))
 rw[jK,gz o.aemeasurable (by fun_prop), fy,gg,<-n.2.2.2 M c t ht,j6,gz b.aemeasurable (by fun_prop)]
 exact gb (eM fun e=>by simp[E])
private lemma cH {d M : ℕ} {e : Type*} [MeasurableSpace e] {P₁ : fI e} {o : Fin d -> e -> eC -> eC}
 {b : Type*} [MeasurableSpace b] {P₂ : fI b} {n : Fin d -> b -> eC -> eC}
 (h₁ : il d P₁ o) (h₂ : il d P₂ n)
 {t : Fin M -> eC} (ht : ∀ j, t j ∈ eE) :
 P₁.map (fun ω (p:Fin d × Fin M)=>o p.1 ω (t p.2)) =
  P₂.map (fun ω (p:Fin d × Fin M)=>n p.1 ω (t p.2)):=by
 have:fF P₁:=h₁.1;have:fF P₂:=h₂.1;have v:fe (fun ω (p:Fin d × Fin M)=>o p.1 ω (t p.2)) :=
  gT fun p=>h₁.2.2.1 p.1 (t p.2) (ht p.2)
 have q:fe (fun ω (p:Fin d × Fin M)=>n p.1 ω (t p.2)) := gT fun p=>h₂.2.2.1 p.1 (t p.2) (ht p.2)
 have:fF (P₁.map (fun ω (p:Fin d × Fin M)=>o p.1 ω (t p.2))) := gx v.aemeasurable
 have:fF (P₂.map (fun ω (p:Fin d × Fin M)=>n p.1 ω (t p.2))) := gx q.aemeasurable
 refine lG (funext fun L => ?_)
 rw[cf h₁ ht L,cf h₂ ht L]
private lemma b6 {o : Type*} [MeasurableSpace o]
 {P : fI o} [IsProbabilityMeasure P] {Z : o -> gf} {ZM : ℕ -> o -> gf}
 (q : fe Z) (e : ∀ M, fe (ZM M))
 (ht : ∀ n, Tendsto (fun M => ZM M n) fi (fE (Z n))) (p : gf) :
 Tendsto (fun M=>∫ z,gE ((eY z p:eC)*I)∂(P.map (ZM M))) fi
  (fE (∫ z,gE ((eY z p:eC)*I)∂(P.map Z))):=by
 let φ:gf->ℂ:=fun z=>gE ((eY z p:eC)*I)
 have b:fk φ := kB.comp ((kU.comp (fO.inner fN)).mul fN)
 rw[gz q.aemeasurable b.aestronglyMeasurable];refine (gw (fun _=>(1:eC))
  (fun M=>(b.measurable.comp (e M)).aestronglyMeasurable) (f7 1)
  (fun _=>eM fun _=>kP (hX _))
  (eM fun n=>(b.tendsto (Z n)).comp (ht n))).congr fun M =>
  (gz (e M).aemeasurable b.aestronglyMeasurable).symm
private lemma ea {d : ℕ} {e : Type*} [MeasurableSpace e] {q : fI e} {E : Fin d -> e -> eC -> eC}
 {b : Type*} [MeasurableSpace b] {o : fI b} {w : Fin d -> b -> eC -> eC}
 (h₁ : il d q E) (h₂ : il d o w)
 (J : (Fin d -> eC) -> eC) (K : fk J) (M : ℕ) :
 q.map (fun N=>fW (bk (M+1) (fun j=>J (fun r=>E r N ((j:eC)/(M+1:ℕ)))))) =
 o.map (fun N=>fW (bk (M+1) (fun j=>J (fun r=>w r N ((j:eC)/(M+1:ℕ)))))):=by
 let t:Fin (M+1)->eC:=fun j=>(j:eC)/(M+1:ℕ)
 have ht:∀j,t j∈eE:=fun j =>
  ⟨by positivity,(jd (by positivity:(0:eC)<((M+1:ℕ):eC))).mpr
       (by exact_mod_cast g3 j.2)⟩
 let Φ:(Fin d × Fin (M+1)->eC)->L2Unit := fun v=>fW (bk (M+1) (fun j=>J (fun r=>v (r,j))))
 have n:fe Φ := (a4 (M+1)).comp (gT fun j =>
   K.measurable.comp (gT fun r=>g4 (r,j)))
 have h1:=kF (Measure.map Φ) (cH h₁ h₂ ht);rwa[jv n (gT fun p=>h₁.2.2.1 p.1 _ (ht p.2)),
  jv n (gT fun p=>h₂.2.2.1 p.1 _ (ht p.2))] at h1
private lemma cQ {d : ℕ} {e : Type*} [MeasurableSpace e] {P : fI e}
 {B : Fin d -> e -> eC -> eC} (p : il d P B)
 (n : (Fin d -> eC) -> eC) (b : fk n) (M : ℕ) :
 fe (fun o=>fW (bk (M+1) (fun j=>n (fun r=>B r o ((j:eC)/(M+1:ℕ)))))):=by
 have ht:∀j:Fin (M+1),((j:eC)/(M+1:ℕ))∈eE:=fun j =>
  ⟨by positivity,(jd (by positivity:(0:eC)<((M+1:ℕ):eC))).mpr
       (by exact_mod_cast g3 j.2)⟩
 exact (a4 (M+1)).comp (gT fun j =>
  b.measurable.comp (gT fun r=>p.2.2.1 r _ (ht j)))
private lemma cR {d : ℕ} {n : Type*} [MeasurableSpace n] {P : fI n}
 {B : Fin d -> n -> eC -> eC} (p : il d P B)
 (o : (Fin d -> eC) -> eC) (b : fk o) :
 fe (fun e=>fW (fun x=>o (fun r=>B r e x))) :=
 ah (fun e=>b.comp_continuousOn (nZ fun r=>(p.2.1 r e).1))
  fun t ht=>b.measurable.comp (gT fun r=>p.2.2.1 r t ht)
private noncomputable def cI {d : ℕ} {b : Type*} (B : Fin d -> b -> eC -> eC)
 (n : (Fin d -> eC) -> eC) (M : ℕ) (e : b) : L2Unit :=
 fW (bk (M+1) (fun j=>n (fun r=>B r e ((j:eC)/(M+1:ℕ)))))
private noncomputable def b8 {d : ℕ} {b : Type*} (B : Fin d -> b -> eC -> eC)
 (n : (Fin d -> eC) -> eC) (e : b) : L2Unit :=
 fW (fun x=>n (fun r=>B r e x))
private lemma b7 {d : ℕ} {p : Type*} [MeasurableSpace p] {P₁ : fI p} {e : Fin d -> p -> eC -> eC}
 {o : Type*} [MeasurableSpace o] {P₂ : fI o} {b : Fin d -> o -> eC -> eC}
 (h₁ : il d P₁ e) (h₂ : il d P₂ b)
 (n : (Fin d -> eC) -> eC) (q : fk n) :
 P₁.map (fun v=>fW (fun x=>n (fun r=>e r v x))) = P₂.map (fun v=>fW (fun x=>n (fun r=>b r v x))):=by
 change P₁.map (b8 e n)=P₂.map (b8 b n);have:fF P₁:=h₁.1;have:fF P₂:=h₂.1
 have E:fe (b8 e n):=cR h₁ n q;have w:fe (b8 b n):=cR h₂ n q;have K:∀M,fe (cI e n M):=cQ h₁ n q
 have J:∀M,fe (cI b n M):=cQ h₂ n q;have O:∀v,Tendsto (fun M=>cI e n M v) fi (fE (b8 e n v)) :=
  fun v=>a0 (f:=fun x=>n (fun r=>e r v x)) (q.comp_continuousOn (nZ fun r=>(h₁.2.1 r v).1))
 have N:∀v,Tendsto (fun M=>cI b n M v) fi (fE (b8 b n v)) :=
  fun v=>a0 (f:=fun x=>n (fun r=>b r v x)) (q.comp_continuousOn (nZ fun r=>(h₂.2.1 r v).1))
 have Q:∀M,P₁.map (cI e n M)=P₂.map (cI b n M) := ea h₁ h₂ n q;have:fF (P₁.map (b8 e n)) :=
  gx E.aemeasurable
 have:fF (P₂.map (b8 b n)) := gx w.aemeasurable;refine ll (funext fun R => ?_)
 rw[kI,kI];exact ie ((b6 E K O R).congr fun M=>kF (fun T=>∫ z,gE ((eY z R:eC)*I)∂T)
   (Q M)) (b6 w J N R)
private lemma aZ {e : Type*} [MeasurableSpace e] {P : fI e} {n : e -> eC -> eC} (b : gX P n) :
 il 1 P (fun _=>n):=by
 refine⟨b.1,fun _=>b.2.1,fun _=>b.2.2.1,fun m c t ht => ?_⟩
 simpa using b.2.2.2 m (c 0) t ht
private lemma dw {e : Type*} [MeasurableSpace e]
 {P : fI e} {B : Fin 1 -> e -> eC -> eC} (b : il 1 P B) :
 gX P (B 0):=by
 refine⟨b.1,b.2.1 0,b.2.2.1 0,fun m c t ht => ?_⟩
 simpa using b.2.2.2 m (fun _=>c) t ht

/-- Unconditional existence and uniqueness of the standard Brownian bridge law `μ^β` on
`(L^2(0, 1), B(L^2(0, 1)))`, constructed via the Levy-Ciesielski Schauder expansion. -/
theorem brownianBridgeLaw_exists_unique :
    ∃! μ : Measure L2Unit, IsBrownianBridgeLaw μ := by
 refine⟨ad.map (fun b=>fW (ab b)), ⟨af,inferInstance,ad,ab,ak,rfl⟩,?_⟩
 rintro μ ⟨Ω,mΩ,P,β,hβ,rfl⟩;let _:MeasurableSpace Ω:=mΩ;simpa using b7 (aZ hβ) (aZ ak) (fun v=>v 0)
  (jY 0)

/-- Unconditional existence and uniqueness of the reflected Brownian bridge law `μ^{|β|}` on
`(L^2(0, 1), B(L^2(0, 1)))`. -/
theorem reflectedBrownianBridgeLaw_exists_unique :
    ∃! μ : Measure L2Unit, IsReflectedBrownianBridgeLaw μ := by
 refine⟨ad.map (fun b=>fW (fun x=>|ab b x|)), ⟨af,inferInstance,ad,ab,ak,rfl⟩,?_⟩
 rintro μ ⟨Ω,mΩ,P,β,hβ,rfl⟩;let _:MeasurableSpace Ω:=mΩ;simpa using b7 (aZ hβ)
  (aZ ak) (fun v=>|v 0|)
  ((jY 0).abs)

/-- Unconditional existence and uniqueness of the `d`-dimensional Bessel bridge law `μ^{(d)}` on
`(L^2(0, 1), B(L^2(0, 1)))` for every dimension `d : ℕ`, together with exact identification
`IsBesselBridgeLaw 1 μ ↔ IsReflectedBrownianBridgeLaw μ`. -/
theorem besselBridgeLaw_exists_unique (d : ℕ) :
    (∃! μ : Measure L2Unit, IsBesselBridgeLaw d μ) ∧
      ∀ ν : Measure L2Unit, IsBesselBridgeLaw 1 ν ↔ IsReflectedBrownianBridgeLaw ν := by
 refine⟨⟨(ba d).map (fun b=>fW (radialPath (aS d) b)), ⟨cd d,inferInstance,ba d,aS d,
   aK d,rfl⟩,?_⟩,fun ν => ?_⟩
 · rintro μ ⟨Ω,mΩ,P,B,hB,rfl⟩;let _:MeasurableSpace Ω:=mΩ;exact b7 hB (aK d)
    (fun v=>√(∑ r:Fin d,(v r)^2)) (by fun_prop)
 · constructor
   · rintro⟨Ω,mΩ,P,B,hB,rfl⟩;let _:MeasurableSpace Ω:=mΩ;refine⟨Ω,mΩ,P,B 0,dw hB,?_⟩
     congr 1; ext b; congr 1; ext x;simp[radialPath,Real.sqrt_sq_eq_abs]
   · rintro⟨Ω,mΩ,P,β,hβ,rfl⟩;let _:MeasurableSpace Ω:=mΩ;refine⟨Ω,mΩ,P,fun _=>β,aZ hβ,?_⟩
     congr 1; ext b; congr 1; ext x;simp[radialPath,Real.sqrt_sq_eq_abs]
/-! ## Section 3: Exact Multipoint Boundary Limit and Vector-fI Refutation -/
private lemma aH {m : ℕ} (hm : 1 ≤ m) {x : eC} (e : x < 0 ∨ 1 < x) : iteratedDeriv m e4 x=0:=by
 obtain⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:m≠0);rcases e with hlt | hgt
 · have b:e4 =ᶠ[fE x] (fun _:eC=>(0:eC)):=by
    filter_upwards[k9 hlt] with y hy
    exact iB (g3 hy)
   rw[b.iteratedDeriv_eq,nY];simp
 · have b:e4 =ᶠ[fE x] (fun _:eC=>(1:eC)):=by
    filter_upwards[nh hgt] with y hy
    exact hQ (g3 hy)
   rw[b.iteratedDeriv_eq,nY];simp
private lemma av (x : eC) : 0<=eX x := Real.smoothTransition.monotone.deriv_nonneg
private lemma bN {x : eC} (q : x ≤ 0) : eX x=0:=by
 have b:fk (eX) := (gl (n:=2)).continuous_deriv (by norm_num);rcases lt_or_eq_of_le q with hlt | rfl
 · simpa[iteratedDeriv_one] using aH kj (Or.inl hlt)
 · have o:Tendsto (fun n:ℕ=>eX (-(((n:eC)+1)⁻¹))) fi (fE (eX 0)):=by
    refine (b.continuousAt.tendsto).comp ?_
    have h1:Tendsto (fun n:ℕ=>((n:eC)+1)⁻¹) fi (fE 0) :=
     nx.comp (tendsto_natCast_atTop_atTop.atTop_add gA)
    simpa using h1.neg
   have p:∀n:ℕ,eX (-(((n:eC)+1)⁻¹))=0:=fun n=>by
    have e:-(((n:eC)+1)⁻¹)<0:=neg_neg_of_pos (by positivity);simpa[iteratedDeriv_one] using
     aH kj (Or.inl e)
   simp_rw[p] at o;exact ie o gA
private lemma bl {x : eC} (q : 1 ≤ x) : eX x=0:=by
 have b:fk (eX) := (gl (n:=2)).continuous_deriv (by norm_num);rcases lt_or_eq_of_le q with e | rfl
 · simpa[iteratedDeriv_one] using aH kj (Or.inr e)
 · have o:Tendsto (fun n:ℕ=>eX (1+((n:eC)+1)⁻¹)) fi (fE (eX 1)):=by
    refine (b.continuousAt.tendsto).comp ?_
    have h1:Tendsto (fun n:ℕ=>((n:eC)+1)⁻¹) fi (fE 0) :=
     nx.comp (tendsto_natCast_atTop_atTop.atTop_add gA)
    simpa using h1.const_add (1:eC)
   have p:∀n:ℕ,eX (1+((n:eC)+1)⁻¹)=0:=fun n=>by
    have e:(1:eC)<1+((n:eC)+1)⁻¹:=lt_add_of_pos_right 1 (by positivity)
    simpa[iteratedDeriv_one] using aH kj (Or.inr e)
   simp_rw[p] at o;exact ie o gA
private lemma bD (m : ℕ) : ∃C:eC,0<=C/\∀x:eC,|iteratedDeriv m e4 x|<=C:=by
 rcases oe m with rfl | hm
 · refine⟨1,zero_le_one,fun x => ?_⟩
   rw[iteratedDeriv_zero,f6 (f1 x)];exact gi x
 · have b:fk (iteratedDeriv m e4) := (gl (n:=(m:ℕ∞))).continuous_iteratedDeriv m kj
   obtain⟨C,o⟩:=iJ.exists_bound_of_continuousOn (s:=Icc (-1:eC) 2) b.continuousOn
   refine⟨max C 0,gB _ _,fun x => ?_⟩
   by_cases hx:x∈Icc (-1:eC) 2
   · exact le_trans (by simpa[Real.norm_eq_abs] using o x hx) (gv _ _)
   · have e:x<0\/1<x:=by
      rw[nP,nL,nU,nU] at hx;rcases hx with h1 | h2
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
     rw[aH hm e,l8];exact gB _ _
private lemma ax : ∃C:eC,0<=C/\∀x:eC,|eX x|<=C:=by
 obtain⟨C,b,e⟩:=bD 1;exact⟨C,b,fun x=>by simpa[iteratedDeriv_one] using e x⟩
private lemma bI : ∫ u in (0:eC)..1,eX u=1:=by
 have b:fk (eX) := (gl (n:=2)).continuous_deriv (by norm_num)
 rw[intervalIntegral.integral_deriv_eq_sub (fun x _=>((gl (n:=1)).differentiable
   lr).differentiableAt)
  (b.intervalIntegrable 0 1)]
 simp[Real.smoothTransition.one_of_one_le le_rfl,Real.smoothTransition.zero_of_nonpos le_rfl]
private lemma bm : fl (⊤:ℕ∞) stdBump:=by
 unfold stdBump;exact ((gl.comp (iX.add mK)).mul (gl.comp (iX.sub mK)))
private lemma de (u : eC) : 0<=j2 u := gk (f1 _) (f1 _)
private lemma dN (u : eC) : j2 u<=1 := mul_le_one₀ (gi _) (f1 _) (gi _)
private lemma eb : j2 0=1:=by simp[stdBump]
private lemma aT {u : eC} (hu : 1 ≤ |u|) : j2 u=0:=by
 unfold j2 stdBump;rcases le_abs.mp hu with h1 | h2
 · rw[iB (by linarith:1-u<=0),jh]
 · rw[iB (by linarith:1+u<=0),ka]
private lemma dq : fs stdBump:=by
 refine HasCompactSupport.of_support_subset_isCompact (iJ (a:=(-1:eC)) (b:=1)) ?_
 intro u hu;rw[Function.mem_support] at hu;by_contra hnot
 apply hu
 refine aT ?_
 rw[nP,nL,nU,nU] at hnot;rcases hnot with h1 | h2
 · rw[kC (by linarith)]; linarith
 · rw[gF (by linarith)]; linarith
private lemma cF : fb j2 volume := bm.continuous.integrable_of_hasCompactSupport dq
private lemma bG : 0<stdBumpMass:=by
 unfold stdBumpMass;exact (integral_pos_iff_support_of_nonneg de cF).mpr<|by
  have b:fk stdBump:=bm.continuous;have e:(0:eC)∈Function.support stdBump:=by simp[eb]
  exact (b.isOpen_support).measure_pos volume ⟨0,e⟩
private lemma d5 : g0<=2:=by
 unfold g0 stdBumpMass
 calc ∫ u:eC,j2 u
   _ <= ∫ u:eC,(Icc (-1:eC) 1).indicator (fun _=>(1:eC)) u:=by
      refine ly cF
       ((ln (hs:=l1.ne)).integrable_indicator
       ja) fun u => ?_
      by_cases hu:u∈Icc (-1:eC) 1
      · simp[hu,dN u]
      · have b:1<=|u|:=by
         rw[nP,nL,nU,nU] at hu
         rcases hu with h1 | h2
         · rw[kC (by linarith)]; linarith
         · rw[gF (by linarith)]; linarith
        simp[hu,aT b]
   _ = 2:=by
      rw[k7 _ ja,gC,jE,
       Measure.real,nH]
      norm_num
private lemma a6 (a δ x : eC) : 0<=f8 a δ x:=by
 unfold f8 mollifier;split_ifs with hδ
 · exact gk (eR (gk (g3 hδ) (g3 bG))) (de _)
 · exact kj
private lemma aV {a δ x : eC} (b : 0 < δ) (e : δ ≤ |x - a|) : f8 a δ x=0:=by
 simp only[mollifier,jN b];have h1:1<=|(x-a)/δ|:=by rw[abs_div,gF b,lf b]; exact e
 rw[<-j2,aT h1,jh]
private lemma aD (a δ : eC) : fj (f8 a δ):=by
 by_cases hδ:0<δ
 · have b:fk (f8 a δ):=by
    have e:f8 a δ=fun x=>(δ*g0)⁻¹*j2 ((x-a)/δ):=by ext x; simp[mollifier,hδ]
    rw[e];exact fN.mul (bm.continuous.comp (by fun_prop))
   exact aa b.continuousOn
 · have e:f8 a δ=fun _=>0:=by ext x; simp[mollifier,hδ]
   rw[e]; exact jj 0
private lemma aW {a δ : eC} (b : 0 < δ) (w : 0 < a - δ) (v : a + δ < 1) : ∫ x,f8 a δ x∂e5=1:=by
 have e:g0≠0:=gW bG;have o:∫ x,f8 a δ x∂e5=∫ x:eC,f8 a δ x:=by
  unfold e5 unitMeasure;refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x p => ?_
  refine aV b ?_
  rw[mem_Ioo,nL,not_lt,not_lt] at p;by_contra hlt
  rw[nU,mU] at hlt;exact (show x∈eF from ⟨by linarith,by linarith⟩)|>fun q =>
   by rcases p with h1 | h2<;>linarith[q.1,q.2]
 rw[o];have n:(fun x:eC=>f8 a δ x) = fun x=>(δ*g0)⁻¹*j2 (δ⁻¹*x+(-a*δ⁻¹)):=by
  ext x; simp only[mollifier,jN b]; congr 2; ring
 rw[n,gh, mv (fun u=>j2 (u + -a*δ⁻¹)) (a:=δ⁻¹), integral_add_right_eq_self j2 (-a*δ⁻¹)]
 simp only[inv_inv,gF b,gC];exact inv_mul_cancel₀ (mul_ne_zero (gW b) e)
private lemma df {a δ : eC} (n : 0 < δ) : ‖fW (f8 a δ)‖<=√2/(g0*√δ):=by
 have p:0<stdBumpMass:=bG;have E:‖fW (f8 a δ)‖^2<=(√2/(g0*√δ))^2:=by
  rw[aR (aD a δ)];have v:∀x:eC,(f8 a δ x)^2<=(δ*g0)⁻¹*f8 a δ x:=by
   intro x;simp only[mollifier,jN n];have N:j2 ((x-a)/δ)<=1:=dN _;have O:0<=j2 ((x-a)/δ):=de _
   have K:0<=(δ*g0)⁻¹:=by positivity
   calc ((δ*g0)⁻¹*j2 ((x-a)/δ))^2
     _ = ((δ*g0)⁻¹)^2*(j2 ((x-a)/δ)*j2 ((x-a)/δ)):=by ring
     _<=((δ*g0)⁻¹)^2*(1*j2 ((x-a)/δ)):=by gcongr
     _ = (δ*g0)⁻¹*((δ*g0)⁻¹*j2 ((x-a)/δ)):=by ring
  have e:fb (f8 a δ) volume:=by
   have q:f8 a δ=fun x=>(δ*g0)⁻¹*j2 ((x-a)/δ):=by ext x; simp[mollifier,n]
   rw[q];have w:(fun x:eC=>j2 ((x-a)/δ)) = fun x=>j2 (δ⁻¹*x+(-a*δ⁻¹)):=by ext x; congr 1; ring
   exact ((cF.comp_add_right (-a*δ⁻¹)).comp_mul_left' (inv_ne_zero (gW n)) |>.congr (eM fun x =>
     (congr_fun w x).symm)).const_mul _
  have b:∫ x:eC,f8 a δ x=1:=by
   have q:(fun x:eC=>f8 a δ x) = fun x=>(δ*g0)⁻¹*j2 (δ⁻¹*x+(-a*δ⁻¹)):=by
    ext x; simp only[mollifier,jN n]; congr 2; ring
   rw[q,gh, mv (fun u=>j2 (u + -a*δ⁻¹)) (a:=δ⁻¹), integral_add_right_eq_self j2 (-a*δ⁻¹)]
   simp only[inv_inv,gF n,gC];exact inv_mul_cancel₀ (mul_ne_zero (gW n) (gW p))
  have o:fb (f8 a δ) e5:=e.restrict
  calc ∫ x,(f8 a δ x)^2∂e5
    _ <= ∫ x,(δ*g0)⁻¹*f8 a δ x∂e5 :=
       ly (aD a δ).integrable_sq (o.const_mul _) v
    _ = (δ*g0)⁻¹*∫ x,f8 a δ x∂e5:=gh _ _
    _<=(δ*g0)⁻¹*∫ x:eC,f8 a δ x:=by
       refine f2 ?_ (by positivity)
       exact nl e (eM (a6 a δ))
    _ = 1/(δ*g0):=by rw[b,jE,mT]
    _<=2/(g0^2*δ):=by
       rw[div_le_div_iff₀ (by positivity) (by positivity)]
       have J:=d5
       have:g0^2*δ<=2*(δ*g0):=by
        calc g0^2*δ=g0*(δ*g0):=by ring
          _<=2*(δ*g0):=f4 J (by positivity)
       linarith
    _ = (√2/(g0*√δ))^2:=by rw[nd,la,hH (by norm_num),hH (g3 n)]
 exact lK E (by positivity)
private lemma bV {a δ : eC} (p : 0 < δ)
 (v : 0 < a - δ) (q : a + δ < 1) {f : eC -> eC} (hf : ff f (eE)) :
 |eY (fW (f8 a δ)) (fW f)-f a| <= ∫ x,f8 a δ x * |f x-f a|∂e5:=by
 have o:fj f:=aa hf;have b:fj (f8 a δ):=aD a δ;rw[aq b o];have n:=aW p v q
 have e:(∫ x,f8 a δ x*f x∂e5)-f a = ∫ x,f8 a δ x*(f x-f a)∂e5:=by
  have h1:fb (fun x=>f8 a δ x*f x) e5:=b.integrable_mul o;have h2:fb (fun x=>f8 a δ x*f a) e5 :=
   (b.integrable kb).mul_const (f a)
  calc (∫ x,f8 a δ x*f x∂e5)-f a
    _ = (∫ x,f8 a δ x*f x∂e5) -
       (∫ x,f8 a δ x∂e5)*f a:=by rw[n,iH]
    _ = (∫ x,f8 a δ x*f x∂e5) -
       ∫ x,f8 a δ x*f a∂e5:=by rw[iF]
    _ = ∫ x,f8 a δ x*(f x-f a)∂e5:=by
       rw[<-j0 h1 h2]
       exact gb (eM fun x=>by ring)
 rw[e];refine (fZ _ ▸ ms _).trans (kP (gb ?_))
 filter_upwards with x
 rw[fZ,gK,f6 (a6 a δ x)]
private lemma aN {a : eC} (K : a ∈ eF) {f : eC -> eC} (hf : ff f (eE)) :
 Tendsto (fun δ:eC=>eY (fW (f8 a δ)) (fW f)) (eO) (fE (f a)):=by
 rw[Metric.tendsto_nhdsWithin_nhds];intro ε v;have U:=ma (hf a (fY K)) (ε/2) (i0 v);obtain⟨r,X,O⟩:=U
 let δ₀:eC:=min r (min (a/2) ((1-a)/2));have e:0<δ₀:=lu X (lu (by linarith[K.1]) (by linarith[K.2]))
 refine⟨δ₀,e,fun δ n b => ?_⟩
 have N:0<δ:=n;rw[gJ,jr,gF N] at b;have q:δ<r:=gj b (iP _ _);have J:0<a-δ:=by
  have:δ<a/2:=gj b (gO (ia _ _) (iP _ _));linarith[K.1]
 have E:a+δ<1:=by have:δ<(1-a)/2:=gj b (gO (ia _ _) (ia _ _));linarith[K.2]
 rw[gJ];have T:=bV N J E hf;have Q:∀x∈eF,f8 a δ x * |f x-f a|<=f8 a δ x*(ε/2):=by
  intro x W;by_cases hxa:|x-a| < δ
  · refine f2 (g3 ?_) (a6 a δ x)
    simpa[Real.dist_eq] using O (fY W) (lq hxa q)
  · rw[aV N (kD hxa),ka,ka]
 have w:=aD a δ;have R:fj (fun x=>|f x-f a|) := aa (hf.sub gd).abs
 have p:fb (fun x=>f8 a δ x * |f x-f a|) e5 := w.integrable_mul R
 have o:fb (fun x=>f8 a δ x*(ε/2)) e5 := (w.integrable kb).mul_const _
 calc |eY (fW (f8 a δ)) (fW f)-f a|
   _ <= ∫ x,f8 a δ x * |f x-f a|∂e5:=T
   _<=∫ x,f8 a δ x*(ε/2)∂e5:=by
      refine j9 p o ?_
      filter_upwards[gq f5] with x W using Q x W
   _ = ε/2:=by rw[iF,aW N J E,iH]
   _ < ε:=j1 v
private lemma dI (k : ℕ) (c : eC) : kx k (fun _:Fin k->eC=>c):=by
 refine⟨iX,fun m => ?_⟩
 rcases m with _ | m
 · exact⟨|c|,fun _=>by simp[Real.norm_eq_abs]⟩
 · exact⟨0,fun x=>by simp[iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m)]⟩
private lemma dX {k : ℕ} {g₁ g₂ : (Fin k -> eC) -> eC} (h₁ : kx k g₁) (h₂ : kx k g₂) :
 kx k (fun v=>g₁ v*g₂ v):=by
 refine⟨h₁.1.mul h₂.1,fun m => ?_⟩
 have e:∀ i ≤ m,∃C:eC,0<=C/\∀x,‖iteratedFDeriv ℝ i g₁ x‖<=C:=fun i _=>by
  obtain⟨C,q⟩:=h₁.2 i;exact⟨max C 0,gB _ _,fun x=>gO (q x) (gv _ _)⟩
 have b:∀ i ≤ m,∃C:eC,0<=C/\∀x,‖iteratedFDeriv ℝ i g₂ x‖<=C:=fun i _=>by
  obtain⟨C,q⟩:=h₂.2 i;exact⟨max C 0,gB _ _,fun x=>gO (q x) (gv _ _)⟩
 choose C₁ hC₁ using fun i:Fin (m+1)=>e i (Nat.lt_succ_iff.mp i.2)
 choose C₂ hC₂ using fun i:Fin (m+1)=>b i (Nat.lt_succ_iff.mp i.2)
 refine⟨∑ i:Fin (m+1),(m.choose i:eC)*C₁ i*C₂ ⟨m-i,by omega⟩,fun x => ?_⟩
 have o:=norm_iteratedFDeriv_mul_le (𝕜:=eC) (N:=(m:ℕ∞)) (h₁.1.of_le (jA oj))
  (h₂.1.of_le (jA oj)) x (n:=m) kj
 rw[Finset.sum_range] at o;refine o.trans (gR fun i _ => ?_)
 have h1:=(hC₁ i).2 x;have h2:=(hC₂ ⟨m-i,by omega⟩).2 x;have p:=(hC₁ i).1
 calc (m.choose i:eC)*‖iteratedFDeriv ℝ (i:ℕ) g₁ x‖*‖iteratedFDeriv ℝ (m-i) g₂ x‖
   _ <= (m.choose i:eC)*C₁ i*C₂ ⟨m-i,by omega⟩:=by
      refine g8 (f2 h1 (jl _)) h2
       (gG _) (gk (jl _) p)
private lemma cs {k : ℕ} (i : Fin k) (c : eC) : kx k (fun v:Fin k->eC=>e4 (c*v i)):=by
 let L:(Fin k->eC) →L[ℝ] eC:=c•proj i;have b:(fun v:Fin k->eC=>e4 (c*v i)) = e4 ∘ L:=rfl;rw[b]
 refine⟨gl.comp L.contDiff,fun m => ?_⟩
 obtain⟨C,e,o⟩:=bD m;refine⟨C*‖L‖^m,fun x => ?_⟩
 rw[L.iteratedFDeriv_comp_right (gl (n:=(m:ℕ∞))) (x:=x) (i:=m) kj]
 refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
 simp only[Finset.prod_const,Finset.card_univ,Fintype.card_fin];refine f4 ?_ (ok (gG L) m)
 rw[norm_iteratedFDeriv_eq_norm_iteratedDeriv,fZ];exact o (L x)
private lemma cU {k : ℕ} {g : (Fin k -> eC) -> eC} (hg : kx k g) : IsC1Bounded k g:=by
 refine⟨hg.1.of_le (jA oj),?_,?_⟩
 · obtain⟨C,b⟩:=hg.2 0;exact⟨C,fun x=>by simpa[Real.norm_eq_abs] using b x⟩
 · obtain⟨C,b⟩:=hg.2 1;exact⟨C,fun x=>by simpa[norm_iteratedFDeriv_one] using b x⟩
private lemma zZ {F : gf -> eC} (hF : iK F) : kr F:=by obtain⟨k,g,e,hg,b⟩:=hF;exact⟨k,g,e,cU hg,b⟩
private lemma ao {F : gf -> eC} (hF : kr F) : jH F:=by
 obtain⟨k,g,w,⟨p,⟨o,n⟩,⟨C₁,hC₁⟩⟩,hFeq⟩:=hF
 let proj:gf →L[ℝ] (Fin k->eC):=ContinuousLinearMap.pi fun i=>innerSL eC (w i)
 have b:F=g ∘ proj:=funext hFeq;have q:fl 1 F:=by rw[b]; exact p.comp proj.contDiff
 have e:fu g:=p.differentiable lr;refine⟨q.differentiable lr,q.continuous_fderiv lr,
  ⟨o,fun z=>by rw[hFeq z]; exact n _⟩,
  ⟨max C₁ 0*‖proj‖,fun z => ?_⟩⟩
 have v:eZ F z=(eZ g (proj z)).comp proj:=by
  rw[b];exact (e.differentiableAt.hasFDerivAt.comp z proj.hasFDerivAt).fderiv
 dsimp only[eZ] at v;rw[v];exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (f4 (gO (hC₁ _) (gv
  _ _)) (gG proj))
private lemma aF (S : Finset eC) (η δ : eC) : iK (gD S η δ):=by
 classical
 let k:ℕ:=S.card;let e:Fin k ≃ ↥S:=(Fintype.equivFinOfCardEq (oD S)).symm
 let g:(Fin k->eC)->eC:=fun v=>∏ i:Fin k,e4 (η⁻¹*v i)
 have hg:kx k g:=by
  have b:∀s:Finset (Fin k), kx k (fun v:Fin k->eC=>∏ i∈s,e4 (η⁻¹*v i)):=by
   intro s;induction s using kw with
   | empty=>simpa using dI k 1
   | @insert i s hi ih =>
    simp_rw[Finset.prod_insert hi];exact dX (cs i η⁻¹) ih
  exact b Finset.univ
 refine⟨k,g,fun i=>fW (f8 (e i).1 δ),hg,fun z => ?_⟩
 dsimp only[gD,multipointProbe,g];rw[<-Finset.prod_coe_sort S]
 refine (Equiv.prod_comp e (fun a:↥S =>
  e4 (eY (fW (f8 a.1 δ)) z/η))).symm.trans ?_
 exact oq rfl fun i _=>by rw[kf,iy]
private lemma aY (S : Finset eC) (η δ : eC) (z : gf) : 0<=gD S η δ z/\gD S η δ z<=1:=by
 unfold gD multipointProbe;exact⟨g7 fun _ _=>f1 _, ii (fun _ _=>f1 _) (fun _ _=>gi _)⟩
private lemma bQ (S : Finset eC) (η δ : eC) (z : gf) : fC (gD S η δ) (∑ a∈S,
   (η⁻¹*eX (eY (fW (f8 a δ)) z/η) * ∏ b∈S.erase a, e4 (eY (fW (f8 b δ)) z/η)) •
   innerSL eC (fW (f8 a δ))) z:=by
 classical
 have e:∀a:eC, fC (fun w:gf =>
   e4 (eY (fW (f8 a δ)) w/η))
   ((η⁻¹*eX (eY (fW (f8 a δ)) z/η)) • innerSL eC (fW (f8 a δ))) z:=by
  intro a;have h1:fB e4 (eX (eY (fW (f8 a δ)) z/η)) (eY (fW (f8 a δ)) z/η) :=
   ((gl (n:=1)).differentiable lr).differentiableAt.hasDerivAt
  have h2:fC (fun w:gf=>eY (fW (f8 a δ)) w/η) (η⁻¹•innerSL eC (fW (f8 a δ))) z:=by
   simpa[div_eq_inv_mul] using ((innerSL eC (fW (f8 a δ))).hasFDerivAt (x:=z)).const_mul η⁻¹
  have p:=h1.comp_hasFDerivAt z h2;refine p.congr_fderiv ?_
  ext w;simp[smul_eq_mul];ring
 have o:=HasFDerivAt.finsetProd (u:=S) (g:=fun a (w:gf)=>e4 (eY (fW (f8 a δ)) w/η))
  (x:=z) (fun a _=>e a)
 refine o.congr_fderiv ?_
 ext w;simp only[sum_apply,ld,gC, mP];exact ga rfl fun a _=>by ring
private lemma cg (S : Finset eC) (η δ : eC) (z w : gf) : eZ (gD S η δ) z w = ∑ a∈S,
   η⁻¹*eX (eY (fW (f8 a δ)) z/η) *
   eY (fW (f8 a δ)) w *
   ∏ b∈S.erase a, e4 (eY (fW (f8 b δ)) z/η):=by
 classical
 unfold eZ; rw[(bQ S η δ z).fderiv];simp only[sum_apply,ld,gC, mP];exact ga rfl fun a _=>by ring
private lemma cz (v : eC) (hv : 0 ≤ v) : ∫ y:eC,|y|∂fy v.toNNReal=√(2*v/π):=by
 rcases jG hv with rfl | hvpos
 · simp
 · have E:v.toNNReal≠0:=(js hvpos).ne';have K:(v.toNNReal:eC)=v:=g9 v hv;rw[iU E];simp only[gC]
   have q:∫ y:eC,fJ v.toNNReal y * |y| = 2*∫ y in Ioi (0:eC),fJ v.toNNReal y*y:=by
    have O:Integrable (fun y:eC=>fJ v.toNNReal y * |y|) volume:=by
     have Q:∀y:eC,|y|<=1+y^2:=fun y=>by nlinarith[sq_abs y,go y]
     have h1:Integrable (fun y:eC =>
      fJ v.toNNReal y*(1+y^2)) volume:=by
      have Y:(fun y:eC=>fJ v.toNNReal y*(1+y^2)) = fun y=>fJ v.toNNReal y +
        fJ v.toNNReal y*(y-0)^2:=by ext y; ring
      rw[Y];refine (kK 0 v.toNNReal).add ?_
      have hm:MemLp (fun y:eC=>y) 2 (fy v.toNNReal) :=
       memLp_id_gaussianReal' (μ:=(0:eC)) (v:=v.toNNReal) 2 (by norm_num)
      have X:MemLp (fun y:eC=>y-0) 2 (fy v.toNNReal):=by simpa only[jr] using hm
      have hi:=X.integrable_sq;unfold fy at hi;rw[jJ 0 E, integrable_withDensity_iff (nA 0
       v.toNNReal)
        (eM fun _=>gaussianPDF_lt_top)] at hi
      exact hi.congr (eM fun y=>by dsimp only; rw[toReal_gaussianPDF y,iy])
     refine h1.mono' (by fun_prop) (eM fun y => ?_)
     rw[fZ,gK,f6 (gL 0 v.toNNReal y), abs_abs];exact f2 (Q y) (gL 0 v.toNNReal y)
    have R:=(integral_add_compl (s:=Ioi (0:eC)) k5 O).symm;rw[R,compl_Ioi]
    have n:∫ y in Ioi (0:eC),fJ v.toNNReal y * |y| = ∫ y in Ioi (0:eC),fJ v.toNNReal y*y :=
     mn k5 fun y N=>by rw[gF N]
    have o:∫ y in Iic (0:eC),fJ v.toNNReal y * |y| = ∫ y in Ioi (0:eC),fJ v.toNNReal y*y:=by
     have b:=integral_comp_neg_Ioi (c:=(0:eC)) (fun y:eC=>fJ v.toNNReal y * |y|);simp only[oy] at b
     rw[<-b];refine mn k5 fun y (N:0<y) => ?_
     rw[lw,gF N]; simp[gaussianPDFReal_def]
    rw[n,o,two_mul]
   rw[q];let c:eC:=(√(2*π*v))⁻¹;have p:∀y∈Ici (0:eC), fB (fun t:eC=>-c*v*fQ (-(t^2/(2*v))))
     (fJ v.toNNReal y*y) y:=by
    intro y _;have h0:fB (fun t:eC=>-(t^2/(2*v))) (-(y/v)) y :=
     (((hasDerivAt_pow 2 y).div_const (2*v)).neg).congr_deriv (by push_cast; field_simp[gW hvpos])
    have Z:=(Real.hasDerivAt_exp _).comp y h0 |>.const_mul (-c*v);refine Z.congr_deriv ?_
    simp only[i6,K,jr,c];field_simp[gW hvpos]
   have J:Tendsto (fun t:eC=>-c*v*fQ (-(t^2/(2*v)))) fi (fE 0):=by
    have h1:Tendsto (fun t:eC=>t^2/(2*v)) fi fi :=
     Tendsto.atTop_div_const (by positivity) (tendsto_pow_atTop (by norm_num:2≠0))
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul (-c*v)
   have w:ContinuousAt (fun t:eC=>-c*v*fQ (-(t^2/(2*v)))) 0:=by fun_prop
   have e:IntegrableOn (fun y:eC=>fJ v.toNNReal y*y) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg w.continuousWithinAt (fun y N=>p y (mem_Ici.mpr (g3 N)))
     (fun y N=>gk (gL _ _ _) (g3 N)) J
   rw[integral_Ioi_of_hasDerivAt_of_tendsto' p e J];simp only[n3 mJ,zero_div,oy,Real.exp_zero,jE,mx,
    nv,neg_neg,c]
   have W:0<π:=io;rw[lz (by positivity),i3 (by norm_num:(0:eC)<=2),
    i3 (by positivity:(0:eC)<=2*π),
    i3 (by norm_num:(0:eC)<=2)]
   have T:0<√v:=eS hvpos;have h6:0<√2:=eS (by norm_num);have U:0<√π:=eS W
   field_simp[gW T,gW h6,gW U];rw[hH (by norm_num:(0:eC)<=2),hH hv]
private lemma dy (v : eC) (e : 0 ≤ v) : ∫ y:eC,y^2∂fy v.toNNReal=v:=by
 have b:variance (fun y:eC=>y) (fy v.toNNReal)=(v.toNNReal:eC) := variance_id_gaussianReal
 rw[variance_eq_integral aemeasurable_id',integral_id_gaussianReal] at b
 simpa[Real.coe_toNNReal v e] using b
private lemma b2 {n : Type*} [MeasurableSpace n] {P : fI n}
 {o : n -> eC -> eC} (e : gX P o) {t : eC} (ht : t ∈ eE) :
 P.map (fun p=>o p t)=fy (t*(1-t)).toNNReal:=by
 have h:=e.2.2.2 1 (fun _=>1) (fun _=>t) (fun _=>ht);have b:gg t t=t*(1-t):=by simp[bridgeCov]; ring
 simpa[b] using h
private lemma dF {q : Type*} [MeasurableSpace q] {P : fI q}
 {p : q -> eC -> eC} (o : gX P p) {a : eC} (v : a ∈ eF) :
 ∀ᵐ b∂P,p b a≠0:=by
 have n:=b2 o (fY v);have w:(a*(1-a)).toNNReal≠0 := (js (g5 v.1 (eN v.2))).ne';rw[ae_iff]
 have e:{b:q | ¬p b a≠0} = (fun b=>p b a) ⁻¹' ({0}:Set eC):=by ext b; simp
 rw[e,<-jL (o.2.2.1 a (fY v)) (jO 0), n,fy,jJ 0 w,lB _ (jO 0)];simp
private lemma aX {T : Type*} [MeasurableSpace T] {X : T -> eC -> eC} (K : ∀ O, ff (X O) (eE))
 (E : ∀ t ∈ eE, fe (fun O => X O t)) :
 fe (fun p:T × eC=>if p.2∈eF then X p.1 p.2 else 0):=by
 let o:ℕ->T × eC->eC:=fun M p =>
  if p.2∈eF then
   bk (M+1) (fun j=>X p.1 ((j:eC)/(M+1:ℕ))) p.2
  else 0
 have v:∀M:ℕ,fe (o M):=fun M=>by
  refine Measurable.ite (measurableSet_Ioo.preimage i8) ?_ fM
  refine hJ _ fun j _ => ?_
  have Z:((j:eC)/(M+1:ℕ))∈eE := ⟨by positivity,(jd (by positivity:(0:eC)<((M+1:ℕ):eC))).mpr
        (by exact_mod_cast g3 j.2)⟩
  exact Measurable.ite (measurableSet_Ico.preimage i8) ((E _ Z).comp je) fM
 refine kW v ?_
 rw[tendsto_pi_nhds];intro⟨O,x⟩;by_cases hx:x∈eF
 · simp only[o,jN hx];rw[k2];intro ε U;have h0:=ma (K O x (fY hx)) ε U;obtain⟨δ,W,Q⟩:=h0
   obtain⟨N,hN⟩:=kl (1/δ);refine⟨N,fun M hM => ?_⟩
   have b:(0:eC)<((M+1:ℕ):eC):=by positivity
   let k:ℕ:=Nat.floor (x*(M+1:ℕ));have q:k<M+1:=by
    rw[ov (gk (g3 hx.1) (g3 b))];nlinarith[hx.2]
   let n:Fin (M+1):=⟨k,q⟩;have e:x∈Ico ((n:eC)/(M+1:ℕ)) (((n:ℕ)+1:eC)/(M+1:ℕ)) :=
    ⟨(div_le_iff₀ b).mpr (lR (gk (g3 hx.1) (g3 b))), (lt_div_iff₀ b).mpr (j8 _)⟩
   have R:bk (M+1) (fun j=>X O ((j:eC)/(M+1:ℕ))) x = X O ((n:eC)/(M+1:ℕ)):=by
    unfold bk;rw[jR n]
    · exact iu e _
    · intro j _ Y;refine ho (fun w=>Y (Fin.ext ?_)) _
      have h1:(j:ℕ)<(n:ℕ)+1:=by exact_mod_cast (jq b).mp (gI w.1 e.2)
      have h2:(n:ℕ)<(j:ℕ)+1:=by exact_mod_cast (jq b).mp (gI e.1 w.2)
      omega
    · simp
   rw[R];have h6:(1:eC)/(M+1:ℕ)<δ:=by
    rw[div_lt_iff₀ b];have h1:1/δ<((M+1:ℕ):eC) := gj hN (by exact_mod_cast op hM)
    rwa[div_lt_iff₀ W,iy] at h1
   have J:dist ((n:eC)/(M+1:ℕ)) x<δ:=by
    rw[gJ,mU];have h1:(n:eC)/(M+1:ℕ)<=x:=e.1
    have h2:x<(n:ℝ)/(M+1:ℕ)+1/(M+1:ℕ):=by simpa[add_div] using e.2
    exact⟨by linarith,by linarith⟩
   exact Q ⟨by positivity,(jd b).mpr (by exact_mod_cast g3 q)⟩ J
 · simp only[o,l4 hx];exact gA (x:=(0:eC))
private lemma a7 {Z : Type*} [MeasurableSpace Z] {P : fI Z} {J : Z -> eC -> eC} (o : gX P J) :
 fb (fun b=>‖fW (J b)‖^2) P /\ ∫ b,‖fW (J b)‖^2∂P=1/6:=by
 have:fF P:=o.1;let G:Z × eC->eC:=fun p=>if p.2∈eF then (J p.1 p.2)^2 else 0
 have W:fe G:=by
  have h6:=aX (fun b=>(o.2.1 b).1) o.2.2.1;have U:G=fun p=>(if p.2∈eF then J p.1 p.2 else 0)^2:=by
   ext p; dsimp only[G]; by_cases h:p.2∈Ioo (0:ℝ) 1<;>simp[h]
  rw[U]; exact h6.pow_const 2
 have Q:∫⁻ p:Z × eC,ofReal (G p)∂(P.prod e5) = ofReal (1/6):=by
  rw[lintegral_prod_symm _ (W.ennreal_ofReal.aemeasurable)];have N:∀x∈eF,
   ∫⁻ b,ofReal (G (b,x))∂P=ofReal (x*(1-x)):=by
   intro x q;simp only[G,jN q];have R:=b2 o (fY q);have Y:fe (fun b=>J b x):=o.2.2.1 x (fY q)
   have X:0<=x*(1-x):=gk (g3 q.1) (iw (g3 q.2))
   have e:fb (fun y:eC=>y^2) (fy (x*(1-x)).toNNReal):=by
    simpa using (memLp_id_gaussianReal (μ:=(0:eC)) (v:=(x*(1-x)).toNNReal) 2).integrable_sq
   have w:fb (fun b=>(J b x)^2) P:=by
    rw[<-R] at e;exact (hD e.aestronglyMeasurable Y.aemeasurable).mp e
   have K:∫ b,(J b x)^2∂P = ∫ y:eC,y^2∂(P.map (fun b=>J b x)) :=
    (gz Y.aemeasurable ((kq 2).aestronglyMeasurable)).symm
   rw[<-gY w (eM fun _=>iQ _), K,R,dy _ X]
  have O:∫⁻ x,(∫⁻ b,ofReal (G (b,x))∂P)∂e5 = ∫⁻ x,ofReal (x*(1-x))∂e5:=by
   refine lintegral_congr_ae ?_
   filter_upwards[gq f5] with x q using N x q
  rw[O,<-gY ((aa (by fun_prop:ContinuousOn (fun x:eC=>x*(1-x))
             (eE))).integrable kb)
   (by filter_upwards[gq f5] with x q
       exact gk (g3 q.1) (by linarith[q.2]))]
  congr 1;rw[unitMeasure,<-gZ,<-gr zero_le_one];have T:∫ x in (0:eC)..1,x*(1-x) =
   (∫ x in (0:eC)..1,x) - ∫ x in (0:eC)..1,x^2:=by
   rw[<-jZ (continuous_id'.intervalIntegrable 0 1) ((kq 2).intervalIntegrable 0 1)]
   exact gM fun x _=>by ring
  have h0:∫ x in (0:eC)..1,x=1/2:=by simp[integral_id]
  rw[T,h0,integral_pow]; norm_num
 have E:fb G (P.prod e5):=by
  refine⟨W.aestronglyMeasurable,?_⟩
  rw[hasFiniteIntegral_iff_norm];have U:(fun p=>ofReal ‖G p‖)=fun p=>ofReal (G p):=by
   ext p; rw[fZ,f6 (by dsimp only[G]; split_ifs<;>positivity)]
  rw[U,Q]; exact kO
 have n:∀b,‖fW (J b)‖^2=∫ x,G (b,x)∂e5:=fun b=>by
  rw[aR (aa (o.2.1 b).1)];refine gb ?_
  filter_upwards[gq f5] with x q
  dsimp only[G]; rw[jN q]
 refine⟨E.integral_prod_left.congr (eM fun b=>(n b).symm),?_⟩
 simp_rw[n];rw[<-jV G E,integral_eq_lintegral_of_nonneg_ae
  (eM fun p=>by dsimp only[G]; split_ifs<;>positivity)
  W.aestronglyMeasurable,Q,ix (by norm_num)]
private lemma bq {f : eC -> eC} (hf : ff f (eE)) : ‖fW (fun x=>|f x|)‖=‖fW f‖:=by
 have b:‖fW (fun x=>|f x|)‖^2=‖fW f‖^2:=by rw[aR (aa hf.abs), aR (aa hf)];simp_rw[sq_abs]
 exact ni (lK b.le (gG _)) (lK b.ge (gG _))
private lemma bE {o : Type*} [MeasurableSpace o] {P : fI o} {n : o -> eC -> eC} (b : gX P n) :
 fb (fun e=>‖fW (n e)‖) P:=by
 have:fF P:=b.1;have p:fe (fun e=>‖fW (n e)‖) := jF.measurable.comp
   (ah (fun e=>(b.2.1 e).1) b.2.2.1)
 refine ((f7 (1:eC)).add (a7 b).1).mono' p.aestronglyMeasurable (eM fun e => ?_)
 rw[fZ,f6 (gG _)];change ‖fW (n e)‖<=1+‖fW (n e)‖^2;nlinarith[iQ (‖fW (n e)‖-1)]
private lemma aU {μ : fI gf} (v : jD μ) : fF μ/\fb (fun z:gf=>‖z‖^2) μ /\
  fb (fun z:gf=>‖z‖) μ/\∫ z:gf,‖z‖^2 ∂μ=1/6:=by
 obtain⟨Ω,q,P,n,b,rfl⟩:=v;let _:MeasurableSpace Ω:=q;have:fF P:=b.1
 have p:fe (fun e=>fW (fun x=>|n e x|)) := ah (fun e=>(b.2.1 e).1.abs) fun t ht=>(b.2.2.1 t ht).abs
 have o:fF (P.map (fun e=>fW (fun x=>|n e x|))) := gx p.aemeasurable;have w:fb (fun z:gf=>‖z‖^2)
  (P.map (fun e=>fW (fun x=>|n e x|))):=by
  unfold fb; rw[hD (by fun_prop) p.aemeasurable];refine (a7 b).1.congr (eM fun e => ?_)
  change ‖fW (n e)‖^2=‖fW (fun x=>|n e x|)‖^2;rw[bq (b.2.1 e).1]
 have E:fb (fun z:gf=>‖z‖) (P.map (fun e=>fW (fun x=>|n e x|))):=by
  unfold fb; rw[hD (by fun_prop) p.aemeasurable];refine (bE b).congr (eM fun e => ?_)
  change ‖fW (n e)‖=‖fW (fun x=>|n e x|)‖;rw[bq (b.2.1 e).1]
 refine⟨o,w,E,?_⟩
 rw[gz p.aemeasurable (by fun_prop)];simp_rw[bq (b.2.1 _).1];exact (a7 b).2
private noncomputable def ae (a t : eC) : eC := gg t a/(a*(1-a))
private noncomputable def ac {n : Type*} (e : n -> eC -> eC) (a : eC) (b : n) (t : eC) : eC :=
 e b t-ae a t*e b a
private noncomputable def bd (a s t : eC) : eC := gg s t-gg s a*gg t a/(a*(1-a))
private lemma ch {a t : eC} (b : a ∈ eF) (ht : t ∈ eE) : 0<=ae a t/\ae a t<=1:=by
 have e:0<a*(1-a):=g5 b.1 (eN b.2);unfold ae gg bridgeCov;rcases ky t a with hta | hat
 · rw[ij hta];have h1:(t-t*a)/(a*(1-a))=t/a:=by
    have:1-a≠0:=gW (eN b.2);field_simp[gW b.1,this]
   rw[h1];exact⟨div_nonneg ht.1 (g3 b.1),(jd b.1).mpr hta⟩
 · rw[iR hat];have h1:(a-t*a)/(a*(1-a))=(1-t)/(1-a):=by
    have:1-a≠0:=gW (eN b.2);field_simp[gW b.1,this]
   rw[h1];exact⟨div_nonneg (iw ht.2) (by linarith[b.2]),
                                   (jd (by linarith[b.2])).mpr (by linarith)⟩
private lemma bW (s t : eC) : gg s t=gg t s:=by simp[bridgeCov,min_comm,mul_comm]
private lemma eo {a b : eC} (o : a ∈ eF) (v : b ∈ eF) (p : b ≠ a) : 0<bd a b b:=by
 have n:0<1-a:=eN o.2;have q:0<1-b:=eN v.2;unfold bd gg bridgeCov;rcases ke p with hlt | hgt
 · rw[n4,ij (g3 hlt)]
   have e:b-b*b-(b-b*a)*(b-b*a)/(a*(1-a))=b*(a-b)/a:=by field_simp[gW o.1,gW n]; ring
   rw[e]; exact lv (g5 v.1 (eN hlt)) o.1
 · rw[n4,iR (g3 hgt)];have e:b-b*b-(a-b*a)*(a-b*a)/(a*(1-a)) = (1-b)*(b-a)/(1-a):=by
    field_simp[gW o.1,gW n]; ring
   rw[e]; exact lv (g5 q (eN hgt)) n
private lemma ct {Ω : Type*} [MeasurableSpace Ω] {P : fI Ω}
 {o : Ω -> eC -> eC} (K : gX P o) {a : eC} (U : a ∈ eF)
 {m : ℕ} {t : Fin m -> eC} (ht : ∀ j, t j ∈ eE) :
 P.map (fun e=>(o e a,fun j=>ac o a e (t j))) = (fy (a*(1-a)).toNNReal).prod
   (P.map (fun e j=>ac o a e (t j))):=by
 have:fF P:=K.1;have N:fe (fun e=>o e a):=K.2.2.1 a (fY U);have Z:fe (fun e j=>ac o a e (t j)) :=
  gT fun j=>(K.2.2.1 (t j) (ht j)).sub (fM.mul N)
 have:fF (P.map (fun e j=>ac o a e (t j))) := gx Z.aemeasurable;refine lG (funext fun L => ?_)
 let c₀:eC:=L (1,0);let c:Fin m->eC:=fun j=>L (0,Pi.single j 1)
 have hL:∀(y:eC) (v:Fin m->eC),L (y,v)=c₀*y+∑ j,c j*v j:=by
  intro y v;have Q:(y,v)=y•((1:eC),(0:Fin m->eC)) + ∑ j:Fin m,v j•((0:eC),Pi.single j (1:eC)):=by
   refine Prod.ext ?_ (funext fun i => ?_)
   · change y=y*1+(∑ j:Fin m,v j•((0:eC),Pi.single j (1:eC))).1;rw[Prod.fst_sum]; simp
   · change v i=(y•((1:eC),(0:Fin m->eC))).2 i + (∑ j:Fin m,v j•((0:eC),Pi.single j (1:eC))).2 i
     rw[Prod.snd_sum,nu]; simp[Pi.single_apply]
  conv_lhs=>rw[Q]
  rw[map_add,nf,map_sum];have O:∑ j:Fin m,L (v j•((0:eC),Pi.single j (1:eC))) =
   ∑ j:Fin m,c j*v j:=ga rfl fun j _=>by
   rw[nf,gC,iy]
  rw[O,gC,iy y c₀]
 have q:∀n:eC, P.map (fun e=>n*o e a+∑ j,c j*ac o a e (t j)) = fy (n^2*(a*(1-a)) +
    ∑ i,∑ j,c i*c j*bd a (t i) (t j)).toNNReal:=by
  intro n;let s:Fin (m+1)->eC:=Fin.cases a t;have hs:∀i,s i∈eE :=
   Fin.cases (fY U) ht
  let coeff:Fin (m+1)->eC :=
   Fin.cases (n - ∑ j,c j*ae a (t j)) c
  have u3:(fun e=>n*o e a+∑ j,c j*ac o a e (t j)) = fun e=>∑ i,coeff i*o e (s i):=by
   ext e;rw[mg];simp only[coeff,s,Fin.cases_zero,Fin.cases_succ,ac];rw[sub_mul,jp]
   simp_rw[mul_sub,hT,ip];ring
  have h8:∑ i,∑ j,coeff i*coeff j*gg (s i) (s j) =
   n^2*(a*(1-a))+∑ i,∑ j,c i*c j*bd a (t i) (t j):=by
   have h6:gg a a=a*(1-a):=by simp[bridgeCov]; ring
   have J:a*(1-a)≠0:=gW (g5 U.1 (eN U.2));rw[mg];simp_rw[mg,coeff,s,Fin.cases_zero,Fin.cases_succ]
   have E:∑ j,c j*gg (t j) a = (∑ j,c j*ae a (t j))*(a*(1-a)):=by
    rw[jp];refine ga rfl fun j _ => ?_
    rw[ae,ip,div_mul_cancel₀ _ J]
   have h1:∑ j,(n - ∑ k,c k*ae a (t k))*c j*gg a (t j) =
    (n - ∑ k,c k*ae a (t k))*(∑ j,c j*gg (t j) a):=by
    rw[gN];exact ga rfl fun j _=>by rw[bW a (t j)]; ring
   have h2:∑ i,(c i*(n - ∑ k,c k*ae a (t k))*gg (t i) a + ∑ j,c i*c j*gg (t i) (t j)) =
    (n - ∑ k,c k*ae a (t k))*(∑ i,c i*gg (t i) a) +
    ∑ i,∑ j,c i*c j*gg (t i) (t j):=by
    rw[Finset.sum_add_distrib,gN];congr 1;exact ga rfl fun i _=>by ring
   have h3:∑ i,∑ j,c i*c j*bd a (t i) (t j) = (∑ i,∑ j,c i*c j*gg (t i) (t j)) -
    (∑ j,c j*ae a (t j))^2*(a*(1-a)):=by
    have Y:∀i j:Fin m,c i*c j*bd a (t i) (t j) = c i*c j*gg (t i) (t j) -
     c i*c j*(gg (t i) a*gg (t j) a/(a*(1-a))):=fun i j=>by
     dsimp only[bd]; ring
    simp_rw[Y,hT];congr 1
    calc (∑ i,∑ j,c i*c j*(gg (t i) a*gg (t j) a/(a*(1-a))))
      _ = ∑ i,∑ j,(c i*ae a (t i))*(c j*ae a (t j))*(a*(1-a)) :=
         ga rfl fun i _=>ga rfl fun j _=>by simp only[ae]; field_simp[J]
      _ = (∑ j,c j*ae a (t j))^2*(a*(1-a)):=by
         rw[sq,jp,jp]
         exact ga rfl fun i _=>by rw[gN,jp]
   rw[h1,h2,h3,h6,E];ring
  rw[u3,K.2.2.2 (m+1) coeff s hs,h8]
 have u5:0<=a*(1-a):=gk (g3 U.1) (iw (g3 U.2));have u4:0<=∑ i,∑ j,c i*c j*bd a (t i) (t j):=by
  let s:Fin (m+1)->eC:=Fin.cases a t;have hs:∀i,s i∈eE:=Fin.cases (fY U) ht
  let coeff:Fin (m+1)->eC:=Fin.cases (-(∑ j,c j*ae a (t j))) c;have u9:=br coeff hs
  have J:a*(1-a)≠0:=gW (g5 U.1 (eN U.2));have h6:gg a a=a*(1-a):=by simp[bridgeCov]; ring
  have h0:∑ i,∑ j,coeff i*coeff j*gg (s i) (s j) = ∑ i,∑ j,c i*c j*bd a (t i) (t j):=by
   rw[mg];simp_rw[mg,coeff,s,Fin.cases_zero,Fin.cases_succ,h6,bd, mul_sub,hT]
   have E:∀j,gg a (t j)=ae a (t j)*(a*(1-a)):=fun j=>by rw[bW,ae,div_mul_cancel₀ _ J]
   have horth':∀i,gg (t i) a=ae a (t i)*(a*(1-a)):=fun i=>by rw[ae,div_mul_cancel₀ _ J]
   simp_rw[E,horth',Finset.sum_add_distrib];let b:eC:=∑ k,c k*ae a (t k)
   have u8:∑ j,-b*c j*(ae a (t j)*(a*(1-a))) = -(b^2*(a*(1-a))):=by
    calc (∑ j,-b*c j*(ae a (t j)*(a*(1-a))))
      _ = ∑ j,-(b*(c j*ae a (t j))*(a*(1-a))) :=
         ga rfl fun j _=>by ring
      _ = -(∑ j,b*(c j*ae a (t j))*(a*(1-a))) :=
         by rw[lm]
      _ = -(b*(∑ j,c j*ae a (t j))*(a*(1-a))):=by rw[gN,jp]
      _ = -(b^2*(a*(1-a))):=by dsimp only[b]; ring
   have u7:∑ i,c i * -b*(ae a (t i)*(a*(1-a))) = -(b^2*(a*(1-a))):=by
    calc (∑ i,c i * -b*(ae a (t i)*(a*(1-a))))
      _ = ∑ i,-((c i*ae a (t i))*b*(a*(1-a))) :=
         ga rfl fun i _=>by ring
      _ = -(∑ i,(c i*ae a (t i))*b*(a*(1-a))) :=
         by rw[lm]
      _ = -((∑ i,c i*ae a (t i))*b*(a*(1-a))):=by rw[jp,jp]
      _ = -(b^2*(a*(1-a))):=by dsimp only[b]; ring
   have u6:∑ i,∑ j,c i*c j * (ae a (t i)*(a*(1-a))*(ae a (t j)*(a*(1-a))) /
     (a*(1-a)))=b^2*(a*(1-a)):=by
    have u0:b^2*(a*(1-a)) = ∑ i,∑ j,(c i*ae a (t i))*(c j*ae a (t j))*(a*(1-a)):=by
     dsimp only[b]; rw[sq,jp,jp];exact ga rfl fun i _=>by rw[gN,jp]
    rw[u0];exact ga rfl fun i _=>ga rfl fun j _=>by field_simp[J]
   have h7:(∑ i,∑ j,(c i*c j*gg (t i) (t j) - c i*c j*(ae a (t i)*(a*(1-a))*(ae a (t j)*(a*(1-a))) /
     (a*(1-a))))) =
    (∑ i,∑ j,c i*c j*gg (t i) (t j)) -
    (∑ i,∑ j,c i*c j*(ae a (t i)*(a*(1-a)) * (ae a (t j)*(a*(1-a)))/(a*(1-a)))):=by
    simp_rw[hT]
   have W:(∑ k,-(c k*ae a (t k))) = -b:=by rw[lm]
   rw[W] at *;rw[u8,u7];have h3':∑ i,∑ j,c i*c j*bd a (t i) (t j) =
    (∑ i,∑ j,c i*c j*gg (t i) (t j))-b^2*(a*(1-a)):=by
    have Y:∀i j,c i*c j*bd a (t i) (t j) = c i*c j*gg (t i) (t j) - c i*c j*(ae a (t i)*(a*(1-a)) *
      (ae a (t j)*(a*(1-a)))/(a*(1-a))):=fun i j=>by
     simp only[bd,ae]; field_simp[J]
    simp_rw[Y,hT,u6]
   have h0':(-∑ j,c j*ae a (t j))*(-∑ j,c j*ae a (t j))*(a*1) -
    (-∑ j,c j*ae a (t j))*(-∑ j,c j*ae a (t j))*(a*a) =
    b^2*(a*(1-a)):=by dsimp only[b]; ring
   have v1:a*1-a*a=a*(1-a):=by ring
   simp_rw[v1] at *; linarith[h3',h0',u6]
  rwa[h0] at u9
 have T:fe (fun e=>c₀*o e a+∑ j,c j*ac o a e (t j)) := (fM.mul N).add (hJ _ fun j _ =>
   fM.mul ((K.2.2.1 (t j) (ht j)).sub (fM.mul N)))
 have u2:charFunDual (P.map (fun e=>(o e a,fun j=>ac o a e (t j)))) L =
  gE (-(((c₀^2*(a*(1-a)):eC):ℂ)/2)) *
  gE (-(((∑ i,∑ j,c i*c j*bd a (t i) (t j):eC):ℂ)/2)):=by
  rw[jK,gz (N.prodMk Z).aemeasurable (by fun_prop)]
  have h0:(∫ e,gE ((L (o e a,fun j=>ac o a e (t j)):eC) * I)∂P)=charFun (P.map (fun e=>c₀*o e a +
    ∑ j,c j*ac o a e (t j))) 1:=by
   rw[j6,gz T.aemeasurable (by fun_prop)];refine gb (eM fun e => ?_)
   simp[hL]
  rw[h0,q c₀,jy, g9 _ (add_nonneg (gk (iQ c₀) u5) u4),<-j5];congr 1; push_cast; ring
 have u1:charFunDual ((fy (a*(1-a)).toNNReal).prod (P.map (fun e j=>ac o a e (t j)))) L =
  gE (-(((c₀^2*(a*(1-a)):eC):ℂ)/2)) *
  gE (-(((∑ i,∑ j,c i*c j*bd a (t i) (t j):eC):ℂ)/2)):=by
  rw[jK];have w:fb (fun p:eC × (Fin m->eC) =>
   gE ((L p:eC)*I))
   ((fy (a*(1-a)).toNNReal).prod (P.map (fun e j=>ac o a e (t j)))) :=
   (f7 (1:eC)).mono' (by fun_prop) (eM fun _=>kP (hX _))
  rw[jV _ w];have R:∀y:eC,∀v:Fin m->eC, gE ((L (y,v):eC)*I) = gE ((c₀*y:eC)*I) *
    gE ((∑ j,c j*v j:eC)*I):=fun y v=>by
   rw[<-j5,hL y v]; congr 1; push_cast; ring
  simp_rw[R,gh,iF];congr 1
  · have v3:∫ y:eC,gE ((c₀*y:eC)*I) ∂fy (a*(1-a)).toNNReal = charFun (fy (a*(1-a)).toNNReal) c₀:=by
     rw[j6];exact gb (eM fun y=>by push_cast; ring)
    rw[v3,jy,g9 _ u5];congr 1; push_cast; ring
  · have v0:fe (fun e=>(0:eC)*o e a+∑ j,c j*ac o a e (t j)) := (fM.mul N).add (hJ _ fun j _ =>
      fM.mul ((K.2.2.1 (t j) (ht j)).sub (fM.mul N)))
    have X:fk (fun v:Fin m->eC =>
     gE ((∑ j,c j*v j:eC)*I)):=by
     have:fk (fun v:Fin m->eC=>∑ j,c j*v j) := kY _ fun j _=>fN.mul (jY j)
     fun_prop
    rw[gz Z.aemeasurable X.aestronglyMeasurable]
    have v2:(∫ e,gE ((∑ j,c j*ac o a e (t j):eC)*I)∂P) = charFun (P.map (fun e=>(0:eC)*o e a +
      ∑ j,c j*ac o a e (t j))) 1:=by
     rw[j6,gz v0.aemeasurable (by fun_prop)];simp
    rw[v2,q 0,jy];simp[Real.coe_toNNReal _ u4]
 rw[u2,u1]
private lemma cm {E : Type*} [MeasurableSpace E] {P : fI E} {p : E -> eC -> eC} (q : gX P p)
 {a : eC} (J : a ∈ eF) {b : eC} (N : b ∈ eE) :
 P.map (fun e=>ac p a e b)=fy (bd a b b).toNNReal:=by
 let s:Fin 2->eC:=![a,b];have K:∀i,s i∈eE:=Fin.cases (fY J)
  (Fin.cases N fun i=>Fin.elim0 i)
 let c:Fin 2->eC:=![-ae a b,1]
 have o:(fun e=>ac p a e b)=fun e=>∑ i,c i*p e (s i):=by ext e; simp[Fin.sum_univ_two,c,s,ac]; ring
 have n:∑ i,∑ j,c i*c j*gg (s i) (s j)=bd a b b:=by
  have v:a*(1-a)≠0:=gW (g5 J.1 (eN J.2));have w:gg a a=a*(1-a):=by simp[bridgeCov]; ring
  simp only[oF,Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_one,c,s, w,bd,ae,bW a b]
  field_simp[v]; ring
 rw[o,q.2.2.2 2 c s K,n]
private lemma dA {v : Type*} [MeasurableSpace v] {P : fI v} {q : v -> eC -> eC} (n : gX P q)
 {a b : eC} (J : a ∈ eF) (E : b ∈ eF) (w : b ≠ a) :
 ∀ᵐ e∂P,ac q a e b≠0:=by
 have p:=cm n J (fY E);have K:(bd a b b).toNNReal≠0 := (js (eo J E w)).ne'
 have N:fe (fun e=>ac q a e b) := (n.2.2.1 b (fY E)).sub (fM.mul (n.2.2.1 a (fY J)));rw[ae_iff]
 have o:{e:v | ¬ac q a e b≠0} = (fun e=>ac q a e b) ⁻¹' ({0}:Set eC):=by ext e; simp
 rw[o,<-jL N (jO 0),p,fy,jJ 0 K,lB _ (jO 0)];simp
private lemma dg {η : eC} (q : 0 < η) {g : eC -> eC}
 (h6 : fe g) {B : eC} (_ : 0 ≤ B) (h7 : ∀ y, |g y| ≤ B) :
 ∫ y:eC,η⁻¹*eX (|y| / η)*g y = ∫ u in (0:eC)..1,eX u*(g (η*u)+g (-(η*u))):=by
 obtain⟨C₁,w,K⟩:=ax;have h8:fk (eX) := (gl (n:=2)).continuous_deriv (by norm_num)
 have E:∀y:eC,η < |y|->eX (|y| / η)=0:=fun y o =>
  bl ((lf q).mpr (g3 o))
 have Z:fb (fun y:eC=>η⁻¹*eX (|y| / η)*g y) volume:=by
  have O:fb ((Icc (-η) η).indicator fun _:eC=>η⁻¹*C₁*B) volume :=
   (ln (hs:=l1.ne)).integrable_indicator ja
  refine O.mono' (((fM.mul (h8.measurable.comp (by fun_prop))).mul h6).aestronglyMeasurable)
   (eM fun y => ?_)
  by_cases o:y∈Icc (-η) η
  · rw[iu o,fZ,gK,gK,gF (eQ q)];have Q:0<=η⁻¹:=eR (g3 q);have N:η⁻¹ * |eX (|y| / η)|<=η⁻¹*C₁ :=
     f2 (K _) Q
    exact (g8 N (h7 y) (go _) (gk Q w)).trans_eq (by ring)
  · have U:η < |y|:=by
     rw[nP,nL,nU,nU] at o;rcases o with h1 | h2
     · rw[kC (by linarith)]; linarith
     · rw[gF (by linarith)]; linarith
    simp[indicator_of_notMem o,E y U]
 have J:∀e:eC,e=1\/e = -1 -> ∫ y in Ioi (0:eC),η⁻¹*eX (y/η)*g (e*y) =
   ∫ u in (0:eC)..1,eX u*g (e*(η*u)):=by
  intro e u3;have T:∫ y in Ioi (0:eC),η⁻¹*eX (y/η)*g (e*y) =
   ∫ y in Ioc (0:eC) η,η⁻¹*eX (y/η)*g (e*y):=by
   rw[<-iG k5,<-iG jm];refine gb (eM fun y => ?_)
   by_cases o:0<y
   · by_cases hyη:y<=η
     · simp[mem_Ioi.mpr o,mem_Ioc.mpr ⟨o,hyη⟩]
     · have U:η < |y|:=by rw[gF o]; linarith
       simp[mem_Ioi.mpr o,show y ∉ Ioc 0 η from fun h=>hyη h.2,
        show eX (y/η)=0 from by simpa[abs_of_pos o] using E y U]
   · simp[show y ∉ Ioi 0 from o,show y ∉ Ioc 0 η from fun h=>o h.1]
  rw[T,<-gr (g3 q)];have R:=intervalIntegral.integral_comp_mul_left
   (fun u=>eX u*g (e*(η*u))) (inv_ne_zero (gW q))
   (a:=(0:eC)) (b:=η)
  simp only[gC,inv_inv,jh,inv_mul_cancel₀ (gW q)] at R;have Y:∫ x in (0:eC)..η,
   η⁻¹*eX (x/η)*g (e*x) =
   η⁻¹*∫ x in (0:eC)..η, eX (η⁻¹*x)*g (e*(η*(η⁻¹*x))):=by
   rw[<-hO];refine gM fun x _ => ?_
   rw[mul_inv_cancel_left₀ (gW q),ml,ip]
  rw[Y,R,inv_mul_cancel_left₀ (gW q)]
 have h0:=(integral_add_compl (s:=Ioi (0:eC)) k5 Z).symm;rw[h0,compl_Ioi]
 have W:∫ y in Ioi (0:eC),η⁻¹*eX (|y| / η)*g y = ∫ u in (0:eC)..1,eX u*g (η*u):=by
  have hc:∫ y in Ioi (0:eC),η⁻¹*eX (|y| / η)*g y = ∫ y in Ioi (0:eC),η⁻¹*eX (y/η)*g (1*y) :=
   mn k5 fun y (o:0<y)=>by simp[abs_of_pos o]
  rw[hc,J 1 (Or.inl rfl)];simp
 have X:∫ y in Iic (0:eC),η⁻¹*eX (|y| / η)*g y = ∫ u in (0:eC)..1,eX u*g (-(η*u)):=by
  have p:=integral_comp_neg_Ioi (c:=(0:eC)) (fun y:eC=>η⁻¹*eX (|y| / η)*g y);simp only[oy] at p
  rw[<-p];have hc:∫ y in Ioi (0:eC),η⁻¹*eX (|-y| / η)*g (-y) =
   ∫ y in Ioi (0:eC),η⁻¹*eX (y/η)*g ((-1)*y) :=
   mn k5 fun y (o:0<y)=>by rw[lw,gF o,nW]
  rw[hc,J (-1) (Or.inr rfl)];simp
 rw[W,X];have v:∀s:eC,fD (fun u=>eX u*g (s*u)) volume 0 1:=fun s=>by
  refine⟨((ln (hs:=measure_Ioc_lt_top.ne) (C:=C₁*B)).mono'
   ((h8.measurable.mul (h6.comp (fM.mul fP))).aestronglyMeasurable)
   (eM fun u=>by rw[fZ,gK]; exact g8 (K u) (h7 _) (go _) w)),
   by simp⟩
 have u1:=v η;have u0:fD (fun u=>eX u*g (-(η*u))) volume 0 1:=by
  simpa[neg_mul] using v (-η)
 rw[<-intervalIntegral.integral_add u1 u0];exact gM fun u _=>by ring
private lemma bX {Ω : Type*} [MeasurableSpace Ω] {P : fI Ω}
 {J : Ω -> eC -> eC} (N : gX P J) (S : Finset eC)
 (hS : (S : Set eC) ⊆ eF) {a : eC} (v9 : a ∈ S) :
 Tendsto (fun η:eC=>η⁻¹*∫ w, eX (|J w a| / η) * ∏ b∈S.erase a,e4 (|J w b| / η)∂P)
  (eO) (fE (√(2/π)/√(a*(1-a)))):=by
 classical
 have:fF P:=N.1;have ha:a∈eF:=hS v9;have U:0<a*(1-a):=g5 ha.1 (eN ha.2)
 have v1:(a*(1-a)).toNNReal≠0:=(js U).ne';let T:Finset eC:=S.erase a;let m:ℕ:=T.card
 let e:Fin m ≃ ↥T:=(Fintype.equivFinOfCardEq (oD T)).symm;let t:Fin m->eC:=fun j=>(e j).1
 have X:∀j,t j∈eF:=fun j=>hS (iY (e j).2)
 have ht:∀j,t j∈eE:=fun j=>fY (X j)
 have u5:∀j,t j≠a:=fun j=>jU (e j).2
 have u1:=ct N ha ht;let o:eC->eC->eC:=fun η y =>
  ∫ w,∏ j:Fin m, e4 (|ac J a w (t j)+ae a (t j)*y| / η)∂P
 have E:∀ η:eC,fe (o η):=fun η=>by
  have v8:fe (fun p:Ω × eC=>∏ j:Fin m, e4 (|ac J a p.1 (t j)+ae a (t j)*p.2| / η)):=by
   refine iE _ fun j _ =>
    fL.measurable.comp ?_
   have h7:fe (fun w=>ac J a w (t j)) := (N.2.2.1 (t j) (ht j)).sub (fM.mul (N.2.2.1 a (fY ha)))
   exact (((h7.comp je).add (fM.mul i8)).abs).div_const η
  exact StronglyMeasurable.measurable (StronglyMeasurable.integral_prod_left v8.stronglyMeasurable)
 have q:∀ η y:eC,0<=o η y/\o η y<=1:=fun η y=>by
  refine⟨iq fun w=>g7 fun _ _ =>
   f1 _,?_⟩
  calc o η y<=∫ _:Ω,(1:eC)∂P:=by
        refine ly ?_ (f7 1) fun w =>
         ii (fun _ _=>f1 _)
          (fun _ _=>gi _)
        refine (f7 (1:eC)).mono' ?_ (eM fun w => ?_)
        · refine (iE _ fun j _ =>
           fL.measurable.comp ?_).aestronglyMeasurable
          have h7:fe (fun w=>ac J a w (t j)) :=
           (N.2.2.1 (t j) (ht j)).sub
            (fM.mul (N.2.2.1 a (fY ha)))
          exact ((h7.add fM).abs).div_const η
        · rw[fZ,f6 (g7 fun _ _ =>
           f1 _)]
          exact ii (fun _ _=>f1 _)
           (fun _ _=>gi _)
    _ = 1:=by simp
 let pdf0:eC:=fJ (a*(1-a)).toNNReal 0;have K:∀y:eC,fJ (a*(1-a)).toNNReal y<=pdf0:=fun y=>by
  simp only[pdf0,i6,jr];refine f2 (kc ?_) (by positivity)
  have:0<=y^2/(2*((a*(1-a)).toNNReal:eC)):=by positivity
  simp only[n3 mJ,oy,zero_div];rw[nO]; exact m7 this
 have Y:∀ η:eC,0<η -> η⁻¹*∫ w,eX (|J w a| / η) * ∏ b∈S.erase a,e4 (|J w b| / η)∂P =
  ∫ u in (0:eC)..1,eX u * (fJ (a*(1-a)).toNNReal (η*u)*o η (η*u) +
    fJ (a*(1-a)).toNNReal (-(η*u))*o η (-(η*u))):=by
  intro η O;obtain⟨C₁,_,W⟩:=ax;have u8:fk (eX) := (gl (n:=2)).continuous_deriv (by norm_num)
  let Φ:eC × (Fin m->eC)->eC:=fun p =>
   η⁻¹*eX (|p.1| / η) * ∏ j:Fin m,e4 (|p.2 j+ae a (t j)*p.1| / η)
  have u3:fe Φ:=by
   refine (fM.mul (u8.measurable.comp (by fun_prop))).mul (iE _ fun j _ =>
     fL.measurable.comp ?_)
   have hl:fe (fun p:eC × (Fin m->eC)=>p.2 j+ae a (t j)*p.1) := ((g4 j).comp i8).add (fM.mul je)
   exact (kQ.measurable.comp hl).div_const η
  have v4:fe (fun w=>J w a):=N.2.2.1 a (fY ha);have u7:fe (fun w j=>ac J a w (t j)) :=
   gT fun j=>(N.2.2.1 (t j) (ht j)).sub (fM.mul v4)
  have:fF (P.map (fun w j=>ac J a w (t j))) := gx u7.aemeasurable
  have v3:η⁻¹*(∫ w,eX (|J w a| / η) * ∏ b∈S.erase a,e4 (|J w b| / η)∂P) =
   ∫ p,Φ p∂(P.map (fun w=>(J w a,fun j=>ac J a w (t j)))):=by
   rw[<-gh, gz (μ:=P) (v4.prodMk u7).aemeasurable u3.aestronglyMeasurable]
   refine gb (eM fun w => ?_)
   dsimp only[Φ]; rw[ip]; congr 2;rw[<-Finset.prod_coe_sort T,<-Equiv.prod_comp e (fun b:↥T =>
    e4 (|J w b.1| / η))]
   exact oq rfl fun j _=>by simp[ac,t]
  rw[v3,u1];have h8:fb Φ ((fy (a*(1-a)).toNNReal).prod (P.map (fun w j=>ac J a w (t j)))) :=
   (f7 (η⁻¹*C₁)).mono' u3.aestronglyMeasurable (eM fun p=>by
     rw[fZ,gK,gK,gF (eQ O), f6 (g7 fun _ _=>f1 _)]
     calc η⁻¹ * |eX (|p.1| / η)| *
           ∏ j:Fin m,e4 (|p.2 j+ae a (t j)*p.1| / η)
       _ <= η⁻¹*C₁*1:=g8
          (f2 (W _) (by positivity))
          (ii (fun _ _=>f1 _)
           (fun _ _=>gi _))
          (g7 fun _ _=>f1 _) (by positivity)
       _ = η⁻¹*C₁:=jE _)
  rw[jV Φ h8];have u0:∀y:eC,∫ v,Φ (y,v)∂(P.map (fun w j=>ac J a w (t j))) =
   η⁻¹*eX (|y| / η)*o η y:=fun y=>by
   dsimp only[Φ];have u6:fe (fun v:Fin m->eC=>∏ j:Fin m, e4 (|v j+ae a (t j)*y| / η)) :=
    iE _ fun j _=>by
     have hl:fe (fun v:Fin m->eC=>v j+ae a (t j)*y) := (g4 j).add fM;exact fL.measurable.comp
      ((kQ.measurable.comp hl).div_const η)
   rw[gh,gz u7.aemeasurable u6.aestronglyMeasurable]
  simp_rw[u0];rw[iU v1];have v7:(fun y:eC=>fJ (a*(1-a)).toNNReal y • (η⁻¹*eX (|y| / η)*o η y)) =
   fun y:eC=>η⁻¹*eX (|y| / η) * (fJ (a*(1-a)).toNNReal y*o η y):=by
   ext y; simp only[gC]; ring
  rw[v7];exact dg O ((by fun_prop:Measurable (fJ (a*(1-a)).toNNReal)).mul (E η))
   (gL _ _ 0) fun y=>by rw[f6 (gk (gL _ _ _) (q η y).1)];exact (f9 (gL _ _ _) (q η y).2).trans (K y)
 have R:∀s:eC,Tendsto (fun η:eC=>o η (s*η)) (eO) (fE 1):=by
  intro s;have h0:∀ᵐ w∂P,∀j:Fin m,ac J a w (t j)≠0 := eventually_all.mpr fun j=>dA N ha (X j) (u5 j)
  have h1:(1:eC)=∫ _:Ω,(1:eC)∂P:=by simp
  rw[h1];refine gP (fun _=>(1:eC)) ?_ ?_
   (f7 1) ?_
  · filter_upwards with η
    refine (iE _ fun j _ =>
     fL.measurable.comp ?_).aestronglyMeasurable
    have h7:fe (fun w=>ac J a w (t j)) := (N.2.2.1 (t j) (ht j)).sub (fM.mul (N.2.2.1 a (fY ha)))
    exact ((h7.add fM).abs).div_const η
  · filter_upwards with η
    refine eM fun w => ?_
    rw[fZ,f6 (g7 fun _ _ =>
     f1 _)]
    exact ii (fun _ _=>f1 _) (fun _ _=>gi _)
  · filter_upwards[h0] with w hω
    refine gA.congr' ?_
    have v2:∀j:Fin m,∀ᶠ η:eC in eO, 1<=|ac J a w (t j)+ae a (t j)*(s*η)| / η:=by
     intro j;let δj:eC:=|ac J a w (t j)| / (1 + |ae a (t j)*s|)
     have v0:0<δj:=lv (l9 (hω j)) (by positivity);filter_upwards[Ioo_mem_nhdsGT v0] with η O
     rw[lf O.1];have p2:η*(1 + |ae a (t j)*s|)<=|ac J a w (t j)| :=
      (le_div_iff₀ (by positivity)).mp (g3 O.2)
     have p1:|ac J a w (t j)| - |ae a (t j)*s| * η <=
      |ac J a w (t j)+ae a (t j)*(s*η)|:=by
      have h1:=nB (ac J a w (t j)) (-(ae a (t j)*(s*η)));rw[sub_neg_eq_add,lw,<-ip,gK,gF O.1] at h1
      simpa[mul_assoc] using h1
     linarith
    filter_upwards[eventually_all.mpr v2] with η O
    symm;exact m4 fun j _=>hQ (O j)
 have Z:√(2/π)/√(a*(1-a)) = ∫ u in (0:eC)..1,eX u*(2*pdf0):=by
  rw[intervalIntegral.integral_mul_const,bI,iH];simp only[pdf0,i6,g9 _ (g3 U),jr,
   n3 mJ,zero_div,oy,Real.exp_zero,jE]
  rw[lz (by norm_num:(0:eC)<=2),
   i3 (by positivity:(0:eC)<=2*π),
   i3 (by norm_num:(0:eC)<=2)]
  have h2:0<√2:=eS (by norm_num);have hp:0<√π:=eS io;have hv:0<√(a*(1-a)):=eS U
  field_simp[gW h2,gW hp,gW hv];rw[hH (by norm_num:(0:eC)<=2)]
 rw[Z];refine Tendsto.congr' (by
  filter_upwards[i5] with η O using (Y η O).symm) ?_
 simp_rw[gr zero_le_one];obtain⟨C₁,u2,W⟩:=ax;have u8:fk (eX) :=
  (gl (n:=2)).continuous_deriv (by norm_num)
 refine gP (fun _=>C₁*(2*pdf0)) ?_ ?_
  (f7 _) ?_
 · filter_upwards with η
   exact (u8.measurable.mul (((by fun_prop:Measurable (fJ (a*(1-a)).toNNReal)).comp
           (by fun_prop)).mul ((E η).comp (by fun_prop)) |>.add
    (((by fun_prop:Measurable (fJ (a*(1-a)).toNNReal)).comp
           (by fun_prop)).mul ((E η).comp (by fun_prop))))).aestronglyMeasurable
 · filter_upwards with η
   refine eM fun u => ?_
   rw[fZ,gK];refine g8 (W u) ?_ (go _) u2
   have v6:0<=fJ (a*(1-a)).toNNReal (η*u)*o η (η*u) := gk (gL _ _ _) (q η _).1
   have v5:0<=fJ (a*(1-a)).toNNReal (-(η*u))*o η (-(η*u)) := gk (gL _ _ _) (q η _).1
   rw[f6 (add_nonneg v6 v5)];have p5:fJ (a*(1-a)).toNNReal (η*u)*o η (η*u)<=pdf0 :=
    (f9 (gL _ _ _) (q η _).2).trans (K _)
   have p4:fJ (a*(1-a)).toNNReal (-(η*u))*o η (-(η*u)) <= pdf0 :=
    (f9 (gL _ _ _) (q η _).2).trans (K _)
   linarith
 · refine eM fun u=>Tendsto.const_mul _ ?_
   have Q:fk (fJ (a*(1-a)).toNNReal):=by unfold fJ gaussianPDFReal; fun_prop
   have h6:∀v:eC,Tendsto (fun η:eC =>
    fJ (a*(1-a)).toNNReal (v*η)*o η (v*η))
    (eO) (fE (pdf0*1)):=fun v =>
    (Q.continuousAt.tendsto.comp
     (by simpa using ((tendsto_id (x:=fE (0:eC))).mono_left l0).const_mul v)).mul (R v)
   simpa[two_mul,mul_comm u,neg_mul] using (h6 u).add (h6 (-u))
private lemma bM : Integrable (fun a:eC=>(√(2*π*(a*(1-a))))⁻¹) e5:=by
 have h1:fr (fun a:eC=>a^(-(1/2:eC))) (Ioo 0 (1/2)) volume :=
  (intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=1/2)
   (by norm_num:(-1:eC) < -(1/2))).1.mono_set Ioo_subset_Ioc_self
 have h2:fr (fun a:eC=>(1-a)^(-(1/2:eC))) (Ioo (1/2) 1) volume := (ng f5).mp
   ((((ng f5).mpr h1).comp_sub_left 1).congr (eM fun a=>by
     dsimp only; by_cases e:a∈Ioo (1/2:ℝ) 1
     · have h':1-a∈Ioo (0:eC) (1/2):=⟨by linarith[e.2],by linarith[e.1]⟩;rw[kZ h',kZ e]
     · have h':1-a ∉ Ioo (0:eC) (1/2):=fun h=>e ⟨by linarith[h.2],by linarith[h.1]⟩
       rw[l5 h',l5 e]))
 let n:eC->eC:=fun a=>√π⁻¹ * (if a<=1/2 then a else 1-a)^(-(1/2:eC))
 have q:Integrable n e5:=by
  have w:fr n (Ioo 0 (1/2)) volume:=IntegrableOn.congr_fun
   (h1.const_mul (√π⁻¹)) (fun a e=>by dsimp only[n]; rw[jN e.2.le]) f5
  have v:fr n (Ico (1/2) 1) volume:=(IntegrableOn.congr_fun
   (h2.const_mul (√π⁻¹)) (fun a e=>by dsimp only[n]; rw[l4 (lP e.1)])
   f5).congr_set_ae Ioo_ae_eq_Ico.symm
  simpa only[unitMeasure,IntegrableOn,Ioo_union_Ico_eq_Ioo
   (by norm_num:(0:eC)<1/2) (by norm_num:(1/2:eC)<=1)] using w.union v
 refine q.mono' ((ContinuousOn.inv₀ (by fun_prop) fun a e =>
                                         (eS (g5 jc (g5 e.1 (eN e.2)))).ne')
                                         |>.aestronglyMeasurable f5) ?_
 filter_upwards[gq f5] with a e
 rw[fZ,f6 (by positivity)];have o:∀u:eC,0<u->u<=2*(a*(1-a)) -> (√(2*π*(a*(1-a))))⁻¹ <=
   √π⁻¹*u^(-(1/2:eC)):=fun u hu p=>by
  rw[lZ hu.le,<-mf,<-nk u, <-i3 (eR io.le),<-nw,<-nk];exact ir (inv_anti₀ (g5 io hu)
   (by nlinarith[io]))
 by_cases p:a<=1/2
 · simpa only[n,jN p] using o a e.1 (by nlinarith[e.1])
 · simpa only[n,l4 p] using o (1-a) (eN e.2) (by nlinarith[e.2])
private lemma d6 {h : eC -> eC} (hh : gs h) : fb (fun x=>h x*(x*(1-x))^(-(3:eC)/2)) e5 /\
  ∫ x,iteratedDeriv 2 h x*√(2*x*(1-x)/π)∂e5 = -(1/(2*√(2*π))) * ∫ x,h x*(x*(1-x))^(-(3:eC)/2)∂e5:=by
 have O:fl 2 h:=hh.1;have u0:fk (deriv h):=O.continuous_deriv (by norm_num)
 have h8:fk (iteratedDeriv 2 h):=O.continuous_iteratedDeriv 2 kj
 obtain⟨p8,v8⟩:=iJ.exists_bound_of_continuousOn (s:=eE) u0.continuousOn;let B₁:eC:=max p8 0
 have u1:0<=B₁:=gB _ _;have h7:∀x∈eE,‖deriv h x‖<=B₁:=fun x e =>
  gO (v8 x e) (gv _ _)
 have N:fu h:=O.differentiable (by norm_num);have U:∀x∈eE,|h x|<=2*B₁*(x*(1-x)):=by
  intro x e;rcases ky x (1/2) with hx1 | hx2
  · have u6:=Convex.norm_image_sub_le_of_norm_deriv_le (s:=Icc 0 x) (fun y hy=>N.differentiableAt)
     (fun y hy=>h7 y ⟨hy.1,gO hy.2 e.2⟩) (convex_Icc 0 x)
     (left_mem_Icc.mpr e.1) (right_mem_Icc.mpr e.1)
    simp only[hh.2.1,jr,fZ,f6 e.1] at u6;have w7:1<=2*(1-x):=by linarith
    nlinarith[gk u1 e.1]
  · have u6:=Convex.norm_image_sub_le_of_norm_deriv_le (s:=Icc x 1) (fun y hy=>N.differentiableAt)
     (fun y hy=>h7 y ⟨gO e.1 hy.1,hy.2⟩) (convex_Icc x 1)
     (right_mem_Icc.mpr e.2) (left_mem_Icc.mpr e.2)
    simp only[hh.2.2,jr,fZ, show |x-1| = 1-x from by rw[nD,f6 (by linarith[e.2])]] at u6
    have w6:1<=2*x:=by linarith
    nlinarith[gk u1 (iw e.2)]
 have h6:fb (fun x=>(x*(1-x))^(-(1:eC)/2)) e5 := (bM.const_mul (√(2*π))).congr
   ((gq f5).mono fun x e=>by
    dsimp only;have q0:0<=x*(1-x):=gk e.1.le (iw e.2.le);rw[i3 jc.le,nw,<-ip,
     mul_inv_cancel₀ (eS jc).ne',iH,
     show -(1:eC)/2 = -((1:eC)/2) by ring,lZ q0,mf])
 have J:fb (fun x=>h x*(x*(1-x))^(-(3:eC)/2)) e5:=by
  have q9:ff (fun x=>h x*(x*(1-x))^(-(3:eC)/2)) (eF) :=
   O.continuous.continuousOn.mul (ContinuousOn.rpow_const (by fun_prop) fun x e =>
                                                               Or.inl (gW (g5 e.1 (eN e.2))))
  refine (h6.const_mul (2*B₁)).mono' (q9.aestronglyMeasurable f5) ?_
  filter_upwards[gq f5] with x e
  have p:0<x*(1-x):=g5 e.1 (eN e.2);rw[fZ,gK,gF (lI p _)]
  calc |h x| * (x*(1-x))^(-(3:eC)/2)
    _ <= (2*B₁*(x*(1-x)))*(x*(1-x))^(-(3:eC)/2) :=
       f4 (U x (fY e)) (by positivity)
    _ = 2*B₁*((x*(1-x))^(1:eC)*(x*(1-x))^(-(3:eC)/2)):=by rw[mD]; ring
    _ = 2*B₁*(x*(1-x))^(-(1:eC)/2):=by rw[<-lc p]; norm_num
 refine⟨J,?_⟩
 let w:eC->eC:=fun x=>√(x*(1-x))
 let Y:eC->eC:=fun x=>(1-2*x)/(2*√(x*(1-x)))
 let w2:eC->eC:=fun x=>-(1/4)*(x*(1-x))^(-(3:eC)/2)
 have R:∀x∈eF,fB w (Y x) x:=fun x e=>by
  have p:0<x*(1-x):=g5 e.1 (eN e.2);have hp:fB (fun t:eC=>t*(1-t)) (1-2*x) x:=by
   have:=(hasDerivAt_id' x).mul ((kH x (1:eC)).sub (hasDerivAt_id' x))
   exact this.congr_deriv (by simp only[Pi.sub_apply]; ring)
  exact hp.sqrt (gW p)
 have Z:∀x∈eF,fB Y (w2 x) x:=fun x e=>by
  have p:0<x*(1-x):=g5 e.1 (eN e.2);have u7:0<√(x*(1-x)):=eS p
  have p4:fB (fun t:eC=>1-2*t) (-2) x:=by
   have h1:fB (fun t:eC=>2*t) (2*1) x:=(hasDerivAt_id' x).const_mul 2
   exact ((kH x (1:eC)).sub h1).congr_deriv (by ring)
  have p5:fB (fun t:eC=>2*w t) (2*Y x) x:=(R x e).const_mul 2
  have hq:=p4.div p5 (gW (g5 two_pos u7));refine hq.congr_deriv ?_
  have v7:(x*(1-x))^(-(3:eC)/2) = (x*(1-x)*√(x*(1-x)))⁻¹:=by
   rw[show (-(3:eC)/2) = -((1:eC)+1/2) by ring,lZ (g3 p),
    lc p,mD,<-mf]
  simp only[w,Y,w2,v7];field_simp[gW u7,gW p];rw[hH (g3 p),mul_div_assoc,n6 (gW p)]; ring
 have u4:∀b:eC,0<b->b<1/4 -> ∫ x in b..(1-b),iteratedDeriv 2 h x*w x =
   (deriv h (1-b)*w (1-b)-deriv h b*w b) -
   (h (1-b)*Y (1-b)-h b*Y b) -
   (1/4)*∫ x in b..(1-b),h x*(x*(1-x))^(-(3:eC)/2):=by
  intro b w5 w4;have W:uIcc b (1-b)⊆eF:=by
   rw[lO (by linarith)];exact fun x e=>⟨by linarith[e.1],by linarith[e.2]⟩
  have q8:∀x∈uIcc b (1-b),fB (deriv h) (iteratedDeriv 2 h x) x:=fun x _=>by
   have hd:=((O.differentiable_iteratedDeriv 1 (by norm_num)) x).hasDerivAt
   rw[iteratedDeriv_succ,iteratedDeriv_one]; simpa[iteratedDeriv_one] using hd
  have p7:ff Y (uIcc b (1-b)) := (gd.sub (gd.mul j4)).div (gd.mul (j4.mul (gd.sub j4)).sqrt)
    fun x e=>gW (g5 two_pos (eS (g5 (W e).1 (eN (W e).2))))
  have p6:ff w2 (uIcc b (1-b)) := gd.mul ((j4.mul (gd.sub j4)).rpow_const
     fun x e=>Or.inl (gW (g5 (W e).1 (eN (W e).2))))
  have v4:=ib (u:=w) (v:=deriv h) (u':=Y) (v':=iteratedDeriv 2 h) (fun x e=>R x (W e)) q8
   (p7.intervalIntegrable) (h8.intervalIntegrable _ _)
  have v3:=ib (u:=Y) (v:=h) (u':=w2) (v':=deriv h) (fun x e=>Z x (W e))
   (fun x _=>N.differentiableAt.hasDerivAt)
   (p6.intervalIntegrable) (u0.intervalIntegrable _ _)
  have v1:∫ x in b..(1-b),iteratedDeriv 2 h x*w x = ∫ x in b..(1-b),w x*iteratedDeriv 2 h x :=
   gM fun x _=>iy _ _
  have v0:∫ x in b..(1-b),Y x*deriv h x = (h (1-b)*Y (1-b)-h b*Y b) +
   (1/4)*∫ x in b..(1-b),h x*(x*(1-x))^(-(3:eC)/2):=by
   rw[v3];have u9:∫ x in b..(1-b),w2 x*h x = -(1/4)*∫ x in b..(1-b),h x*(x*(1-x))^(-(3:eC)/2):=by
    rw[<-hO];exact gM fun x _=>by dsimp only[w2]; ring
   rw[u9]; ring
  rw[v1,v4,v0]; ring
 let b:ℕ->eC:=fun n=>1/((n:eC)+5)
 have o:∀n,0<b n:=fun n=>by dsimp only[b]; positivity
 have E:∀n,b n<1/4:=fun n=>by
  dsimp only[b]; rw[div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
 have q:Tendsto b fi (fE 0):=by
  have h1:Tendsto (fun n:ℕ=>((n:eC)+5)⁻¹) fi (fE 0) :=
   nx.comp (tendsto_natCast_atTop_atTop.atTop_add gA)
  simpa[b,one_div] using h1
 have T:∀g:eC->eC,fb g e5 -> Tendsto (fun n=>∫ x in b n..(1-b n),g x) fi (fE (∫ x,g x∂e5)) :=
  fun g hg=>by
   have p3:∀n,∫ x in b n..(1-b n),g x = ∫ x,(Ioc (b n) (1-b n)).indicator g x∂e5:=fun n=>by
    have hs:Ioc (b n) (1-b n)⊆eF:=fun x e =>
     ⟨(o n).trans e.1,e.2.trans_lt (by linarith[o n])⟩
    rw[gr (by linarith[E n]),
     iG jm,jx jm,
     ji hs]
   simp_rw[p3];refine gw (fun x=>|g x|) (fun _=>hg.aestronglyMeasurable.indicator jm) hg.abs
    (fun n=>eM fun x=>by
     by_cases e:x∈Ioc (b n) (1-b n)<;>simp[e]) ?_
   filter_upwards[gq f5] with x e
   refine gA.congr' ?_
   filter_upwards[q.eventually (k9 (lu e.1 (eN e.2)))] with n hn
   have hm:x∈Ioc (b n) (1-b n):=⟨(lt_min_iff.mp hn).1,by linarith[(lt_min_iff.mp hn).2]⟩
   exact (iu hm g).symm
 have u3:=T (fun x=>iteratedDeriv 2 h x*w x) ((aa
  (h8.continuousOn.mul (by unfold w; fun_prop))).integrable one_le_two)
 have Q:=T _ J;have K:∀f:ℕ->eC,(∀n,f n∈eF) -> Tendsto (fun n=>w (f n)) fi (fE 0) ->
  Tendsto (fun n=>deriv h (f n)*w (f n)) fi (fE 0) /\
  Tendsto (fun n=>h (f n)*Y (f n)) fi (fE 0):=by
  intro f hf p9;refine⟨?_,?_⟩
  · have v9:Tendsto (fun n=>B₁*w (f n)) fi (fE 0):=by
     have:=p9.const_mul B₁; rwa[jh] at this
    refine ol (fun n => ?_) v9
    rw[fZ,gK,f6 (eP _)];have q7:|deriv h (f n)|<=B₁:=by simpa only[fZ] using h7 (f n) (fY (hf n))
    exact f4 q7 (eP _)
  · have v9:Tendsto (fun n=>B₁*w (f n)) fi (fE 0):=by
     have:=p9.const_mul B₁; rwa[jh] at this
    refine ol (fun n => ?_) v9
    have u8:=hf n;have p:0<f n*(1-f n):=g5 u8.1 (eN u8.2);have u7:0<√(f n*(1-f n)):=eS p;rw[fZ,gK]
    have w0:|1-2*f n|<=1:=eU ⟨by linarith[u8.2],by linarith[u8.1]⟩
    have p2:|Y (f n)|<=1/(2*√(f n*(1-f n))):=by
     dsimp only[Y];have v2:0<2*√(f n*(1-f n)):=g5 two_pos u7;rw[abs_div,gF v2];exact kL w0 (g3 v2)
    calc |h (f n)| * |Y (f n)|
      _ <= (2*B₁*(f n*(1-f n)))*(1/(2*√(f n*(1-f n)))) :=
         g8 (U (f n) (fY u8)) p2 (go _)
          (by positivity)
      _ = B₁*w (f n):=by
         dsimp only[w]
         field_simp[gW u7]
         rw[hH (g3 p)]; ring
 have X:fk w:=by unfold w; fun_prop
 have p1:Tendsto (fun n=>w (b n)) fi (fE 0):=by
  have h0:=(X.tendsto 0).comp q;have q5:w 0=0:=by simp[w]
  rwa[q5] at h0
 have v6:Tendsto (fun n=>w (1-b n)) fi (fE 0):=by
  have q3:Tendsto (fun n=>1-b n) fi (fE (1-0)):=gA.sub q;rw[jr] at q3;have h1:=(X.tendsto 1).comp q3
  have q4:w 1=0:=by simp[w]
  rwa[q4] at h1
 have q2:=K b (fun n=>⟨o n,by linarith[E n]⟩) p1;have q1:=K (fun n=>1-b n)
  (fun n=>⟨by linarith[E n],by linarith[o n]⟩) v6
 have u2:Tendsto (fun n=>∫ x in b n..(1-b n),iteratedDeriv 2 h x*w x) fi
  (fE (-(1/4)*∫ x,h x*(x*(1-x))^(-(3:eC)/2)∂e5)):=by
  simp_rw[fun n=>u4 (b n) (o n) (E n)]
  have:=((q1.1.sub q2.1).sub (q1.2.sub q2.2)).sub (Q.const_mul (1/4));simpa[neg_mul] using this
 have v5:∫ x,iteratedDeriv 2 h x*w x∂e5 = -(1/4)*∫ x,h x*(x*(1-x))^(-(3:eC)/2)∂e5 := ie u3 u2
 have u5:∫ x,iteratedDeriv 2 h x*√(2*x*(1-x)/π)∂e5 = √(2/π)*∫ x,iteratedDeriv 2 h x*w x∂e5:=by
  rw[<-gh];refine gb ?_
  filter_upwards[gq f5] with x e
  have q0:0<=x*(1-x):=gk (g3 e.1) (by linarith[e.2]);have q6:√(2*x*(1-x)/π)=√(2/π)*w x:=by
   dsimp only[w];rw[<-i3 (by positivity:(0:eC)<=2/π)];congr 1; ring
  rw[q6]; ring
 rw[u5,v5,<-ip];congr 1;rw[lz (by norm_num:(0:eC)<=2),
  i3 (by norm_num:(0:eC)<=2)]
 have h2:0<√2:=eS (by norm_num);have hp:0<√π:=eS io;field_simp[gW h2,gW hp]
 rw[hH (by norm_num:(0:eC)<=2)];ring
private lemma au {α : Type*} [MeasurableSpace α] {μ : fI α}
 [IsFiniteMeasure μ] {f : α -> eC} (hf : fa f μ) (C : eC)
 (b : ∀ᵐ x ∂μ, |f x| ≤ C) : fb f μ :=
 (f7 C).mono' hf (b.mono fun x hx=>by rwa[fZ])
private lemma cL : fk (eX) := (gl (n:=2)).continuous_deriv (by norm_num)
private lemma ci {e : Type*} (T : Finset e) (g : e -> eC) : 0<=∏ b∈T,e4 (g b)/\∏ b∈T,e4 (g b)<=1 :=
 ⟨g7 fun _ _=>f1 _, ii (fun _ _=>f1 _) fun _ _=>gi _⟩
private lemma b4 {Y : Type*} [MeasurableSpace Y]
 {P : fI Y} [IsProbabilityMeasure P] {R : Y -> eC -> eC}
 {W : gf -> eC} {h : eC -> eC} {S : Finset eC} {η : eC}
 (K : ∀ e, ff (R e) (eE)) (X : fe (fun e => fW (R e)))
 (T : fk W) (U : ∀ z, |W z| ≤ 1)
 (hh : gs h) (o : ∀ a ∈ S, a ∈ eF) :
 Tendsto (fun n:eC=>∫ e,W (fW (R e)) * eZ (gD S η n) (fW (R e)) (fW h)∂P) (eO)
  (fE (∑ a∈S,h a*(η⁻¹*∫ e,W (fW (R e)) * eX (R e a/η) * ∏ b∈S.erase a,e4 (R e b/η)∂P))):=by
 obtain⟨C₁,N,p⟩:=ax;have E:=cL;have w:∀n b:eC,fe (fun z:gf=>eY (fW (f8 b n)) z/η) :=
  fun _ _=>((fN.inner fO).div_const η).measurable
 have q:∀n a:eC,fe (fun e=>W (fW (R e)) * eX (eY (fW (f8 a n)) (fW (R e))/η) * ∏ b∈S.erase a,e4
   (eY (fW (f8 b n)) (fW (R e))/η)):=fun n a =>
  (((T.measurable.mul (E.measurable.comp (w n a))).mul (iE _ fun b _ =>
    fL.measurable.comp (w n b))).comp X)
 have v:∀n a e,|W (fW (R e)) * eX (eY (fW (f8 a n)) (fW (R e))/η) * ∏ b∈S.erase a,e4
   (eY (fW (f8 b n)) (fW (R e))/η)|<=C₁:=fun n a e=>by
  obtain⟨Q,O⟩:=ci (S.erase a) fun b=>eY (fW (f8 b n)) (fW (R e))/η
  rw[gK,gK,f6 Q];exact (f9 (by positivity) O).trans ((gu (go _) (U _)).trans (p _))
 refine (kt S fun a J =>
  (aN (o a J) hh.1.continuous.continuousOn).mul ((gP (fun _=>C₁)
    (eM fun n=>(q n a).aestronglyMeasurable)
    (eM fun n=>eM fun e =>
     (fZ _).trans_le (v n a e)) (f7 C₁)
    (eM fun e=>(gA.mul ((E.tendsto _).comp ((aN (o a J) (K e)).div_const η))).mul
     (tendsto_finsetProd _ fun b hb=>(fL.tendsto _).comp ((aN (o b (iY hb))
       (K e)).div_const η)))).const_mul η⁻¹)).congr fun n=>by
  have Z:∀a∈S,fb (fun e =>
   eY (fW (f8 a n)) (fW h)*(η⁻¹*(W (fW (R e)) * eX (eY (fW (f8 a n)) (fW (R e))/η) *
    ∏ b∈S.erase a,e4 (eY (fW (f8 b n)) (fW (R e))/η)))) P:=fun a _ =>
   ((au (q n a).aestronglyMeasurable C₁ (eM (v n a))).const_mul η⁻¹).const_mul _
  simp_rw[<-gh]; rw[<-iZ S Z];exact gb (eM fun e=>by
   dsimp only; unfold eZ; rw[cg,gN];exact ga rfl fun a _=>by ring)
private lemma b0 {O : Type*} [MeasurableSpace O]
 {P : fI O} [IsProbabilityMeasure P] {μ : fI gf} {R : O -> eC -> eC}
 {h : eC -> eC} {S : Finset eC} {η : eC}
 (J : ∀ e, ff (R e) (eE))
 (p : fe (fun e => fW (R e)))
 (n : μ = P.map (fun e => fW (R e)))
 (v : fb (fun z : gf => ‖z‖) μ)
 (hh : gs h) (o : ∀ a ∈ S, a ∈ eF) (_hη : 0 < η) :
 Tendsto (fun q:eC=>ik μ h (gD S η q)) (eO) (fE ((∑ a∈S,η⁻¹*h a*∫ e,eX (R e a/η) *
   ∏ b∈S.erase a,e4 (R e b/η)∂P) +
   ∫ e,(∏ a∈S,e4 (R e a/η)) * eY (fW (e0 h)) (fW (R e))∂P)):=by
 let D_max:eC:=‖fW (e0 h)‖;have w:=b4 (P:=P) (W:=fun _=>1) (η:=η) J p fN (fun _=>by norm_num) hh o
 simp only[iH] at w;rw[show (∑ a∈S,η⁻¹*h a*∫ e,eX (R e a/η) * ∏ b∈S.erase a,e4 (R e b/η)∂P) =
  ∑ a∈S,h a*(η⁻¹*∫ e,eX (R e a/η) * ∏ b∈S.erase a,e4 (R e b/η)∂P) from
  ga rfl fun _ _=>by ring]
 refine (w.add ?_).congr fun q=>by
  have E:=ao (zZ (aF S η q));unfold ik ibpfBoundary; rw[n,integral_map (f:=fun z =>
   eZ (gD S η q) z (fW h)) p.aemeasurable
   ((apply eC eC (fW h)).continuous.comp E.2.1).aestronglyMeasurable,
   gz (f:=fun z=>gD S η q z * eY (fW (e0 h)) z) p.aemeasurable
    (E.1.continuous.mul (fN.inner fO)).aestronglyMeasurable]
 · have K:fb (fun e=>D_max*‖fW (R e)‖) P := ((hD jF.aestronglyMeasurable p.aemeasurable).mp
     (n ▸ v)).const_mul D_max
   exact gP (F:=fun q e=>gD S η q (fW (R e)) * eY (fW (e0 h)) (fW (R e))) (fun e=>D_max*‖fW (R e)‖)
    (eM fun q=>((((ao (zZ (aF S η q))).1.continuous).mul
     (fN.inner fO)).measurable.comp p).aestronglyMeasurable)
    (eM fun q=>eM fun e=>by
     have Q:=aY S η q (fW (R e));rw[fZ,gK,f6 Q.1];exact (gu (go _) Q.2).trans (iD _ _))
    K
    (eM fun e=>(tendsto_finsetProd S fun a N =>
     (fL.tendsto _).comp ((aN (o a N) (J e)).div_const η)).mul gA)

/-- Exact `N`-point boundary-limit formula (Theorem 2): for the reflected Brownian bridge law
`μ^{|β|}`, every test direction `h ∈ D_0^2[0, 1]`, and every finite probe set `S ⊂ (0, 1)`, the
smooth `[0, 1]`-valued cylinder probes `F_{S, η, δ} = multipointProbe S η δ ∈ FC_b^∞(L^2(0, 1))`
satisfy
`lim_{η ↓ 0} lim_{δ ↓ 0} Λ_h(F_{S, η, δ}) = sqrt(2 / π) * ∑_{a ∈ S} h(a) / sqrt(a (1 - a))`
`  + ∫_0^1 h''(x) sqrt(2 x (1 - x) / π) dx`,
together with the exact singular integration-by-parts representation of the bulk drift term. -/
theorem exact_multipoint_ibpf_limit {μ : Measure L2Unit} (hμ : IsReflectedBrownianBridgeLaw μ)
    {h : ℝ → ℝ} (hh : IsDirichletDomainC2 h) (S : Finset ℝ) (hS : (S : Set ℝ) ⊆ Ioo 0 1) :
    (∀ η δ : ℝ, IsCylinderFCbSmooth (multipointProbe S η δ) ∧
      ∀ z : L2Unit, 0 ≤ multipointProbe S η δ z ∧ multipointProbe S η δ z ≤ 1) ∧
    (∃ L : ℝ → ℝ,
      (∀ η : ℝ, 0 < η →
        Tendsto (fun δ : ℝ => ibpfBoundary μ h (multipointProbe S η δ)) (𝓝[>] 0) (𝓝 (L η))) ∧
      Tendsto L (𝓝[>] 0)
        (𝓝 (Real.sqrt (2 / Real.pi) * (∑ a ∈ S, h a / Real.sqrt (a * (1 - a))) +
          ∫ x, iteratedDeriv 2 h x * Real.sqrt (2 * x * (1 - x) / Real.pi) ∂unitMeasure))) ∧
    Integrable (fun x => h x * (x * (1 - x)) ^ (-(3 : ℝ) / 2)) unitMeasure ∧
    ibpfBoundary μ h (fun _ => 1) =
      ∫ x, iteratedDeriv 2 h x * Real.sqrt (2 * x * (1 - x) / Real.pi) ∂unitMeasure ∧
    ∫ x, iteratedDeriv 2 h x * Real.sqrt (2 * x * (1 - x) / Real.pi) ∂unitMeasure =
      -(1 / (2 * Real.sqrt (2 * Real.pi))) *
        ∫ x, h x * (x * (1 - x)) ^ (-(3 : ℝ) / 2) ∂unitMeasure := by
 classical
 refine⟨fun η δ=>⟨aF S η δ,aY S η δ⟩, ?_⟩
 obtain⟨Ω,v0,P,β,n,rfl⟩:=hμ;let _:MeasurableSpace Ω:=v0;have:fF P:=n.1
 let Z:Ω->L2Unit:=fun e=>fW (fun x=>|β e x|)
 have X:fe Z:=ah (fun e=>(n.2.1 e).1.abs) fun t ht=>(n.2.2.1 t ht).abs
 have o:fk (e0 h):=hh.1.continuous_iteratedDeriv 2 kj;have Y:fj (e0 h) := aa o.continuousOn
 have q:ik (P.map Z) h (fun _=>1) = ∫ x,e0 h x*√(2*x*(1-x)/π)∂e5:=by
  unfold ik ibpfBoundary;have W:∀z:gf,eZ (fun _:gf=>(1:eC)) z (fW h)=0 :=
   fun z=>by unfold eZ; rw[(hasFDerivAt_const (1:eC) z).fderiv]; rfl
  simp_rw[W,integral_zero,lU,iH];have v4:fk (fun z:gf=>eY (fW (e0 h)) z) := fN.inner fO
  rw[gz X.aemeasurable v4.aestronglyMeasurable];have J:∀e,eY (fW (e0 h)) (Z e) =
   ∫ x,e0 h x * |β e x|∂e5:=fun e =>
   aq Y (aa (n.2.1 e).1.abs)
  simp_rw[J];obtain⟨u7,u1⟩:=iJ.exists_bound_of_continuousOn (s:=eE) o.continuousOn
  let B₂:eC:=max u7 0;let K:Ω × eC->eC:=fun p =>
   if p.2∈eF then e0 h p.2 * |β p.1 p.2| else 0
  have u9:fe K:=by
   have v3:=aX (fun e=>(n.2.1 e).1) n.2.2.1;have v5:K=fun p=>if p.2∈eF then
    e0 h p.2 * |if p.2∈eF then β p.1 p.2 else 0| else 0:=by
    ext p; dsimp only[K]; by_cases hp:p.2∈Ioo (0:ℝ) 1<;>simp[hp]
   rw[v5];exact Measurable.ite (measurableSet_Ioo.preimage i8)
    ((o.measurable.comp i8).mul v3.abs) fM
  have u0:fb K (P.prod e5):=by
   refine⟨u9.aestronglyMeasurable,?_⟩
   rw[hasFiniteIntegral_iff_norm,lintegral_prod_symm _ u9.norm.ennreal_ofReal.aemeasurable]
   have v2:∀x∈eF, ∫⁻ e,ofReal ‖K (e,x)‖∂P<=ofReal B₂:=by
    intro x E;have h7:=b2 n (fY E);have u8:=n.2.2.1 x (fY E)
    have u2:0<=x*(1-x):=gk (g3 E.1) (by linarith[E.2]);have R:∫ e,|β e x|∂P<=1:=by
     rw[<-gz u8.aemeasurable (by fun_prop),h7, cz _ u2];have h1:2*(x*(1-x))/π<=1:=by
      rw[jd io];nlinarith[m9,E.1,E.2]
     exact Real.sqrt_le_one.mpr (by simpa[mul_assoc] using h1)
    have O:fb (fun e=>|β e x|) P:=by
     have h6:fb (fun y:eC=>|y|) (fy (x*(1-x)).toNNReal) := ((memLp_id_gaussianReal' (μ:=(0:eC))
       (v:=(x*(1-x)).toNNReal) 1 (by norm_num)).integrable kj).norm
     rw[<-h7] at h6;exact (hD (by fun_prop) u8.aemeasurable).mp h6
    calc ∫⁻ e,ofReal ‖K (e,x)‖∂P
      _ <= ∫⁻ e,ofReal (B₂ * |β e x|)∂P:=by
         refine lintegral_mono fun e=>iz ?_
         simp only[K,jN E,fZ,gK,abs_abs]
         exact f4
          (le_trans (by simpa[Real.norm_eq_abs] using u1 x (fY E))
                         (gv _ _)) (go _)
      _ = ofReal (B₂*∫ e,|β e x|∂P):=by
         rw[<-gY (O.const_mul B₂)
          (eM fun _=>gk (gB _ _) (go _)),
          gh]
      _<=ofReal B₂ :=
         iz (f9 (gB _ _) R)
   calc ∫⁻ x,(∫⁻ e,ofReal ‖K (e,x)‖∂P)∂e5
     _ <= ∫⁻ _,ofReal B₂∂e5:=by
        refine om ?_
        filter_upwards[gq f5] with x E using v2 x E
     _ = ofReal B₂:=by simp
     _ < ⊤:=kO
  have T:(∫ e,(∫ x,e0 h x * |β e x|∂e5)∂P) = ∫ e,(∫ x,K (e,x)∂e5)∂P:=by
   refine gb (eM fun e=>gb ?_)
   filter_upwards[gq f5] with x E
   dsimp only[K]; rw[jN E]
  rw[T,integral_integral_swap u0];refine gb ?_
  filter_upwards[gq f5] with x E
  simp only[K,jN E];rw[gh,<-gz (n.2.2.1 x (fY E)).aemeasurable (by fun_prop),b2 n (fY E),
   cz _ (gk (g3 E.1) (by linarith[E.2]))]
  congr 2; ring
 let L:eC->eC:=fun η =>
  (∑ a∈S,η⁻¹*h a*∫ e,eX (|β e a| / η) * ∏ b∈S.erase a,e4 (|β e b| / η)∂P) +
  ∫ e,(∏ a∈S,e4 (|β e a| / η)) * eY (fW (e0 h)) (Z e)∂P
 have U:=d6 hh;refine⟨⟨L,?_,?_⟩,U.1,q,U.2⟩
 · intro η Q;have u4:fb (fun z:gf=>‖z‖) (P.map Z) := (hD jF.aestronglyMeasurable X.aemeasurable).mpr
     ((bE n).congr (eM fun e=>(bq (n.2.1 e).1).symm))
   exact b0 (fun e=>(n.2.1 e).1.abs) X rfl u4 hh (fun a ha=>hS ha) Q
 · refine Tendsto.add ?_ ?_
   · rw[gN];refine kt S fun a w => ?_
     have h8:=(bX n S hS w).const_mul (h a);have u3:h a*(√(2/π)/√(a*(1-a))) =
      √(2/π)*(h a/√(a*(1-a))):=by ring
     rw[<-u3];exact h8.congr fun η=>by ring
   · rw[<-q];have u6:ik (P.map Z) h (fun _=>1) = ∫ e,eY (fW (e0 h)) (Z e)∂P:=by
      unfold ik ibpfBoundary;have W:∀z:gf,eZ (fun _:gf=>(1:eC)) z (fW h)=0 := fun _=>by simp[eZ]
      simp_rw[W,integral_zero,lU,iH];exact gz X.aemeasurable
       ((fN.inner fO).measurable.aestronglyMeasurable)
     rw[u6];have h0:∀ᵐ e∂P,∀a∈S,β e a≠0 := (eventually_all_finset S).mpr fun a w=>dF n (hS w)
     refine gP (fun e=>‖fW (e0 h)‖*‖fW (β e)‖) ?_ ?_
      ((bE n).const_mul _) ?_
     · filter_upwards with η
       have h6:fe (fun e=>∏ a∈S,e4 (|β e a| / η)) := iE _ fun a w =>
         fL.measurable.comp (((n.2.2.1 a (fY (hS w))).abs).div_const η)
       have v1:fe (fun e=>eY (fW (e0 h)) (Z e)) := ((fN.inner fO).measurable.comp X)
       exact (h6.mul v1).aestronglyMeasurable
     · filter_upwards with η
       refine eM fun e => ?_
       rw[fZ,gK, f6 (g7 fun _ _=>f1 _)];exact (gu (go _) (ii (fun _ _=>f1 _) (fun _ _=>gi _))).trans
        ((iD (fW (e0 h)) (Z e)).trans_eq (kF (‖fW (e0 h)‖ * ·) (bq (n.2.1 e).1)))
     · filter_upwards[h0] with e hω
       refine gA.congr' ?_
       have u5:∀a∈S,∀ᶠ η:eC in eO,1<=|β e a| / η:=fun a w=>by
        filter_upwards[Ioo_mem_nhdsGT (l9 (hω a w))] with η Q
        exact (lf Q.1).mpr (g3 Q.2)
       filter_upwards[(eventually_all_finset S).mpr u5] with η Q
       rw[m4 fun a w=>hQ (Q a w), iH]
/-! ### Theorems 3 & 4: Two-Sided Unboundedness and Universal Vector-fI Non-Representability -/
private lemma bn {h : eC -> eC} (v : ff h (eE)) (W : h 0 = 0) (h1 : h 1 = 0) (E : ¬ EqOn h 0 (eE)) :
 ∃(c d δ₀:eC),0<c/\c<d/\d<1/\0<δ₀ /\ ((∀x∈Icc c d,δ₀<=h x)\/(∀x∈Icc c d,h x<=-δ₀)):=by
 have J:∃b∈eF,h b≠0:=by
  by_contra hall
  push Not at hall;apply E
  intro x q;rcases jG q.1 with rfl | hx0
  · exact W
  · rcases jG q.2 with rfl | hx1
    · exact h1
    · exact hall x ⟨hx0,hx1⟩
 obtain⟨b,e,n⟩:=J;let δ₀:eC:=|h b| / 2;have p:0<δ₀:=i0 (l9 n);obtain⟨r,T,w⟩:=ma (v b (fY e)) δ₀ p
 let ρ:eC:=min (r/2) (min (b/2) ((1-b)/2))
 have U:0<ρ:=lu (i0 T) (lu (by linarith[e.1]) (by linarith[e.2]));have R:ρ<r:=gI (iP _ _) (j1 T)
 have O:0<b-ρ:=by have:ρ<=b/2:=gO (ia _ _) (iP _ _);linarith[e.1]
 have K:b+ρ<1:=by have:ρ<=(1-b)/2:=gO (ia _ _) (ia _ _);linarith[e.2]
 refine⟨b-ρ,b+ρ,δ₀,O,by linarith,K,p,?_⟩
 rcases ke n with hneg | hpos
 · refine Or.inr fun x q => ?_
   have o:dist x b<r:=by rw[gJ,mU]; exact⟨by linarith[q.1],by linarith[q.2]⟩
   have Q:=w ⟨by linarith[q.1],by linarith[q.2]⟩ o;rw[gJ,mU] at Q
   have N:δ₀ = -h b/2:=by dsimp only[δ₀]; rw[kC hneg]
   linarith
 · refine Or.inl fun x q => ?_
   have o:dist x b<r:=by rw[gJ,mU]; exact⟨by linarith[q.1],by linarith[q.2]⟩
   have Q:=w ⟨by linarith[q.1],by linarith[q.2]⟩ o;rw[gJ,mU] at Q
   have N:δ₀=h b/2:=by dsimp only[δ₀]; rw[gF hpos]
   linarith
private noncomputable def ce (c d : eC) (N : ℕ) : Finset eC :=
 (e8 N).image (fun k:ℕ=>c+((k:eC)+1)/((N:eC)+2)*(d-c))
private lemma cu {c d : eC} (U : 0 < c) (Q : c < d) (T : d < 1) (N : ℕ) : (ce c d N).card=N /\
  (ce c d N:Set eC)⊆Icc c d /\
  (ce c d N:Set eC)⊆eF:=by
 have e:(0:eC)<(N:eC)+2:=by positivity
 have b:0<d-c:=eN Q;have v:fV (fun k:ℕ=>c+((k:eC)+1)/((N:eC)+2)*(d-c)):=by
  intro o n O;have h1:((o:eC)+1)/((N:eC)+2)=((n:eC)+1)/((N:eC)+2) :=
   mul_right_cancel₀ (gW b) (add_left_cancel O)
  have h2:(o:eC)=(n:eC):=by have:=(div_eq_div_iff (gW e) (gW e)).mp h1;nlinarith
  exact Nat.cast_injective h2
 have q:(ce c d N).card=N:=by rw[ce,mw _ v,k6]
 have p:(ce c d N:Set eC)⊆Icc c d:=by
  intro x w;simp only[ce,Finset.coe_image,Finset.coe_range,mem_image,mem_Iio] at w
  obtain⟨k,R,rfl⟩:=w;have K:(k:eC)+1<(N:eC)+2:=by
   have:(k:eC)<(N:eC):=nK R;linarith
  have J:0<((k:eC)+1)/((N:eC)+2):=by positivity
  have E:((k:eC)+1)/((N:eC)+2)<1:=(div_lt_one e).mpr K;exact⟨by nlinarith,by nlinarith⟩
 exact⟨q,p,p.trans fun x w=>⟨gj U w.1,gI w.2 T⟩⟩
private lemma cS {μ : fI gf} [IsProbabilityMeasure μ]
 (J : fb (fun z : gf => ‖z‖) μ) {h : eC -> eC} (hh : gs h)
 (u4 : ¬ EqOn h 0 (eE))
 (p : ∀ (h' : eC -> eC), gs h' →
  (∃ c d b : eC, 0 < c ∧ c < d ∧ d < 1 ∧ 0 < b ∧ ∀ x ∈ Icc c d, b ≤ h' x) →
  ∀ K : eC, ∃ F : gf -> eC, iK F ∧ (∀ z, 0 ≤ F z ∧ F z ≤ 1) ∧ K < ik μ h' F) (M : eC) :
 (∃Fpos:gf->eC,iK Fpos/\(∀z,0<=Fpos z/\Fpos z<=1) /\ M < ik μ h Fpos) /\
 (∃Fneg:gf->eC,iK Fneg/\(∀z,0<=Fneg z/\Fneg z<=1) /\ ik μ h Fneg < -M):=by
 let D:eC:=ik μ h (fun _=>1);have q:∀F,iK F -> ik μ h (fun z=>1-F z)=D-ik μ h F:=fun F hFs=>by
  have U:=ao (zZ hFs);obtain⟨h8,T⟩:=U.2.2.1
  have u7:∀z,eZ (fun w=>1-F w) z (fW h) = -eZ F z (fW h) := fun z=>by
    have u1:=((hasFDerivAt_const (1:eC) z).sub (U.1 z).hasFDerivAt).fderiv;rw[mx] at u1
    change eZ ((fun _:gf=>(1:eC))-F) z (fW h) = _;unfold eZ;rw[u1]; rfl
  have u5:fb (fun z=>F z*eY (fW (e0 h)) z) μ := (J.const_mul (max h8 0*‖fW (e0 h)‖)).mono'
    (U.1.continuous.mul (fN.inner fO)).aestronglyMeasurable
    (eM fun z=>by rw[fZ,gK,ip];exact g8 ((T z).trans (gv _ _)) (iD _ _) (go _) (gB _ _))
  have u6:fb (fun z=>eY (fW (e0 h)) z) μ := (J.const_mul ‖fW (e0 h)‖).mono'
    (fN.inner fO).aestronglyMeasurable
    (eM fun z=>fZ _ ▸ iD _ _)
  dsimp only[D]; unfold ik ibpfBoundary;simp_rw[u7,show ∀z:gf,eZ (fun _:gf=>(1:eC)) z (fW h)=0
   from fun _=>by simp[eZ],integral_zero,zero_add,integral_neg,sub_mul,one_mul,
   j0 u6 u5]
  ring
 have O:∀(F:gf->eC),iK F->iK (fun z=>1-F z) := fun _ ⟨k,g,ℓ,⟨hgc,hmd⟩,hFg⟩ =>
   ⟨k,fun y=>1-g y,ℓ,⟨iX.sub hgc,fun r=>by
    rcases eq_or_ne r 0 with rfl | hr
    · obtain⟨M₀,R⟩:=hmd 0;refine⟨1+M₀,fun y => ?_⟩
      have h0:‖g y‖<=M₀:=by
       simpa only[iteratedFDeriv_zero_eq_comp,Function.comp_apply,
        LinearIsometryEquiv.norm_map] using R y
      rw[iteratedFDeriv_zero_eq_comp,Function.comp_apply,LinearIsometryEquiv.norm_map]
      exact (norm_sub_le (1:eC) (g y)).trans (by rw[norm_one]; linarith)
    · obtain⟨Mr,u8⟩:=hmd r;refine⟨Mr,fun y => ?_⟩
      change ‖iteratedFDeriv ℝ r ((fun _:Fin k->eC=>(1:eC))-g) y‖<=Mr
      rw[iteratedFDeriv_sub_apply (contDiff_const.contDiffAt (x:=y)) (hgc.contDiffAt.of_le (jA oj)),
       iteratedFDeriv_const_of_ne hr,Pi.zero_apply,mx,norm_neg]
      exact u8 y⟩,fun z=>by simp only[hFg z]⟩
 obtain⟨c,d,b,hc,E,hd,e,Q⟩ := bn hh.1.continuous.continuousOn hh.2.1 hh.2.2 u4
 have v:∀F,ik μ (fun x=>-h x) F = -ik μ h F:=fun F=>by
  have h1:fW (fun x=>-h x) = -fW h:=by
   simpa only[nW,neg_one_smul] using ay (-1:eC) (aa hh.1.continuous.continuousOn)
  have h2:fW (e0 fun x=>-h x) = -fW (e0 h):=by
   have ht:(e0 fun x=>-h x)=fun x=>-e0 h x :=
    funext fun _=>by simpa only[nW] using iteratedDeriv_const_mul (-1:eC) hh.1.contDiffAt
   rw[ht]; simpa only[nW,neg_one_smul] using
    ay (-1:eC) (aa ((hh.1.continuous_iteratedDeriv 2 (by norm_num))).continuousOn)
  unfold ik ibpfBoundary;simp_rw[h1,h2,map_neg,inner_neg_left,mul_neg,lQ]; ring
 rcases Q with hpos | hneg
 · obtain⟨Fp,W,Y,X⟩:=p h hh ⟨c,d,b,hc,E,hd,e,hpos⟩ M
   obtain⟨Fq,n,o,N⟩:=p h hh ⟨c,d,b,hc,E,hd,e,hpos⟩ (D+M);exact⟨⟨Fp,W,Y,X⟩,⟨fun z=>1-Fq z,O Fq n,
    fun z=>⟨by linarith[(o z).2],by linarith[(o z).1]⟩,by rw[q Fq n]; linarith⟩⟩
 · have u0:gs (fun x=>-h x) := ⟨hh.1.neg,by simp[hh.2.1],by simp[hh.2.2]⟩
   have hp':∀x∈Icc c d,b<=-h x:=fun x hx=>by linarith[hneg x hx]
   obtain⟨Fn,Z,h7,h6⟩:=p _ u0 ⟨c,d,b,hc,E,hd,e,hp'⟩ M
   obtain⟨Fq,n,o,N⟩:=p _ u0 ⟨c,d,b,hc,E,hd,e,hp'⟩ (M-D);rw[v] at h6 N;exact⟨⟨fun z=>1-Fq z,O Fq n,
    fun z=>⟨by linarith[(o z).2],by linarith[(o z).1]⟩,by rw[q Fq n]; linarith⟩,
    ⟨Fn,Z,h7,by linarith⟩⟩

/-- Two-sided unboundedness of the Grothaus-Vosshall boundary functional (Theorem 3a): for every
`h ∈ D_0^2[0, 1]` not identically zero on `[0, 1]` and every `M : ℝ`, there exist smooth cylinder
functionals `F₊, F₋ ∈ FC_b^∞(L^2(0, 1))` with `0 ≤ F₊ ≤ 1` and `0 ≤ F₋ ≤ 1` everywhere such that
`Λ_h(F₊) > M` and `Λ_h(F₋) < -M`. -/
theorem ibpfBoundary_two_sided_unbounded {μ : Measure L2Unit}
    (hμ : IsReflectedBrownianBridgeLaw μ) {h : ℝ → ℝ} (hh : IsDirichletDomainC2 h)
    (hne : ¬ EqOn h 0 (Icc 0 1)) (M : ℝ) :
    ∃ Fpos Fneg : L2Unit → ℝ,
      IsCylinderFCbSmooth Fpos ∧ IsCylinderFCbSmooth Fneg ∧
      (∀ z, 0 ≤ Fpos z ∧ Fpos z ≤ 1) ∧ (∀ z, 0 ≤ Fneg z ∧ Fneg z ≤ 1) ∧
      M < ibpfBoundary μ h Fpos ∧ ibpfBoundary μ h Fneg < -M := by
 obtain⟨p,_,E,_⟩:=aU hμ;have:fF μ:=p;obtain⟨⟨Fp,Q,T,R⟩,⟨Fn,hFns,hFnb,hFnl⟩⟩ :=
  cS E hh hne (fun h' hh' ⟨c,d,δ₀,hc,hcd,hd,hδ₀,hpos⟩ K=>by
   let D':eC:=ik μ h' (fun _=>1);let K':eC:=max K 0 + |D'| + 2;obtain⟨N,hN⟩:=kl (K'/(2*√(2/π)*δ₀))
   have h0:K'<(N:eC)*(2*√(2/π)*δ₀) := (div_lt_iff₀ (by positivity)).mp hN;let S:=ce c d N
   obtain⟨q,e,b⟩:=cu hc hcd hd N;obtain⟨U,⟨L,J,n⟩,_,hd1,_⟩:=exact_multipoint_ibpf_limit hμ hh' S b
   rw[<-hd1] at n;have h7:(N:eC)*(2*√(2/π)*δ₀) <= √(2/π)*∑ a∈S,h' a/√(a*(1-a)):=by
    rw[gN,show (N:eC)*(2*√(2/π)*δ₀) = ∑ _ ∈ S,2*√(2/π)*δ₀ by rw[jI,q,km]];refine gR fun a v => ?_
    have ha:=b v;have Y:√(a*(1-a))<=1/2:=by
     rw[<-jP (by norm_num:(0:eC)<=1/2)];exact ir (by nlinarith[iQ (a-1/2)])
    have w:(2:eC)<=(√(a*(1-a)))⁻¹:=by
     simpa only[mT,inv_inv] using inv_anti₀ (eS (g5 ha.1 (eN ha.2))) Y
    have hm:=g8 (hpos a (e v)) w two_pos.le (hδ₀.le.trans (hpos a (e v)))
    calc 2*√(2/π)*δ₀=√(2/π)*(δ₀*2):=by ring
      _<=√(2/π)*(h' a/√(a*(1-a))) :=
         f2 (by rwa[kf]) (eP _)
   have Z:K<√(2/π)*(∑ a∈S,h' a/√(a*(1-a)))+D':=by
    have h1:K + |D'| < (N:eC)*(2*√(2/π)*δ₀) := gI (by dsimp only[K']; linarith[gv K 0]) h0
    linarith[neg_abs_le D']
   obtain⟨W,O,X⟩:=((n.eventually (nh Z)).and i5).exists;obtain⟨δ,o,_⟩ :=
    (((J W X).eventually (nh O)).and i5).exists
   exact⟨gD S W δ,(U W δ).1,(U W δ).2,o⟩) M
 exact⟨Fp,Fn,Q,hFns,T,hFnb,R,hFnl⟩

/-- Exact scalar signed-measure characterization (Theorem 3b): for `μ^{|β|}` and `h ∈ D_0^2[0, 1]`,
`Λ_h` is represented by a finite signed Borel measure on `L^2(0, 1)` (even restricted to
`FC_b^∞(L^2(0, 1))`) if and only if `h` vanishes identically on `[0, 1]`. -/
theorem hasSignedMeasureRep_iff_eqOn_zero {μ : Measure L2Unit}
    (hμ : IsReflectedBrownianBridgeLaw μ) {h : ℝ → ℝ} (hh : IsDirichletDomainC2 h) :
    HasSignedMeasureRep μ h ↔ EqOn h 0 (Icc 0 1) := by
 constructor
 · rintro⟨νPos,νNeg,hfinP,hfinN,hrep⟩;by_contra hne
   let M:eC:=νPos.real univ+νNeg.real univ+1
   obtain⟨Fpos,_,w,_,e,_,v,_⟩:=ibpfBoundary_two_sided_unbounded hμ hh hne M;have E:fk Fpos :=
    (ao (zZ w)).1.continuous
   have o:fb Fpos νPos := (f7 (1:eC)).mono' E.aestronglyMeasurable
     (eM fun z=>by rw[fZ,f6 (e z).1]; exact (e z).2)
   have K:fb Fpos νNeg := (f7 (1:eC)).mono' E.aestronglyMeasurable
     (eM fun z=>by rw[fZ,f6 (e z).1]; exact (e z).2)
   have Q:∫ z,Fpos z ∂νPos<=νPos.real univ:=by
    calc ∫ z,Fpos z ∂νPos<=∫ _,(1:eC) ∂νPos :=
          ly o (f7 1) fun z=>(e z).2
      _ = νPos.real univ:=by simp
   have R:0<=∫ z,Fpos z ∂νNeg:=iq fun z=>(e z).1
   have O:0<=νNeg.real univ:=gV;rw[hrep Fpos w] at v;dsimp only[M] at v;linarith
 · intro n;refine⟨0,0,inferInstance,inferInstance,fun F _ => ?_⟩
   have N:fW h=0:=by rw[<-bj];exact aC fun x J=>n (fY J)
   have p:fW (e0 h)=0:=by
    rw[<-bj];refine aC fun x J => ?_
    have q:h =ᶠ[fE x] (fun _:eC=>(0:eC)):=by
     filter_upwards[Ioo_mem_nhds J.1 J.2] with y hy using n (fY hy)
    unfold e0;rw[q.iteratedDeriv_eq,nY]; simp
   simp[ibpfBoundary,N,p]
private lemma a8 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace eC H] (V : fT gf (fS H))
 [IsFiniteMeasure V.variation] (u : H) (νPos νNeg : fI gf)
 [IsFiniteMeasure νPos] [IsFiniteMeasure νNeg]
 (hV : ∀ B : Set gf, fd B -> V B u = νPos.real B - νNeg.real B)
 {F : gf -> eC} (E : fe F) {C : eC} (hC : 0 ≤ C) (R : ∀ z, |F z| ≤ C) :
 (∫ᵛ z,F z ∂•V) u=(∫ z,F z ∂νPos) - ∫ z,F z ∂νNeg:=by
 let ev:fS H →L[ℝ] eC:=apply eC eC u
 let b:ℕ->SimpleFunc gf eC:=SimpleFunc.approxOn F E (Icc (-C) C) 0 (by rw[nP]; exact⟨m7 hC,hC⟩)
 have q:∀n z,b n z∈Icc (-C) C:=fun n z=>SimpleFunc.approxOn_mem E _ n z
 have e:∀n z,|b n z|<=C:=fun n z=>eU (q n z)
 have o:∀z,Tendsto (fun n=>b n z) fi (fE (F z)):=fun z =>
  SimpleFunc.tendsto_approxOn E _ (by simp[abs_le.mp (R z)])
 have v:∀n:ℕ,(∫ᵛ z,b n z ∂•V) u = (∫ z,b n z ∂νPos) - ∫ z,b n z ∂νNeg:=by
  intro n;have K:(∫ᵛ z,b n z ∂•V) = ∑ y∈(b n).range,y•V ((b n) ⁻¹' {y}):=by
   have w:(b n:gf->eC) = fun z=>∑ y∈(b n).range,((b n) ⁻¹' {y}).indicator (fun _=>y) z:=by
    ext z; symm;rw[jR (b n z)]
    · simp
    · intro y _ h6; exact ho (fun h=>h6 h.symm) _
    · intro h; exact absurd ((b n).mem_range_self z) h
   conv_lhs=>rw[w]
   have T:∀s:Finset eC, (∫ᵛ z,∑ y∈s,((b n) ⁻¹' {y}).indicator (fun _=>y) z ∂•V) =
     ∑ y∈s,y•V ((b n) ⁻¹' {y}):=by
    intro s;induction s using kw with
    | empty=>simp
    | @insert y s hy ih =>
     simp_rw[lE hy];have Q:fb (((b n) ⁻¹' {y}).indicator (fun _=>y)) V.variation :=
      (f7 y).indicator ((b n).measurableSet_preimage {y})
     have O:fb (fun z=>∑ r∈s, ((b n) ⁻¹' {r}).indicator (fun _=>r) z) V.variation := mC s fun r _ =>
       (f7 r).indicator ((b n).measurableSet_preimage {r})
     change (∫ᵛ z,(((b n) ⁻¹' {y}).indicator (fun _=>y) +
      fun z=>∑ r∈s,((b n) ⁻¹' {r}).indicator (fun _=>r) z) z ∂•V) = _
     rw[V.integral_add Q O,ih];congr 1;have h7:fd ((b n) ⁻¹' {y}):=(b n).measurableSet_preimage {y}
     rw[VectorMeasure.integral_eq_setToFun, setToFun_indicator_const _ h7 (jo V.variation _)]
     simp only[VectorMeasure.transpose]; rfl
   exact T (b n).range
  change (∫ᵛ z,b n z ∂•V) u = _;rw[K,sum_apply];have X:∀(ν:fI gf),[IsFiniteMeasure ν] ->
   ∫ z,b n z ∂ν=∑ y∈(b n).range,ν.real ((b n) ⁻¹' {y})*y:=fun ν _=>by
   have W:fb (b n) ν := (f7 C).mono' (b n).aestronglyMeasurable
     (Eventually.of_forall fun z=>by simpa[Real.norm_eq_abs] using e n z)
   rw[<-SimpleFunc.integral_eq_integral (b n) W,SimpleFunc.integral];rfl
  rw[X νPos,X νNeg,<-hT];refine ga rfl fun y _ => ?_
  simp only[ld,gC, hV _ ((b n).measurableSet_preimage {y})];ring
 have J:Tendsto (fun n=>(∫ᵛ z,b n z ∂•V) u) fi (fE ((∫ᵛ z,F z ∂•V) u)):=by
  refine (ev.continuous.tendsto _).comp ?_
  rw[k2];intro ε Z;have p:Tendsto (fun n=>∫ z,‖b n z-F z‖∂V.variation) fi (fE 0):=by
   have:(0:eC)=∫ _:gf,(0:eC)∂V.variation:=by simp
   rw[this];refine gw (fun _=>2*C) (fun n=>((b n).measurable.sub E).norm.aestronglyMeasurable)
    (f7 _)
    (fun n=>eM fun z=>by
     rw[fZ,abs_norm,fZ];linarith[(abs_sub (b n z) (F z)).trans (kh (e n z) (R z))])
    (eM fun z=>by simpa using ((o z).sub_const (F z)).norm)
  obtain⟨N,hN⟩:=eventually_atTop.mp (p.eventually (k9 Z));refine⟨N,fun n hn => ?_⟩
  replace hn:=hN n hn
  rw[jg];have Q:fb (b n) V.variation := (f7 C).mono' (b n).aestronglyMeasurable
    (Eventually.of_forall fun z=>by simpa[Real.norm_eq_abs] using e n z)
  have O:fb F V.variation := (f7 C).mono' E.aestronglyMeasurable
    (Eventually.of_forall fun z=>by simpa[Real.norm_eq_abs] using R z)
  change ‖(∫ᵛ z,b n z ∂•V) - ∫ᵛ z,F z ∂•V‖<ε;rw[<-V.integral_sub Q O]
  have h0:‖∫ᵛ z,(b n-F) z ∂•V‖<=∫ z,‖b n z-F z‖∂V.variation :=
   (V.norm_integral_le_integral_norm (B:=lM eC eC) (f:=fun z=>b n z-F z)).trans (gu (iq fun _=>gG _)
     lV)
  exact gI h0 hn
 have U:Tendsto (fun n=>(∫ z,b n z ∂νPos) - ∫ z,b n z ∂νNeg) fi
  (fE ((∫ z,F z ∂νPos) - ∫ z,F z ∂νNeg)):=by
  have Y:∀ ν:fI gf,[IsFiniteMeasure ν] ->
   Tendsto (fun n=>∫ z,b n z ∂ν) fi (fE (∫ z,F z ∂ν)):=fun ν _ =>
   gw (fun _=>C) (fun n=>(b n).aestronglyMeasurable) (f7 C)
    (fun n=>Eventually.of_forall fun z=>by simpa[Real.norm_eq_abs] using e n z)
    (eM o)
  exact (Y νPos).sub (Y νNeg)
 simp_rw[v] at J;exact ie J U

/-- Universal vector-measure non-representability (Theorem 4a): over ANY real Hilbert space `H`
(in any universe) and ANY continuous linear map `j : H →L[ℝ] L^2(0, 1)` whose range hits a single
nonzero `h ∈ D_0^2[0, 1]`, neither a bounded-variation `H'`-valued Borel vector measure nor a
bounded-semivariation `H'`-valued Borel vector measure can represent `Λ_h` on `FC_b^∞(L^2(0, 1))`
(nor a fortiori on `FC_b^1(L^2(0, 1))`). -/
theorem no_vectorMeasure_representation_general {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {μ : Measure L2Unit} (hμ : IsReflectedBrownianBridgeLaw μ)
    (j : H →L[ℝ] L2Unit) {h : ℝ → ℝ} (hh : IsDirichletDomainC2 h) (hne : ¬ EqOn h 0 (Icc 0 1))
    {u : H} (hju : j u = toL2Unit h) :
    (¬ ∃ V : VectorMeasure L2Unit (StrongDual ℝ H),
      IsFiniteMeasure (VectorMeasure.variation (V := StrongDual ℝ H) V) ∧
      ∀ F : L2Unit → ℝ, IsCylinderFCbSmooth F → ibpfBoundary μ h F = (∫ᵛ z, F z ∂•V) u) ∧
    (¬ ∃ V : VectorMeasure L2Unit (StrongDual ℝ H), HasFiniteSemivariation V ∧
      ∃ νPos νNeg : Measure L2Unit, IsFiniteMeasure νPos ∧ IsFiniteMeasure νNeg ∧
        (∀ B : Set L2Unit, MeasurableSet B → V B u = νPos.real B - νNeg.real B) ∧
        ∀ F : L2Unit → ℝ, IsCylinderFCbSmooth F →
          ibpfBoundary μ h F = (∫ z, F z ∂νPos) - ∫ z, F z ∂νNeg) := by
 have _:=hju;refine⟨?_,?_⟩
 · rintro⟨V,hfin,hrep⟩;let M:eC:=V.variation.real univ*‖u‖+1
   obtain⟨Fpos,_,o,_,e,_,b,_⟩:=ibpfBoundary_two_sided_unbounded hμ hh hne M
   have p:|(∫ᵛ z,Fpos z ∂•V) u|<=V.variation.real univ*‖u‖:=by
    calc |(∫ᵛ z,Fpos z ∂•V) u|
      _ <= ‖∫ᵛ z,Fpos z ∂•V‖*‖u‖ :=
         (fZ ((∫ᵛ z,Fpos z ∂•V) u)).symm.trans_le
          (lj (∫ᵛ z,Fpos z ∂•V) u)
      _<=(1*V.variation.real univ)*‖u‖:=by
         refine f4 ?_ (gG u)
         have n:∀ᵐ z∂V.variation,‖Fpos z‖<=(1:eC):=eM fun z=>by rw[fZ,f6 (e z).1]; exact (e z).2
         exact (V.norm_integral_le_of_norm_le_const
          (B:=lM eC eC) n).trans
          (by rw[iH,iH]; exact gu gV
               lV)
      _ = V.variation.real univ*‖u‖:=by rw[iH]
   rw[hrep Fpos o] at b;have hgt':M < |(∫ᵛ z,Fpos z ∂•V) u|:=gj b (jX _);dsimp only[M] at hgt'
   linarith
 · rintro⟨_,_,νPos,νNeg,hP,hN,_,hrep⟩
   exact hne ((hasSignedMeasureRep_iff_eqOn_zero hμ hh).mp ⟨νPos,νNeg,hP,hN,hrep⟩)
private lemma bH : ∃h:eC->eC,kM h/\gs h/\h (1/2)=1 /\ ¬EqOn h 0 (eE):=by
 let h:eC->eC:=fun x=>j2 (4*(x-1/2))
 have o:fl (⊤:ℕ∞) h := bm.comp (iX.mul (mK.sub iX));have b:fU h⊆Icc (1/4) (3/4):=by
  refine closure_minimal (fun x p => ?_) isClosed_Icc
  rw[Function.mem_support] at p;by_contra hnot
  apply p
  refine aT ?_
  rw[nP,nL,nU,nU] at hnot;rcases hnot with h1 | h2
  · rw[kC (by linarith)]; linarith
  · rw[gF (by linarith)]; linarith
 have w:fs h := CompactIccSpace.isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) b
 have v:h 0=0:=aT (by norm_num);have q:h 1=0:=aT (by norm_num);have n:h (1/2)=1:=by simp[h,eb]
 refine⟨h,⟨o,w,b.trans fun x p=>⟨by linarith[p.1],by linarith[p.2]⟩⟩,
                                     ⟨o.of_le (jA oj),v,q⟩,n,fun e => ?_⟩
 have:h (1/2)=0:=e ⟨by norm_num,by norm_num⟩;linarith

/-- Main Refutation of the Grothaus-Renner Open Problem (`arXiv:2606.11951`, Abstract and
Section 1; Theorem 4b): the reflected Brownian bridge law `μ^{|β|}` on `(L^2(0, 1), B(L^2(0, 1)))`
(which exists uniquely by `reflectedBrownianBridgeLaw_exists_unique`) admits NO bounded-variation
`H'`-valued Borel vector-measure representation of its integration-by-parts boundary functional for
any densely embedded real Hilbert space `H ⊂ L^2(0, 1)` containing `C_c^∞(0, 1)`. -/
theorem arxiv_2606_11951_refutation :
    (∃! μ : Measure L2Unit, IsReflectedBrownianBridgeLaw μ) ∧
    (∀ μ : Measure L2Unit, IsReflectedBrownianBridgeLaw μ → ¬ HasBVVectorMeasureRep μ) ∧
    ¬ ∃ μ : Measure L2Unit, IsReflectedBrownianBridgeLaw μ ∧ HasBVVectorMeasureRep μ := by
 have e:∀ μ:fI gf,jD μ->¬HasBVVectorMeasureRep μ:=by
  intro μ hμ ⟨H,instN,instI,instC,j,V,_,_,hrange,hfin,hrep⟩;let _:NormedAddCommGroup H:=instN
  let _:InnerProductSpace eC H:=instI;let _:CompleteSpace H:=instC;obtain⟨h,o,q,_,p⟩:=bH
  obtain⟨u,n⟩:=hrange h o;exact (no_vectorMeasure_representation_general hμ j q p n).1
   ⟨V,hfin,fun F hFs=>hrep h u o n F (zZ hFs)⟩
 exact⟨reflectedBrownianBridgeLaw_exists_unique,e,fun⟨μ,hμ,hrep⟩=>e μ hμ hrep⟩

end Arxiv260611951

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2606_11951.main) := by
  intro hmain
  obtain ⟨⟨μ, hμ, _⟩, hnot⟩ := Arxiv260611951.arxiv_2606_11951_refutation
  have hμ' : OMA.S_arxiv_2606_11951.IsReflectedBrownianBridgeLaw μ := by
    rcases hμ with ⟨Ω, mΩ, P, B, ⟨h1, h2, h3, h4⟩, h5⟩
    exact ⟨Ω, mΩ, P, B, ⟨h1, h2, h3, fun m t c ht => h4 m c t ht⟩, h5⟩
  rcases hmain μ hμ' with ⟨H, iN, iI, iC, j, V, hj1, hj2, hj3, hVf, hrep⟩
  exact hnot.1 μ hμ ⟨H, iN, iI, iC, j, V, hj1, hj2, hj3, hVf,
    fun h u hh hu F ⟨k, g, ℓ, hg, hF⟩ => hrep h u hh hu F ⟨k, ℓ, g, hg, hF⟩⟩
