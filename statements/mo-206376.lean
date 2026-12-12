import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Hausdorff
/-!
# Sobolev trace theorem

Source: https://mathoverflow.net/questions/206376

Let `Q := Ω × (0, T) ⊂ ℝ^{n+1}`, where `Ω ⊂ ℝ^n` is a bounded domain with smooth boundary and
outer unit normal `ν`, and let `D ⊂ Q` be a subdomain with smooth boundary `∂D`. Suppose `ω ⊂ Ω`
is a subdomain and `Γ ⊂ ∂Ω` is a subboundary such that `ω × {0} ⊆ ∂D` and
`Γ × (ε, T - ε) ⊆ ∂D` for `ε ∈ (0, T)` (with `ε < T - ε` so the time interval is nonempty).
Given `g₀ ∈ H^{3/2, 1}(Γ × (ε, T - ε))`, `g₁ ∈ H^{1/2, 1}(Γ × (ε, T - ε))`, and `u₀ ∈ L^2(ω)`,
the question asks whether `(g₀, g₁, u₀)` always extend to a function `u ∈ H^{2, 1}(D)` satisfying
`u|_{ω × {0}} = u₀`, `u|_{Γ × (ε, T - ε)} = g₀`, and `∂_ν u|_{Γ × (ε, T - ε)} = g₁` together with
a uniform estimate
`‖u‖_{H^{2, 1}(D)} ≤ C ‖g₀‖_{H^{3/2, 1}} + C ‖g₁‖_{H^{1/2, 1}} + C ‖u₀‖_{L^2(ω)}`.
-/

namespace OMA.S_mo_206376

open MeasureTheory Set

/-- Euclidean space `ℝ^n`. -/
abbrev Space (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- Space-time `ℝ^n × ℝ` with spatial coordinate `p.1` and time coordinate `p.2`. -/
abbrev SpaceTime (n : ℕ) : Type := Space n × ℝ

/-- A nonempty connected open subset `U` of a real normed space `E` is a domain with smooth
(`C^∞`) boundary if every boundary point `p ∈ frontier U` admits an open neighborhood `V` and a
`C^∞` local defining function `φ : E → ℝ` with `fderiv ℝ φ p ≠ 0`,
`U ∩ V = {z ∈ V | φ z < 0}`, and `frontier U ∩ V = {z ∈ V | φ z = 0}`. -/
def IsSmoothDomain {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (U : Set E) : Prop :=
  IsOpen U ∧ U.Nonempty ∧ IsConnected U ∧
  ∀ p ∈ frontier U, ∃ (V : Set E) (φ : E → ℝ),
    IsOpen V ∧ p ∈ V ∧ ContDiff ℝ (⊤ : ℕ∞) φ ∧ fderiv ℝ φ p ≠ 0 ∧
    U ∩ V = {z ∈ V | φ z < 0} ∧ frontier U ∩ V = {z ∈ V | φ z = 0}

/-- A subset `Γ ⊆ frontier Ω` is a nonempty relatively open subboundary of `∂Ω`. -/
def IsSubboundary {n : ℕ} (Ω Γ : Set (Space n)) : Prop :=
  Γ.Nonempty ∧ ∃ W : Set (Space n), IsOpen W ∧ Γ = frontier Ω ∩ W

/-- `ν` is the outer unit normal vector field of a smooth domain `Ω ⊆ ℝ^n`: at every `p ∈ ∂Ω`,
`‖ν p‖ = 1` and every local defining function `φ` with `Ω ∩ V = {z ∈ V | φ z < 0}` has gradient
pointing in the nonnegative `ν p` direction. -/
def IsOuterUnitNormal {n : ℕ} (Ω : Set (Space n)) (ν : Space n → Space n) : Prop :=
  ∀ p ∈ frontier Ω, ‖ν p‖ = 1 ∧
    ∀ (V : Set (Space n)) (φ : Space n → ℝ),
      IsOpen V → p ∈ V → DifferentiableAt ℝ φ p →
      Ω ∩ V = {z ∈ V | φ z < 0} →
      ∃ c : ℝ, 0 ≤ c ∧ ∀ w : Space n, fderiv ℝ φ p w = c * @inner ℝ (Space n) _ (ν p) w

/-- Spatial partial derivative `∂_{x_i} ψ` of `ψ : ℝ^n × ℝ → ℝ`. -/
noncomputable def partialX {n : ℕ} (i : Fin n) (ψ : SpaceTime n → ℝ) (p : SpaceTime n) : ℝ :=
  fderiv ℝ (fun x : Space n => ψ (x, p.2)) p.1 (EuclideanSpace.single i 1)

/-- Temporal partial derivative `∂_t ψ` of `ψ : ℝ^n × ℝ → ℝ`. -/
noncomputable def partialT {n : ℕ} (ψ : SpaceTime n → ℝ) (p : SpaceTime n) : ℝ :=
  deriv (fun t : ℝ => ψ (p.1, t)) p.2

/-- Surface measure `ℋ^{n-1}|_Γ` on a subboundary `Γ ⊆ ∂Ω` in `ℝ^n`. -/
noncomputable def surfaceMeasure {n : ℕ} (Γ : Set (Space n)) : Measure (Space n) :=
  (Measure.hausdorffMeasure ((n : ℝ) - 1)).restrict Γ

/-- Surface divergence `div_Γ X` of a smooth ambient vector field `X : ℝ^n → ℝ^n` with respect
to unit normal `ν`. -/
noncomputable def surfaceDiv {n : ℕ} (ν : Space n → Space n) (X : Space n → Space n)
    (x : Space n) : ℝ :=
  ∑ i : Fin n,
    (fderiv ℝ (fun y : Space n => (X y).ofLp i) x (EuclideanSpace.single i 1) -
      ((ν x).ofLp i) * fderiv ℝ (fun y : Space n => (X y).ofLp i) x (ν x))

/-- Anisotropic parabolic Sobolev membership data `u ∈ H^{2,1}(D)` on an open domain
`D ⊆ ℝ^n × ℝ`: `u`, its first and second weak spatial derivatives `dx i`, `dxx i j`, and its
first weak time derivative `dt` all belong to `L^2(D)`. -/
structure H21Data {n : ℕ} (D : Set (SpaceTime n)) (u : SpaceTime n → ℝ) where
  dx : Fin n → SpaceTime n → ℝ
  dxx : Fin n → Fin n → SpaceTime n → ℝ
  dt : SpaceTime n → ℝ
  memLp_u : MemLp u 2 (volume.restrict D)
  memLp_dx : ∀ i : Fin n, MemLp (dx i) 2 (volume.restrict D)
  memLp_dxx : ∀ i j : Fin n, MemLp (dxx i j) 2 (volume.restrict D)
  memLp_dt : MemLp dt 2 (volume.restrict D)
  weak_dx : ∀ (i : Fin n) (φ : SpaceTime n → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ D →
    ∫ p in D, u p * partialX i φ p = -∫ p in D, dx i p * φ p
  weak_dxx : ∀ (i j : Fin n) (φ : SpaceTime n → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ D →
    ∫ p in D, u p * partialX i (partialX j φ) p = ∫ p in D, dxx i j p * φ p
  weak_dt : ∀ φ : SpaceTime n → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ D →
    ∫ p in D, u p * partialT φ p = -∫ p in D, dt p * φ p

/-- The `H^{2,1}(D)` norm of `u`. -/
noncomputable def h21Norm {n : ℕ} {D : Set (SpaceTime n)} {u : SpaceTime n → ℝ}
    (hu : H21Data D u) : ℝ :=
  Real.sqrt
    ((∫ p in D, (u p) ^ 2) +
      (∑ i : Fin n, ∫ p in D, (hu.dx i p) ^ 2) +
      (∑ i : Fin n, ∑ j : Fin n, ∫ p in D, (hu.dxx i j p) ^ 2) +
      (∫ p in D, (hu.dt p) ^ 2))

/-- Extended-nonnegative squared intrinsic Sobolev-Slobodeckij `H^{1/2}(Γ)` norm on a
`(n - 1)`-dimensional subboundary `Γ ⊆ ∂Ω` in `ℝ^n`. -/
noncomputable def h12NormSqENN {n : ℕ} (Γ : Set (Space n)) (v : Space n → ℝ) : ENNReal :=
  (∫⁻ x, ENNReal.ofReal ((v x) ^ 2) ∂surfaceMeasure Γ) +
  (∫⁻ x, ∫⁻ y, ENNReal.ofReal ((v x - v y) ^ 2 / ‖x - y‖ ^ n)
    ∂surfaceMeasure Γ ∂surfaceMeasure Γ)

/-- Extended-nonnegative squared `H^{3/2}(Γ)` norm of `v` with weak tangential gradient `dv`. -/
noncomputable def h32NormSqENN {n : ℕ} (Γ : Set (Space n)) (v : Space n → ℝ)
    (dv : Space n → Space n) : ENNReal :=
  (∫⁻ x, ENNReal.ofReal ((v x) ^ 2) ∂surfaceMeasure Γ) +
  ∑ i : Fin n, h12NormSqENN Γ (fun x => (dv x).ofLp i)

/-- Anisotropic boundary Sobolev membership data `g₁ ∈ H^{1/2, 1}(Γ × I) =
L^2(I; H^{1/2}(Γ)) ∩ H^1(I; L^2(Γ))`. -/
structure H121Data {n : ℕ} (Ω Γ : Set (Space n)) (I : Set ℝ) (g₁ : SpaceTime n → ℝ) where
  dt : SpaceTime n → ℝ
  memLp_g : MemLp g₁ 2 ((surfaceMeasure Γ).prod (volume.restrict I))
  memLp_dt : MemLp dt 2 ((surfaceMeasure Γ).prod (volume.restrict I))
  spatial_fin : (∫⁻ t in I, h12NormSqENN Γ (fun x => g₁ (x, t))) < ⊤
  weak_dt : ∀ (φ : Space n → ℝ) (χ : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ∩ frontier Ω ⊆ Γ →
    ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ → tsupport χ ⊆ I →
    ∫ p, g₁ p * φ p.1 * deriv χ p.2 ∂((surfaceMeasure Γ).prod (volume.restrict I)) =
      -∫ p, dt p * φ p.1 * χ p.2 ∂((surfaceMeasure Γ).prod (volume.restrict I))

/-- The `H^{1/2, 1}(Γ × I)` norm of `g₁`. -/
noncomputable def h121Norm {n : ℕ} {Ω Γ : Set (Space n)} {I : Set ℝ} {g₁ : SpaceTime n → ℝ}
    (hg : H121Data Ω Γ I g₁) : ℝ :=
  Real.sqrt
    ((∫⁻ t in I, h12NormSqENN Γ (fun x => g₁ (x, t))).toReal +
      ∫ p, (hg.dt p) ^ 2 ∂((surfaceMeasure Γ).prod (volume.restrict I)))

/-- Anisotropic boundary Sobolev membership data `g₀ ∈ H^{3/2, 1}(Γ × I) =
L^2(I; H^{3/2}(Γ)) ∩ H^1(I; L^2(Γ))`. -/
structure H321Data {n : ℕ} (Ω : Set (Space n)) (ν : Space n → Space n)
    (Γ : Set (Space n)) (I : Set ℝ) (g₀ : SpaceTime n → ℝ) where
  dtan : SpaceTime n → Space n
  dt : SpaceTime n → ℝ
  memLp_g : MemLp g₀ 2 ((surfaceMeasure Γ).prod (volume.restrict I))
  memLp_dtan : ∀ i : Fin n,
    MemLp (fun p => (dtan p).ofLp i) 2 ((surfaceMeasure Γ).prod (volume.restrict I))
  memLp_dt : MemLp dt 2 ((surfaceMeasure Γ).prod (volume.restrict I))
  tangent : ∀ᵐ p ∂((surfaceMeasure Γ).prod (volume.restrict I)),
    @inner ℝ (Space n) _ (dtan p) (ν p.1) = 0
  spatial_fin :
    (∫⁻ t in I, h32NormSqENN Γ (fun x => g₀ (x, t)) (fun x => dtan (x, t))) < ⊤
  weak_dtan : ∀ (X : Space n → Space n) (χ : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) X → HasCompactSupport X → tsupport X ∩ frontier Ω ⊆ Γ →
    (∀ x ∈ Γ, @inner ℝ (Space n) _ (X x) (ν x) = 0) →
    ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ → tsupport χ ⊆ I →
    ∫ p, g₀ p * surfaceDiv ν X p.1 * χ p.2 ∂((surfaceMeasure Γ).prod (volume.restrict I)) =
      -∫ p, @inner ℝ (Space n) _ (dtan p) (X p.1) * χ p.2
        ∂((surfaceMeasure Γ).prod (volume.restrict I))
  weak_dt : ∀ (φ : Space n → ℝ) (χ : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ∩ frontier Ω ⊆ Γ →
    ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ → tsupport χ ⊆ I →
    ∫ p, g₀ p * φ p.1 * deriv χ p.2 ∂((surfaceMeasure Γ).prod (volume.restrict I)) =
      -∫ p, dt p * φ p.1 * χ p.2 ∂((surfaceMeasure Γ).prod (volume.restrict I))

/-- The `H^{3/2, 1}(Γ × I)` norm of `g₀`. -/
noncomputable def h321Norm {n : ℕ} {Ω : Set (Space n)} {ν : Space n → Space n}
    {Γ : Set (Space n)} {I : Set ℝ} {g₀ : SpaceTime n → ℝ}
    (hg : H321Data Ω ν Γ I g₀) : ℝ :=
  Real.sqrt
    ((∫⁻ t in I, h32NormSqENN Γ (fun x => g₀ (x, t)) (fun x => hg.dtan (x, t))).toReal +
      ∫ p, (hg.dt p) ^ 2 ∂((surfaceMeasure Γ).prod (volume.restrict I)))

/-- The `L^2(ω)` norm of `u₀`. -/
noncomputable def l2Norm {n : ℕ} (ω : Set (Space n)) (u₀ : Space n → ℝ) : ℝ :=
  Real.sqrt (∫ x in ω, (u₀ x) ^ 2)

/-- Initial trace `u|_{ω × {0}} = u₀` for `u ∈ H^{2,1}(D)` on `ω × {0} ⊆ ∂D` with
`D ⊆ Ω × (0, T)`, characterized by integration by parts in `t` (outer unit normal `(0, -1)`). -/
def HasInitialTrace {n : ℕ} (D : Set (SpaceTime n)) (ω : Set (Space n))
    (u : SpaceTime n → ℝ) (hu : H21Data D u) (u₀ : Space n → ℝ) : Prop :=
  ∀ ψ : SpaceTime n → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    tsupport ψ ∩ frontier D ⊆ ω ×ˢ ({0} : Set ℝ) →
    ∫ p in D, (u p * partialT ψ p + hu.dt p * ψ p) = -∫ x in ω, u₀ x * ψ (x, 0)

/-- Lateral Dirichlet trace `u|_{Γ × I} = g₀` for `u ∈ H^{2,1}(D)` on `Γ × I ⊆ ∂D`,
characterized by spatial integration by parts (outer unit normal `(ν x, 0)`). -/
def HasLateralTrace {n : ℕ} (D : Set (SpaceTime n)) (ν : Space n → Space n)
    (Γ : Set (Space n)) (I : Set ℝ) (u : SpaceTime n → ℝ) (hu : H21Data D u)
    (g₀ : SpaceTime n → ℝ) : Prop :=
  ∀ (i : Fin n) (ψ : SpaceTime n → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    tsupport ψ ∩ frontier D ⊆ Γ ×ˢ I →
    ∫ p in D, (u p * partialX i ψ p + hu.dx i p * ψ p) =
      ∫ p, g₀ p * ψ p * (ν p.1).ofLp i ∂((surfaceMeasure Γ).prod (volume.restrict I))

/-- Lateral outer normal derivative trace `∂_ν u|_{Γ × I} = g₁` for `u ∈ H^{2,1}(D)` on
`Γ × I ⊆ ∂D`, characterized by Green's first identity in the spatial variables. -/
def HasNormalTrace {n : ℕ} (D : Set (SpaceTime n)) (Γ : Set (Space n)) (I : Set ℝ)
    (u : SpaceTime n → ℝ) (hu : H21Data D u) (g₁ : SpaceTime n → ℝ) : Prop :=
  ∀ ψ : SpaceTime n → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    tsupport ψ ∩ frontier D ⊆ Γ ×ˢ I →
    ∫ p in D, ((∑ i : Fin n, hu.dxx i i p) * ψ p + ∑ i : Fin n, hu.dx i p * partialX i ψ p) =
      ∫ p, g₁ p * ψ p ∂((surfaceMeasure Γ).prod (volume.restrict I))

/-- Can every triple `(g₀, g₁, u₀) ∈ H^{3/2,1}(Γ × (ε, T - ε)) × H^{1/2,1}(Γ × (ε, T - ε)) ×
L^2(ω)` be extended to `u ∈ H^{2,1}(D)` realizing the initial trace `u₀`, lateral trace `g₀`,
and normal derivative trace `g₁` with a uniform linear norm estimate? -/
theorem main :
    ∀ (n : ℕ), 1 ≤ n →
    ∀ (T : ℝ), 0 < T →
    ∀ (Ω : Set (Space n)), IsSmoothDomain Ω → Bornology.IsBounded Ω →
    ∀ (ν : Space n → Space n), IsOuterUnitNormal Ω ν →
    ∀ (D : Set (SpaceTime n)), IsSmoothDomain D → D ⊆ Ω ×ˢ Ioo 0 T →
    ∀ (ω : Set (Space n)), IsOpen ω → ω.Nonempty → IsConnected ω → ω ⊆ Ω →
    ∀ (Γ : Set (Space n)), IsSubboundary Ω Γ →
    ∀ (ε : ℝ), 0 < ε → ε < T - ε →
    ω ×ˢ ({0} : Set ℝ) ⊆ frontier D →
    Γ ×ˢ Ioo ε (T - ε) ⊆ frontier D →
    ∃ C : ℝ, 0 < C ∧
      ∀ (g₀ : SpaceTime n → ℝ) (hg₀ : H321Data Ω ν Γ (Ioo ε (T - ε)) g₀)
        (g₁ : SpaceTime n → ℝ) (hg₁ : H121Data Ω Γ (Ioo ε (T - ε)) g₁)
        (u₀ : Space n → ℝ), MemLp u₀ 2 (volume.restrict ω) →
      ∃ (u : SpaceTime n → ℝ) (hu : H21Data D u),
        HasInitialTrace D ω u hu u₀ ∧
        HasLateralTrace D ν Γ (Ioo ε (T - ε)) u hu g₀ ∧
        HasNormalTrace D Γ (Ioo ε (T - ε)) u hu g₁ ∧
        h21Norm hu ≤
          C * h321Norm hg₀ + C * h121Norm hg₁ + C * l2Norm ω u₀ := by
  sorry

end OMA.S_mo_206376
