import Mathlib

/-!
# A question on groupoids and measurable fields of Hilbert spaces

Source: https://mathoverflow.net/questions/265239

Let `𝒢` be a second-countable locally compact Hausdorff groupoid with unit space `G0`,
source and range maps `s, r : G → G0`, a left Haar system `(lam x)_{x ∈ G0}`, a
quasi-invariant Borel measure `μ` on `G0`, and a Dixmier measurable field of complex
Hilbert spaces `H = (H_x)_{x ∈ G0}` over `G0`. Let `ν = μ.bind lam` be the induced
Borel measure on `G`, satisfying `ν(E) = ∫⁻ x, lam x E ∂μ` for every Borel set `E ⊆ G`.

Let `K` be the pullback measurable field of Hilbert spaces over `G` with fibers
`K_γ = H_{r(γ)}`, and let `L` be the canonical measurable field of Hilbert spaces over
`G0` with fibers `L_x = L²(G^x, lam x, H_x)` (realized as `Lp (H_x) 2 (lam x)` since
`lam x` is supported on `G^x = r ⁻¹' {x}`).

We formalize the affirmative answer to MO 265239 in the standard Renault–Dixmier
second-countable framework: both `K` and `L` satisfy all axioms of a measurable field
of Hilbert spaces, their direct integral Hilbert spaces `∫^⊕_G K_γ dν(γ)` and
`∫^⊕_{G0} L²(G^x, H_x) dμ(x)` exist, and for every pair of direct integral Hilbert space
realizations `(E₁, q₁)` and `(E₂, q₂)` there is a unitary isomorphism `U : E₁ ≃ₗᵢ[ℂ] E₂`
realizing the fiberwise restriction map `[T(f)](x) = f|_{G^x}`.
-/

open MeasureTheory Classical
open scoped InnerProductSpace ENNReal

namespace OMA.S_mo_265239

/-- A topological groupoid with arrow space `G` and unit space `G0`. -/
structure LCHGroupoid (G G0 : Type) [TopologicalSpace G] [TopologicalSpace G0] where
  r : G → G0
  s : G → G0
  unit : G0 → G
  inv : G → G
  mul : (p : {p : G × G // s p.1 = r p.2}) → G
  continuous_r : Continuous r
  continuous_s : Continuous s
  continuous_unit : Continuous unit
  continuous_inv : Continuous inv
  continuous_mul : Continuous mul
  r_unit : ∀ x, r (unit x) = x
  s_unit : ∀ x, s (unit x) = x
  r_inv : ∀ γ, r (inv γ) = s γ
  s_inv : ∀ γ, s (inv γ) = r γ
  inv_inv : ∀ γ, inv (inv γ) = γ
  r_mul : ∀ p, r (mul p) = r p.1.1
  s_mul : ∀ p, s (mul p) = s p.1.2
  mul_unit_right : ∀ γ, mul ⟨(γ, unit (s γ)), (r_unit (s γ)).symm⟩ = γ
  mul_unit_left : ∀ γ, mul ⟨(unit (r γ), γ), s_unit (r γ)⟩ = γ
  mul_inv_right : ∀ γ, mul ⟨(γ, inv γ), (r_inv γ).symm⟩ = unit (r γ)
  mul_inv_left : ∀ γ, mul ⟨(inv γ, γ), s_inv γ⟩ = unit (s γ)
  mul_assoc : ∀ (a b c : G) (hab : s a = r b) (hbc : s b = r c),
    mul ⟨(mul ⟨(a, b), hab⟩, c), (s_mul ⟨(a, b), hab⟩).trans hbc⟩ =
    mul ⟨(a, mul ⟨(b, c), hbc⟩), hab.trans (r_mul ⟨(b, c), hbc⟩).symm⟩

/-- A left Haar system `(lam x)_{x ∈ G0}` for a locally compact Hausdorff groupoid `𝒢`. -/
structure LeftHaarSystem {G G0 : Type} [TopologicalSpace G] [TopologicalSpace G0]
    [MeasurableSpace G] [MeasurableSpace G0]
    (𝒢 : LCHGroupoid G G0) (lam : G0 → Measure G) : Prop where
  finiteOnCompacts : ∀ x : G0, IsFiniteMeasureOnCompacts (lam x)
  support_subset : ∀ x : G0, lam x ((𝒢.r ⁻¹' {x})ᶜ) = 0
  support_open : ∀ (x : G0) (U : Set G),
    IsOpen U → (U ∩ 𝒢.r ⁻¹' {x}).Nonempty → 0 < lam x U
  continuous_integral : ∀ f : G → ℂ, Continuous f → HasCompactSupport f →
    Continuous (fun x : G0 => ∫ γ : G, f γ ∂(lam x))
  left_invariant : ∀ (γ : G) (f : G → ℂ), Continuous f → HasCompactSupport f →
    (∫ η : G, (if h : 𝒢.s γ = 𝒢.r η then f (𝒢.mul ⟨(γ, η), h⟩) else 0)
        ∂(lam (𝒢.s γ))) =
      ∫ η : G, f η ∂(lam (𝒢.r γ))

/-- The Borel measure `ν` on `G` induced by a measure `μ` on `G0` and a Haar system `lam`. -/
noncomputable def inducedMeasure {G G0 : Type} [MeasurableSpace G] [MeasurableSpace G0]
    (lam : G0 → Measure G) (μ : Measure G0) : Measure G :=
  μ.bind lam

/-- A measure `μ` on `G0` is quasi-invariant if the induced measure `ν` is equivalent to
its pushforward under groupoid inversion. -/
def IsQuasiInvariant {G G0 : Type} [TopologicalSpace G] [TopologicalSpace G0]
    [MeasurableSpace G] [MeasurableSpace G0]
    (𝒢 : LCHGroupoid G G0) (lam : G0 → Measure G) (μ : Measure G0) : Prop :=
  inducedMeasure lam μ ≪ (inducedMeasure lam μ).map 𝒢.inv ∧
    (inducedMeasure lam μ).map 𝒢.inv ≪ inducedMeasure lam μ

/-- Dixmier's axioms for a measurable field of complex Hilbert spaces over `(X, mX)`. -/
def IsMeasurableField {X : Type} [MeasurableSpace X]
    (fiber : X → Type)
    [∀ x, NormedAddCommGroup (fiber x)]
    [∀ x, InnerProductSpace ℂ (fiber x)]
    [∀ x, CompleteSpace (fiber x)]
    (isMeas : (∀ x, fiber x) → Prop) : Prop :=
  isMeas (fun _ => 0) ∧
  (∀ ξ η, isMeas ξ → isMeas η → isMeas (fun x => ξ x + η x)) ∧
  (∀ (c : ℂ) ξ, isMeas ξ → isMeas (fun x => c • ξ x)) ∧
  (∀ ξ η, isMeas ξ → isMeas η → Measurable (fun x => ⟪ξ x, η x⟫_ℂ)) ∧
  (∀ ζ, (∀ ξ, isMeas ξ → Measurable (fun x => ⟪ξ x, ζ x⟫_ℂ)) → isMeas ζ) ∧
  ∃ e : ℕ → ∀ x, fiber x,
    (∀ n, isMeas (e n)) ∧
    ∀ x, Dense (Submodule.span ℂ (Set.range (fun n => e n x)) : Set (fiber x))

/-- A bundled Dixmier measurable field of complex Hilbert spaces over `X`. -/
structure MeasurableHilbertField (X : Type) [MeasurableSpace X] where
  fiber : X → Type
  normedAddCommGroup : ∀ x, NormedAddCommGroup (fiber x)
  innerProductSpace : ∀ x, InnerProductSpace ℂ (fiber x)
  completeSpace : ∀ x, CompleteSpace (fiber x)
  isMeasurableSection : (∀ x, fiber x) → Prop
  isMeasurableField :
    @IsMeasurableField X _ fiber normedAddCommGroup innerProductSpace completeSpace
      isMeasurableSection

instance instMeasurableHilbertFieldNormedAddCommGroup {X : Type} [MeasurableSpace X]
    (H : MeasurableHilbertField X) (x : X) : NormedAddCommGroup (H.fiber x) :=
  H.normedAddCommGroup x

instance instMeasurableHilbertFieldInnerProductSpace {X : Type} [MeasurableSpace X]
    (H : MeasurableHilbertField X) (x : X) : InnerProductSpace ℂ (H.fiber x) :=
  H.innerProductSpace x

instance instMeasurableHilbertFieldCompleteSpace {X : Type} [MeasurableSpace X]
    (H : MeasurableHilbertField X) (x : X) : CompleteSpace (H.fiber x) :=
  H.completeSpace x

/-- A section `ξ` is square-integrable with respect to `(isMeas, μ)`. -/
def IsSquareIntegrable {X : Type} [MeasurableSpace X]
    (fiber : X → Type) [∀ x, NormedAddCommGroup (fiber x)]
    (isMeas : (∀ x, fiber x) → Prop) (μ : Measure X)
    (ξ : ∀ x, fiber x) : Prop :=
  isMeas ξ ∧ ∫⁻ x, ENNReal.ofReal (‖ξ x‖ ^ 2) ∂μ < ⊤

/-- Characterization of a direct integral Hilbert space `(E, q)` of `(fiber, isMeas, μ)`. -/
def IsDirectIntegral {X : Type} [MeasurableSpace X]
    (fiber : X → Type)
    [∀ x, NormedAddCommGroup (fiber x)]
    [∀ x, InnerProductSpace ℂ (fiber x)]
    [∀ x, CompleteSpace (fiber x)]
    (isMeas : (∀ x, fiber x) → Prop) (μ : Measure X)
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (q : (∀ x, fiber x) → E) : Prop :=
  (∀ v : E, ∃ ξ, IsSquareIntegrable fiber isMeas μ ξ ∧ q ξ = v) ∧
  (∀ ξ η, IsSquareIntegrable fiber isMeas μ ξ → IsSquareIntegrable fiber isMeas μ η →
    q (fun x => ξ x + η x) = q ξ + q η) ∧
  (∀ (c : ℂ) ξ, IsSquareIntegrable fiber isMeas μ ξ →
    q (fun x => c • ξ x) = c • q ξ) ∧
  (∀ ξ η, IsSquareIntegrable fiber isMeas μ ξ → IsSquareIntegrable fiber isMeas μ η →
    ⟪q ξ, q η⟫_ℂ = ∫ x, ⟪ξ x, η x⟫_ℂ ∂μ)

/-- Measurable sections of the pullback field `K_γ = H_{r(γ)}` over `G`. -/
def pullbackIsMeas {G G0 : Type} [TopologicalSpace G] [TopologicalSpace G0]
    [MeasurableSpace G] [MeasurableSpace G0]
    (𝒢 : LCHGroupoid G G0) (H : MeasurableHilbertField G0)
    (ζ : ∀ γ : G, H.fiber (𝒢.r γ)) : Prop :=
  ∀ ξ : ∀ x : G0, H.fiber x, H.isMeasurableSection ξ →
    Measurable (fun γ : G => ⟪ξ (𝒢.r γ), ζ γ⟫_ℂ)

/-- Measurable sections of the canonical fiberwise `L²` field `L_x = L²(G^x, lam x, H_x)`
over `G0`. -/
def fiberL2IsMeas {G G0 : Type} [TopologicalSpace G] [TopologicalSpace G0]
    [MeasurableSpace G] [MeasurableSpace G0]
    (lam : G0 → Measure G) (H : MeasurableHilbertField G0)
    (η : ∀ x : G0, Lp (H.fiber x) 2 (lam x)) : Prop :=
  ∀ (f : G → ℂ), Continuous f → HasCompactSupport f →
    ∀ (ξ : ∀ x : G0, H.fiber x), H.isMeasurableSection ξ →
      Measurable (fun x : G0 =>
        ∫ γ : G, starRingEnd ℂ (f γ) * ⟪ξ x, (η x) γ⟫_ℂ ∂(lam x))

/-- Restriction of a section `f` of `K_γ = H_{r(γ)}` to the range fiber `G^x = r ⁻¹' {x}`,
extended by `0` outside `G^x` (which has `lam x`-measure zero). -/
noncomputable def fiberRestrict {G G0 : Type} [TopologicalSpace G] [TopologicalSpace G0]
    [MeasurableSpace G0]
    (𝒢 : LCHGroupoid G G0) (H : MeasurableHilbertField G0)
    (f : ∀ γ : G, H.fiber (𝒢.r γ)) (x : G0) (γ : G) : H.fiber x :=
  if h : 𝒢.r γ = x then h ▸ f γ else 0

/-- For every second-countable locally compact Hausdorff groupoid `𝒢` with left Haar system
`lam`, quasi-invariant Borel measure `μ` on `G0`, and Dixmier measurable field of Hilbert
spaces `H` over `G0`, both the pullback field `K_γ = H_{r(γ)}` and the fiberwise `L²` field
`L_x = L²(G^x, lam x, H_x)` are measurable fields of Hilbert spaces, their direct integral
Hilbert spaces exist, and every pair of direct integral realizations is unitarily isomorphic
via the fiberwise restriction map `[T(f)](x) = f|_{G^x}`. -/
theorem main :
    ∀ (G G0 : Type)
      [TopologicalSpace G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
      [MeasurableSpace G] [BorelSpace G]
      [TopologicalSpace G0] [T2Space G0] [LocallyCompactSpace G0] [SecondCountableTopology G0]
      [MeasurableSpace G0] [BorelSpace G0]
      (𝒢 : LCHGroupoid G G0)
      (lam : G0 → Measure G) (_ : LeftHaarSystem 𝒢 lam)
      (μ : Measure G0) (_ : IsQuasiInvariant 𝒢 lam μ)
      (H : MeasurableHilbertField G0),
      let ν := inducedMeasure lam μ
      let K : G → Type := fun γ : G => H.fiber (𝒢.r γ)
      let L : G0 → Type := fun x : G0 => Lp (H.fiber x) 2 (lam x)
      IsMeasurableField K (pullbackIsMeas 𝒢 H) ∧
      IsMeasurableField L (fiberL2IsMeas lam H) ∧
      (∃ (E₁ : Type) (_ : NormedAddCommGroup E₁) (_ : InnerProductSpace ℂ E₁)
        (_ : CompleteSpace E₁) (q₁ : (∀ γ : G, K γ) → E₁),
        IsDirectIntegral K (pullbackIsMeas 𝒢 H) ν E₁ q₁) ∧
      (∃ (E₂ : Type) (_ : NormedAddCommGroup E₂) (_ : InnerProductSpace ℂ E₂)
        (_ : CompleteSpace E₂) (q₂ : (∀ x : G0, L x) → E₂),
        IsDirectIntegral L (fiberL2IsMeas lam H) μ E₂ q₂) ∧
      (∀ (E₁ E₂ : Type)
        [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
        [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
        (q₁ : (∀ γ : G, K γ) → E₁)
        (q₂ : (∀ x : G0, L x) → E₂),
        IsDirectIntegral K (pullbackIsMeas 𝒢 H) ν E₁ q₁ →
        IsDirectIntegral L (fiberL2IsMeas lam H) μ E₂ q₂ →
        ∃ U : E₁ ≃ₗᵢ[ℂ] E₂,
          ∀ f : ∀ γ : G, K γ,
            IsSquareIntegrable K (pullbackIsMeas 𝒢 H) ν f →
            ∃ g : ∀ x : G0, L x,
              IsSquareIntegrable L (fiberL2IsMeas lam H) μ g ∧
              U (q₁ f) = q₂ g ∧
              ∀ᵐ x ∂μ, ∀ᵐ γ ∂(lam x), (g x) γ = fiberRestrict 𝒢 H f x γ) := by
  sorry

end OMA.S_mo_265239
