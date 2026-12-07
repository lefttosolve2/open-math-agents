import Mathlib

/-!
# Series representation for unbounded perturbations of semigroup generators

Source: https://mathoverflow.net/questions/144878

Let `A` generate an analytic `C₀`-semigroup `(e^{t A})_{t ≥ 0}` on a complex Banach space `X` and
let `B : D(A) → X` be a relatively compact perturbation, i.e., compact from `D(A)` equipped with
the graph norm to `X`, so that `A + B` also generates an analytic `C₀`-semigroup `(e^{t(A+B)})` on
`X`. Since `e^{r A}` maps `X` into `D(A)` for all `r > 0`, the operators `S_k(s) B e^{(t - s) A}`
are bounded linear operators on `X` for all `0 ≤ s < t`. The question asks whether the
Dyson-Phillips series representation
`e^{t(A + B)} = ∑_{k = 0}^∞ S_k(t)` (`t ≥ 0`), with `S_0(t) = e^{t A}` and
`S_{k + 1}(t) = ∫_0^t S_k(s) B e^{(t - s) A} ds` (integrals converging in the strong sense),
prevails for all relatively compact perturbations `B`.
-/

namespace OMA.S_mo_144878

universe u

/-- The open complex sector `{ z ∈ ℂ | z ≠ 0 ∧ |arg z| < θ }` around the positive real axis. -/
def OpenSector (θ : ℝ) : Set ℂ :=
  { z : ℂ | z ≠ 0 ∧ |z.arg| < θ }

/-- A strongly continuous one-parameter semigroup (`C₀`-semigroup) of bounded linear operators on
a complex normed space `X`. -/
structure IsC0Semigroup {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : ℝ → (X →L[ℂ] X)) : Prop where
  map_zero : T 0 = ContinuousLinearMap.id ℂ X
  map_add : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → T (s + t) = (T s).comp (T t)
  strongly_continuous : ∀ x : X, ContinuousOn (fun t : ℝ => T t x) (Set.Ici 0)

/-- An analytic (holomorphic) `C₀`-semigroup on `X`: a `C₀`-semigroup admitting a holomorphic
semigroup extension on an open sector `OpenSector θ` (`0 < θ ≤ π / 2`) that is strongly continuous
at `0` on every strictly smaller subsector `OpenSector θ'` (`0 < θ' < θ`). -/
structure IsAnalyticC0Semigroup {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : ℝ → (X →L[ℂ] X)) : Prop where
  c0 : IsC0Semigroup T
  analytic_ext :
    ∃ (θ : ℝ) (Tℂ : ℂ → (X →L[ℂ] X)),
      θ ∈ Set.Ioc 0 (Real.pi / 2) ∧
      (∀ t : ℝ, 0 < t → Tℂ (t : ℂ) = T t) ∧
      (∀ z w : ℂ, z ∈ OpenSector θ → w ∈ OpenSector θ →
        Tℂ (z + w) = (Tℂ z).comp (Tℂ w)) ∧
      DifferentiableOn ℂ Tℂ (OpenSector θ) ∧
      ∀ θ' : ℝ, θ' ∈ Set.Ioo 0 θ → ∀ x : X,
        Filter.Tendsto (fun z : ℂ => Tℂ z x) (nhdsWithin 0 (OpenSector θ')) (nhds x)

/-- `(A, D)` is the infinitesimal generator of the `C₀`-semigroup `T` on `X`. -/
structure IsInfinitesimalGenerator {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : ℝ → (X →L[ℂ] X)) (D : Submodule ℂ X) (A : D →ₗ[ℂ] X) : Prop where
  c0 : IsC0Semigroup T
  mem_domain : ∀ x : X, x ∈ D ↔
    ∃ y : X, Filter.Tendsto (fun h : ℝ => h⁻¹ • (T h x - x))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds y)
  apply_eq : ∀ x : D,
    Filter.Tendsto (fun h : ℝ => h⁻¹ • (T h x.1 - x.1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (A x))

/-- `B : D(A) → X` is relatively compact with respect to `A` (`A`-compact), i.e., `B` is compact
as a linear operator from `D(A)` equipped with the graph norm `‖x‖ + ‖A x‖` to `X`. -/
def IsRelativelyCompact {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {D : Submodule ℂ X} (A B : D →ₗ[ℂ] X) : Prop :=
  ∀ E : Set D, (∃ C : ℝ, ∀ x ∈ E, ‖x.1‖ + ‖A x‖ ≤ C) → IsCompact (closure (B '' E))

/-- Convergence of `∫_0^t f(s) x ds = L x` in the strong sense on `[0, t)`: for every `x : X`,
`s ↦ f s x` is Bochner integrable on `[0, r]` for all `0 ≤ r < t`, and the integrals over `[0, r]`
converge in norm to `L x` as `r → t⁻`. -/
def HasStrongIntegralIco {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (f : ℝ → X → X) (t : ℝ) (L : X →L[ℂ] X) : Prop :=
  ∀ x : X,
    (∀ r : ℝ, r ∈ Set.Ico 0 t →
      MeasureTheory.IntegrableOn (fun s : ℝ => f s x) (Set.Icc 0 r) MeasureTheory.volume) ∧
    Filter.Tendsto
      (fun r : ℝ => ∫ s in Set.Icc 0 r, f s x)
      (nhdsWithin t (Set.Iio t))
      (nhds (L x))

/-- Recursive specification of the Dyson-Phillips operator sequence `(S_k(t))_{k ≥ 0, t ≥ 0}` for
`T(t) = e^{t A}` and `B : D(A) → X`: `T(r)` maps `X` into `D(A)` for all `r > 0`, each operator
`S_k(s) B T(t - s)` (`0 ≤ s < t`) is bounded on `X`, `S_0(t) = T(t)` for `t ≥ 0`, `S_{k+1}(0) = 0`,
and `S_{k+1}(t) = ∫_0^t S_k(s) B T(t - s) ds` strongly on `X` for all `k : ℕ` and `t > 0`. -/
structure IsDysonPhillipsSeries {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : ℝ → (X →L[ℂ] X)) (D : Submodule ℂ X) (B : D →ₗ[ℂ] X)
    (S : ℕ → ℝ → (X →L[ℂ] X)) : Prop where
  maps_to_domain : ∀ r : ℝ, 0 < r → ∀ x : X, T r x ∈ D
  integrand_continuous : ∀ (k : ℕ) (t s : ℝ), 0 ≤ s → ∀ hs : s < t,
    Continuous (fun x : X =>
      S k s (B ⟨T (t - s) x, maps_to_domain (t - s) (sub_pos.mpr hs) x⟩))
  zero_term : ∀ t : ℝ, 0 ≤ t → S 0 t = T t
  succ_at_zero : ∀ k : ℕ, S (k + 1) 0 = 0
  succ_step : ∀ (k : ℕ) (t : ℝ), 0 < t →
    HasStrongIntegralIco
      (fun s x =>
        if hs : s < t then
          S k s (B ⟨T (t - s) x, maps_to_domain (t - s) (sub_pos.mpr hs) x⟩)
        else 0)
      t (S (k + 1) t)

/-- If `A` generates an analytic `C₀`-semigroup `T(t) = e^{t A}` on a complex Banach space `X`,
`B : D(A) → X` is relatively compact with respect to `A`, and `U(t) = e^{t(A + B)}` is the
(analytic) `C₀`-semigroup generated by `A + B`, does the Dyson-Phillips series representation
`e^{t(A + B)} = ∑_{k = 0}^∞ S_k(t)` (`t ≥ 0`) hold with `S_0(t) = e^{t A}` and
`S_{k + 1}(t) = ∫_0^t S_k(s) B e^{(t - s) A} ds` converging in the strong sense? -/
theorem main :
    ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
      (T : ℝ → (X →L[ℂ] X)) (D : Submodule ℂ X) (A B : D →ₗ[ℂ] X)
      (U : ℝ → (X →L[ℂ] X)),
      IsAnalyticC0Semigroup T →
      IsInfinitesimalGenerator T D A →
      IsRelativelyCompact A B →
      IsInfinitesimalGenerator U D (A + B) →
      ∃ S : ℕ → ℝ → (X →L[ℂ] X),
        IsDysonPhillipsSeries T D B S ∧
        ∀ (t : ℝ), 0 ≤ t → ∀ x : X, HasSum (fun k : ℕ => S k t x) (U t x) := by
  sorry

end OMA.S_mo_144878
