import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Realise a deformation of a complex singular zero-dimensional complete intersection as real

Source: https://mathoverflow.net/questions/487738

Let `(X, 0)` be the germ of a singular zero-dimensional complete intersection (zero-dimensional
ICIS) in `(ℂ^n, 0)`. Does there always exist a biholomorphically isomorphic zero-dimensional ICIS
`(X̄, 0)` with real equations that admits a real smooth deformation whose nearby fiber points are
all real?
-/

namespace OMA.S_mo_487738

/-- Coordinatewise complex conjugation on `ℂ^n`. -/
def conjVec {n : ℕ} (z : Fin n → ℂ) : Fin n → ℂ :=
  fun i => starRingEnd ℂ (z i)

/-- A vector `z ∈ ℂ^n` is real if every coordinate has zero imaginary part. -/
def IsRealVec {n : ℕ} (z : Fin n → ℂ) : Prop :=
  ∀ i, (z i).im = 0

/-- The `ℂ`-subalgebra of functions `ℂ^n → ℂ` that are complex-analytic at `0`. -/
def HoloAtOrigin (n : ℕ) : Subalgebra ℂ ((Fin n → ℂ) → ℂ) where
  carrier := {φ | AnalyticAt ℂ φ 0}
  mul_mem' := AnalyticAt.mul
  one_mem' := analyticAt_const
  add_mem' := AnalyticAt.add
  zero_mem' := analyticAt_const
  algebraMap_mem' _ := analyticAt_const

/-- The ideal in `HoloAtOrigin n` of functions vanishing on a neighborhood of `0 ∈ ℂ^n`, so that
`HoloAtOrigin n ⧸ vanishNearOrigin n` is the convergent germ ring `𝒪_{ℂ^n, 0}`. -/
def vanishNearOrigin (n : ℕ) : Ideal (HoloAtOrigin n) where
  carrier := {φ | (φ.1 : (Fin n → ℂ) → ℂ) =ᶠ[nhds 0] 0}
  add_mem' hφ hψ := (hφ.add hψ).trans (Filter.Eventually.of_forall fun _ => add_zero 0)
  zero_mem' := Filter.EventuallyEq.rfl
  smul_mem' c {_} hφ := (Filter.EventuallyEq.rfl.mul hφ).trans
    (Filter.Eventually.of_forall fun z => mul_zero (c.1 z))

/-- The `i`-th component of an analytic map `f : ℂ^n → ℂ^n` as an element of `HoloAtOrigin n`. -/
def componentHolo {n : ℕ} (f : (Fin n → ℂ) → (Fin n → ℂ))
    (hf : ∀ i, AnalyticAt ℂ (fun z => f z i) 0) (i : Fin n) : HoloAtOrigin n :=
  ⟨fun z => f z i, hf i⟩

/-- The defining ideal of the germ `(V(f), 0)` in `HoloAtOrigin n`, consisting of analytic
functions equal near `0` to a `𝒪_{ℂ^n, 0}`-linear combination of the components `f_1, …, f_n`. -/
def icisIdeal {n : ℕ} (f : (Fin n → ℂ) → (Fin n → ℂ))
    (hf : ∀ i, AnalyticAt ℂ (fun z => f z i) 0) : Ideal (HoloAtOrigin n) :=
  vanishNearOrigin n ⊔ Ideal.span (Set.range (componentHolo f hf))

/-- The local analytic `ℂ`-algebra `𝒪_{X, 0} ≅ 𝒪_{ℂ^n, 0} / (f_1, …, f_n)` of `(V(f), 0)`. -/
abbrev LocalAlgebra {n : ℕ} (f : (Fin n → ℂ) → (Fin n → ℂ))
    (hf : ∀ i, AnalyticAt ℂ (fun z => f z i) 0) : Type :=
  HoloAtOrigin n ⧸ icisIdeal f hf

/-- `f : (ℂ^n, 0) → (ℂ^n, 0)` (with `n ≥ 1` and componentwise analyticity `hf`) defines a singular
zero-dimensional complete intersection germ `(V(f), 0)`: `f(0) = 0`, `0` is an isolated zero of
`f`, the Jacobian `Df(0)` is not invertible, and `𝒪_{V(f), 0}` has finite `ℂ`-dimension at least
`2`. -/
def IsSingularZeroDimICIS {n : ℕ} (f : (Fin n → ℂ) → (Fin n → ℂ))
    (hf : ∀ i, AnalyticAt ℂ (fun z => f z i) 0) : Prop :=
  1 ≤ n ∧
    f 0 = 0 ∧
    (∃ U ∈ nhds (0 : Fin n → ℂ), ∀ z ∈ U, f z = 0 → z = 0) ∧
    ¬ Function.Bijective (fderiv ℂ f 0) ∧
    Module.Finite ℂ (LocalAlgebra f hf) ∧
    2 ≤ Module.finrank ℂ (LocalAlgebra f hf)

/-- Two zero-dimensional complete intersection germs `(V(f), 0)` and `(V(g), 0)` are isomorphic
(biholomorphic as complex analytic space germs) if their local analytic `ℂ`-algebras are
isomorphic. -/
def IsIsomorphicICIS {n m : ℕ}
    (f : (Fin n → ℂ) → (Fin n → ℂ)) (hf : ∀ i, AnalyticAt ℂ (fun z => f z i) 0)
    (g : (Fin m → ℂ) → (Fin m → ℂ)) (hg : ∀ j, AnalyticAt ℂ (fun w => g w j) 0) : Prop :=
  Nonempty (LocalAlgebra f hf ≃ₐ[ℂ] LocalAlgebra g hg)

/-- A map-germ `g : (ℂ^m, 0) → (ℂ^m, 0)` has real equations if it commutes with complex
conjugation on a neighborhood of `0` (equivalently, its Taylor series at `0` have real
coefficients). -/
def HasRealEquations {m : ℕ} (g : (Fin m → ℂ) → (Fin m → ℂ)) : Prop :=
  ∀ᶠ w in nhds (0 : Fin m → ℂ), g (conjVec w) = conjVec (g w)

/-- A real zero-dimensional ICIS germ `(V(g), 0)` of multiplicity `μ = dim_ℂ 𝒪_{V(g), 0}` admits a
real smooth deformation whose points are all real: there exist `k ≥ 1` and a holomorphic unfolding
`G : (ℂ^m × ℂ^k, (0, 0)) → (ℂ^m, 0)` with real equations and `G(·, 0) = g` near `0`, together with
a Milnor neighborhood `U₀` of `0`, such that every neighborhood `U ⊆ U₀` of `0` and neighborhood
`T` of `0 ∈ ℂ^k` admit a real parameter `t ∈ T` whose fiber in `U` consists of `μ` smooth real
points. -/
def HasAllRealSmoothDeformation {m : ℕ} (g : (Fin m → ℂ) → (Fin m → ℂ))
    (hg : ∀ j, AnalyticAt ℂ (fun w => g w j) 0) : Prop :=
  ∃ (k : ℕ) (G : (Fin m → ℂ) × (Fin k → ℂ) → (Fin m → ℂ)),
    1 ≤ k ∧
    (∀ j, AnalyticAt ℂ (fun p => G p j) (0, 0)) ∧
    (∀ᶠ p in nhds ((0 : Fin m → ℂ), (0 : Fin k → ℂ)),
      G (conjVec p.1, conjVec p.2) = conjVec (G p)) ∧
    (∀ᶠ w in nhds (0 : Fin m → ℂ), G (w, 0) = g w) ∧
    ∃ U₀ ∈ nhds (0 : Fin m → ℂ),
      ∀ U ∈ nhds (0 : Fin m → ℂ), U ⊆ U₀ →
        ∀ T ∈ nhds (0 : Fin k → ℂ),
          ∃ t ∈ T, IsRealVec t ∧
            (∀ w ∈ U, G (w, t) = 0 →
              IsRealVec w ∧ Function.Bijective (fderiv ℂ (fun z => G (z, t)) w)) ∧
            Set.ncard {w ∈ U | G (w, t) = 0} = Module.finrank ℂ (LocalAlgebra g hg)

/-- Does every singular zero-dimensional complete intersection germ in `(ℂ^n, 0)` admit an
isomorphic (biholomorphic) singular zero-dimensional complete intersection germ with real
equations that has a real smooth deformation whose nearby fiber points are all real? -/
theorem main :
    ∀ (n : ℕ) (f : (Fin n → ℂ) → (Fin n → ℂ)) (hf : ∀ i, AnalyticAt ℂ (fun z => f z i) 0),
      IsSingularZeroDimICIS f hf →
      ∃ (m : ℕ) (g : (Fin m → ℂ) → (Fin m → ℂ)) (hg : ∀ j, AnalyticAt ℂ (fun w => g w j) 0),
        IsSingularZeroDimICIS g hg ∧
        IsIsomorphicICIS f hf g hg ∧
        HasRealEquations g ∧
        HasAllRealSmoothDeformation g hg := by
  sorry

end OMA.S_mo_487738
