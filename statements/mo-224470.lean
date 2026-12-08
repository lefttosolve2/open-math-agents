import Mathlib

/-!
# Regularity on Neumann problem on polygonal domain

Source: https://mathoverflow.net/questions/224470
Credit: @SirMacke

The source: let `Ω` be a cube in `ℝⁿ` and consider solving `-Δu + u = f` in `Ω` with `∂_ν u = 0`
on `∂Ω`. Suppose `f ∈ Lᵖ(Ω)` with `1 < p < ∞`. Does one have `u ∈ W^{2,p}(Ω)` along with the
desired estimate (`‖u‖_{W^{2,p}(Ω)} ≤ C ‖f‖_{Lᵖ(Ω)}`, `C` independent of `f`)?

Formalization choices:
* `ℝⁿ` is `Fin n → ℝ` with Lebesgue measure; the cube is `∏ i, (a i, a i + L)` with `L > 0`.
* `W^{2,p}(Ω)` is defined through weak derivatives: `u ∈ Lᵖ(Ω)` has weak first derivatives
  `g i ∈ Lᵖ(Ω)` and these have weak derivatives `h i j ∈ Lᵖ(Ω)` (tested against smooth
  functions compactly supported in `Ω`). Its norm is the sum of the `Lᵖ` norms of `u`, all `g i`
  and all `h i j` (equivalent to the usual one).
* Test functions are `C^∞` (`ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)`).
* The Neumann problem is taken in its standard weak form: for every smooth `φ` on `ℝⁿ`
  (no condition at `∂Ω`), `∫_Ω (∇u · ∇φ + u φ) = ∫_Ω f φ`. For `u ∈ W^{2,p}(Ω)` this is equivalent
  to `-Δu + u = f` a.e. in `Ω` together with `∂_ν u = 0` on `∂Ω` in the trace sense.
* "u ∈ W^{2,p} with the estimate" is stated as: there is a constant `C` such that every
  `f ∈ Lᵖ(Ω)` admits a solution `u ∈ W^{2,p}(Ω)` of the Neumann problem with
  `‖u‖_{W^{2,p}} ≤ C ‖f‖_{Lᵖ}`.
* The secondary question in the source (Hölder `f`, `C^{2,α}` regularity) is not included.
-/

namespace OMA.S_mo_224470

open MeasureTheory
open scoped ENNReal NNReal

/-- The open cube `∏ i, (a i, a i + L)` in `ℝⁿ`. -/
def cube (n : ℕ) (a : Fin n → ℝ) (L : ℝ) : Set (Fin n → ℝ) :=
  Set.univ.pi fun i => Set.Ioo (a i) (a i + L)

/-- `g` is the weak `i`-th partial derivative of `u` on the open set `Ω`. -/
def IsWeakPartialDeriv {n : ℕ} (Ω : Set (Fin n → ℝ)) (u g : (Fin n → ℝ) → ℝ) (i : Fin n) :
    Prop :=
  ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
    tsupport φ ⊆ Ω →
    ∫ x in Ω, u x * fderiv ℝ φ x (Pi.single i 1) = -∫ x in Ω, g x * φ x

theorem main :
    ∀ (n : ℕ) (a : Fin n → ℝ) (L : ℝ), 0 < L →
    ∀ (p : ℝ≥0∞), 1 < p → p < ∞ →
    ∃ C : ℝ≥0, ∀ f : (Fin n → ℝ) → ℝ, MemLp f p (volume.restrict (cube n a L)) →
      ∃ (u : (Fin n → ℝ) → ℝ) (g : Fin n → (Fin n → ℝ) → ℝ)
        (h : Fin n → Fin n → (Fin n → ℝ) → ℝ),
        -- `u ∈ W^{2,p}(Ω)`
        MemLp u p (volume.restrict (cube n a L)) ∧
        (∀ i, MemLp (g i) p (volume.restrict (cube n a L)) ∧
          IsWeakPartialDeriv (cube n a L) u (g i) i) ∧
        (∀ i j, MemLp (h i j) p (volume.restrict (cube n a L)) ∧
          IsWeakPartialDeriv (cube n a L) (g i) (h i j) j) ∧
        -- `u` solves `-Δu + u = f` in `Ω`, `∂_ν u = 0` on `∂Ω` (weak form)
        (∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ →
          ∫ x in cube n a L, ((∑ i, g i x * fderiv ℝ φ x (Pi.single i 1)) + u x * φ x) =
            ∫ x in cube n a L, f x * φ x) ∧
        -- the estimate `‖u‖_{W^{2,p}} ≤ C ‖f‖_{Lᵖ}`
        eLpNorm u p (volume.restrict (cube n a L)) +
            ∑ i, eLpNorm (g i) p (volume.restrict (cube n a L)) +
            ∑ i, ∑ j, eLpNorm (h i j) p (volume.restrict (cube n a L)) ≤
          C * eLpNorm f p (volume.restrict (cube n a L)) := by
  sorry

end OMA.S_mo_224470
