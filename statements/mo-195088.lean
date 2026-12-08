import Mathlib

/-!
# Density of restrictions of $p$-harmonic functions on a hypersurface

Source: https://mathoverflow.net/questions/195088
Credit: @SirMacke

Let `ω, Ω ⊆ ℝⁿ`, `n ≥ 2`, be bounded smooth domains with `closure ω ⊆ Ω`, and `1 < p < ∞`.
Let `B = W^{1,p}(ω) / W^{1,p}_0(ω)` (the boundary space, with the quotient norm). Is the set
`A = {u|_{∂ω} : u ∈ W^{1,p}(Ω), u is p-harmonic}` dense in `B`?

Formalization conventions (Mathlib has no Sobolev spaces, so they are spelled out):
* A *bounded smooth domain* is a bounded, open, connected set `U = {ρ < 0}` for some `C^∞`
  function `ρ : ℝⁿ → ℝ` whose derivative does not vanish on `{ρ = 0}` (a global defining
  function; for bounded open sets this is equivalent to having a `C^∞` boundary with `U` locally
  on one side of it).
* `u ∈ W^{1,p}(U)` means `u ∈ Lᵖ(U)` and `u` has a weak gradient `g ∈ Lᵖ(U; ℝⁿ)`:
  `∫_U u ∇φ = -∫_U φ g` for every `C^∞` test function `φ` with compact support inside `U`.
  Weak gradients are unique a.e., so `IsWeakGradient` determines `g` up to null sets.
* `u` is (weakly) `p`-harmonic in `Ω` if `∫_Ω |∇u|^{p-2} ⟪∇u, ∇φ⟫ = 0` for all test functions `φ`
  compactly supported in `Ω`.
* `W^{1,p}_0(ω)` is the closure of `C_c^∞(ω)` in the `W^{1,p}(ω)` norm
  `‖h‖_{Lᵖ(ω)} + ‖∇h‖_{Lᵖ(ω)}` (equivalent to the usual one, which does not affect density).
  Hence "the class of `u|_ω` is within `ε` of the class of `f` in the quotient norm of `B`" is
  exactly: some `φ ∈ C_c^∞(ω)` has `‖u - f - φ‖_{W^{1,p}(ω)} < ε`. Density of `A` in `B` is then
  the statement that this holds for every `f ∈ W^{1,p}(ω)` and every `ε > 0`.

The question is stated in its affirmative form, for all `n ≥ 2`, all such `ω, Ω` and all
`1 < p < ∞` (as asked; a disproof gives a counterexample).
-/

namespace OMA.S_mo_195088

open MeasureTheory

/-- `U` is a bounded smooth domain in `ℝⁿ`: bounded, open, connected, with a global `C^∞`
defining function whose derivative is nonzero on the boundary `{ρ = 0}`. -/
def IsBoundedSmoothDomain {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsOpen U ∧ IsConnected U ∧ Bornology.IsBounded U ∧
    ∃ ρ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ ∧
      U = {x | ρ x < 0} ∧ ∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0

/-- `φ` is a test function on `U`: `C^∞`, with compact support contained in `U`. -/
def IsTestFunction {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U

/-- `g` is a weak gradient of `u` on `U`. -/
def IsWeakGradient {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ φ, IsTestFunction U φ →
    ∫ x in U, u x • gradient φ x = -∫ x in U, φ x • g x

/-- `u ∈ W^{1,p}(U)` with weak gradient `g ∈ Lᵖ(U)`. -/
def IsSobolev {n : ℕ} (p : ℝ) (U : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  MemLp u (ENNReal.ofReal p) (volume.restrict U) ∧
    MemLp g (ENNReal.ofReal p) (volume.restrict U) ∧ IsWeakGradient U u g

/-- `u`, with weak gradient `g`, is a weak solution of `div (|∇u|^{p-2} ∇u) = 0` in `U`. -/
def IsWeaklyPHarmonic {n : ℕ} (p : ℝ) (U : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ φ, IsTestFunction U φ →
    ∫ x in U, ‖g x‖ ^ (p - 2) * inner ℝ (g x) (gradient φ x) = 0

theorem main :
    ∀ n : ℕ, 2 ≤ n →
    ∀ ω Ω : Set (EuclideanSpace ℝ (Fin n)),
      IsBoundedSmoothDomain ω → IsBoundedSmoothDomain Ω → closure ω ⊆ Ω →
    ∀ p : ℝ, 1 < p →
    ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, ∀ gf : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      IsSobolev p ω f gf →
    ∀ ε : ℝ, 0 < ε →
      ∃ u : EuclideanSpace ℝ (Fin n) → ℝ, ∃ gu : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
        IsSobolev p Ω u gu ∧ IsWeaklyPHarmonic p Ω gu ∧
        ∃ φ : EuclideanSpace ℝ (Fin n) → ℝ, IsTestFunction ω φ ∧
          eLpNorm (fun x => u x - f x - φ x) (ENNReal.ofReal p) (volume.restrict ω) +
            eLpNorm (fun x => gu x - gf x - gradient φ x) (ENNReal.ofReal p) (volume.restrict ω)
            < ENNReal.ofReal ε := by
  sorry

end OMA.S_mo_195088
