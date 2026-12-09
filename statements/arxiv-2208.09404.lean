import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Continuous Locally Conformally Symplectic Deformations on `S² × T^{2n-2}`

Source: https://arxiv.org/abs/2208.09404
Author: Yasha Savelyev, *Locally conformally symplectic deformation of Gromov non-squeezing*,
arXiv:2208.09404v2 (2023), Section 1, Question 2 (published in *Archiv der Mathematik* 122 (2024),
79-88, DOI 10.1007/s00013-023-01922-6).

A locally conformally symplectic (lcs) structure on a closed smooth `2n`-manifold `M` (`n ≥ 2`) is
a pair `(ω, α)` consisting of a smooth nondegenerate `2`-form `ω` and a smooth closed `1`-form `α`
(the uniquely determined Lee form of `ω`) satisfying `dω = α ∧ ω`. The `1`-form `α` is de Rham
exact if `α = dF` for a smooth function `F` on `M`.

For `M = S² × T^{2n-2}` (`n ≥ 2`) and `r > 0`, let `ω` be the standard product symplectic form
with sphere area `⟨ω, [S²] ⊗ [pt]⟩ = π r²` and standard product torus symplectic form
`∑_{j=1}^{n-1} dθ_{2j-1} ∧ dθ_{2j}` (since `r > 0` is arbitrary and constant positive rescaling of
`ω_t` preserves its Lee form `α_t`, any uniform torus period convention yields an equivalent
statement). Following Definition 2.1 of the paper, the space of smooth lcs pairs `(ω, α)` on `M`
is equipped with the `C⁰` metric topology `d₀((ω₁, α₁), (ω₂, α₂)) = d_{C⁰}(ω₁, ω₂) + d_{C⁰}(α₁, α₂)`
(which is coarser than the `C¹` and Frechet `C^∞` topologies per Proposition 2.2).

After noting that Frechet smooth lcs deformations `{(ω_t, α_t)}` of `ω` must have de Rham exact Lee
forms `α_t`, Savelyev asks (Question 2):

Do there exist (continuous) lcs deformations `{(ω_t, α_t)}` of the standard product symplectic form
on `S² × T^{2n-2}`, `α_t` the Lee form of `ω_t`, so that `α_t` are not de Rham exact?
-/

namespace OMA.S_arxiv_2208_09404

/-- The canonical ambient normed space `ℝ³ × (ℝ²)^{2n-2}` containing `S² × T^{2n-2}` as a smooth
embedded product of the unit `2`-sphere and `2n - 2` unit circles. -/
abbrev AmbientSpace (n : ℕ) : Type :=
  EuclideanSpace ℝ (Fin 3) × (Fin (2 * n - 2) → EuclideanSpace ℝ (Fin 2))

/-- The closed smooth `2n`-manifold `S² × T^{2n-2}` embedded in `AmbientSpace n`. -/
def prodManifold (n : ℕ) : Set (AmbientSpace n) :=
  {x | ‖x.1‖ = 1 ∧ ∀ k : Fin (2 * n - 2), ‖x.2 k‖ = 1}

/-- Membership of `v` in the tangent space `T_x (S² × T^{2n-2})`. -/
def IsTangent (n : ℕ) (x v : AmbientSpace n) : Prop :=
  inner ℝ x.1 v.1 = 0 ∧ ∀ k : Fin (2 * n - 2), inner ℝ (x.2 k) (v.2 k) = 0

/-- Differential `k`-forms on `AmbientSpace n`, whose restrictions to `IsTangent n x` represent
intrinsic differential `k`-forms on `S² × T^{2n-2}` (every smooth intrinsic `k`-form on
`S² × T^{2n-2}` extends smoothly via radial retraction and cutoff, and all intrinsic conditions
below depend only on the restriction to `T (S² × T^{2n-2})`). -/
abbrev DiffForm (n k : ℕ) : Type :=
  AmbientSpace n → ContinuousAlternatingMap ℝ (AmbientSpace n) ℝ (Fin k)

/-- `C^∞` smoothness of a differential `k`-form. -/
def IsSmoothForm {n k : ℕ} (η : DiffForm n k) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η

/-- Wedge product `(α ∧ ω)_x(v₀, v₁, v₂)` of a `1`-form `α` and a `2`-form `ω`, normalized
consistently with `extDeriv` so that `d(g • ω) = dg ∧ ω + g • dω`. -/
def wedgeOneTwo {n : ℕ} (α : DiffForm n 1) (ω : DiffForm n 2)
    (x : AmbientSpace n) (v : Fin 3 → AmbientSpace n) : ℝ :=
  α x ![v 0] * ω x ![v 1, v 2] -
    α x ![v 1] * ω x ![v 0, v 2] +
    α x ![v 2] * ω x ![v 0, v 1]

/-- Intrinsic closedness `dα = 0` of a `1`-form `α` on `S² × T^{2n-2}`. -/
def IsClosedOneForm {n : ℕ} (α : DiffForm n 1) : Prop :=
  ∀ x ∈ prodManifold n, ∀ v₀ v₁ : AmbientSpace n,
    IsTangent n x v₀ → IsTangent n x v₁ → extDeriv α x ![v₀, v₁] = 0

/-- Intrinsic fiberwise nondegeneracy of a `2`-form `ω` on `S² × T^{2n-2}`. -/
def IsNondegenerateTwoForm {n : ℕ} (ω : DiffForm n 2) : Prop :=
  ∀ x ∈ prodManifold n, ∀ v : AmbientSpace n,
    IsTangent n x v → v ≠ 0 → ∃ w : AmbientSpace n, IsTangent n x w ∧ ω x ![v, w] ≠ 0

/-- A smooth locally conformally symplectic structure `(ω, α)` on `S² × T^{2n-2}`: `ω` is a smooth
nondegenerate `2`-form and `α` is a smooth closed `1`-form satisfying `dω = α ∧ ω` on
`T (S² × T^{2n-2})` (for `n ≥ 2`, `α` is uniquely determined as the Lee form of `ω`). -/
def IsLCSPair {n : ℕ} (ω : DiffForm n 2) (α : DiffForm n 1) : Prop :=
  IsSmoothForm ω ∧
    IsSmoothForm α ∧
    IsNondegenerateTwoForm ω ∧
    IsClosedOneForm α ∧
    ∀ x ∈ prodManifold n, ∀ v : Fin 3 → AmbientSpace n,
      (∀ i : Fin 3, IsTangent n x (v i)) →
        extDeriv ω x v = wedgeOneTwo α ω x v

/-- Intrinsic de Rham exactness of a `1`-form `α` on `S² × T^{2n-2}`: `α = dF` on
`T (S² × T^{2n-2})` for a `C^∞` function `F`. -/
def IsDeRhamExact {n : ℕ} (α : DiffForm n 1) : Prop :=
  ∃ F : AmbientSpace n → ℝ,
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F ∧
      ∀ x ∈ prodManifold n, ∀ v : AmbientSpace n,
        IsTangent n x v → fderiv ℝ F x v = α x ![v]

/-- Standard area `2`-form `⟨p, u × w⟩` on the unit sphere `S² ⊂ ℝ³` (total area `4π`). -/
def sphereAreaVal (p u w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  p 0 * (u 1 * w 2 - u 2 * w 1) +
    p 1 * (u 2 * w 0 - u 0 * w 2) +
    p 2 * (u 0 * w 1 - u 1 * w 0)

/-- Standard angular `1`-form `x dy - y dx` on the unit circle `S¹ ⊂ ℝ²`. -/
def circleAngleVal (z u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  z 0 * u 1 - z 1 * u 0

/-- Even torus coordinate index `2j` in `Fin (2n - 2)` for `j : Fin (n - 1)`. -/
def torusEvenIdx {n : ℕ} (j : Fin (n - 1)) : Fin (2 * n - 2) :=
  ⟨2 * j.1, Nat.mul_sub 2 n 1 ▸ Nat.mul_lt_mul_of_pos_left j.2 Nat.zero_lt_two⟩

/-- Odd torus coordinate index `2j + 1` in `Fin (2n - 2)` for `j : Fin (n - 1)`. -/
def torusOddIdx {n : ℕ} (j : Fin (n - 1)) : Fin (2 * n - 2) :=
  ⟨2 * j.1 + 1,
    Nat.mul_sub 2 n 1 ▸
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left Nat.one_lt_two (2 * j.1))
        (Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt j.2))⟩

/-- Standard product symplectic `2`-form on `S² × T^{2n-2}` with sphere area `π r²` and standard
product symplectic form `∑_{j=0}^{n-2} dθ_{2j} ∧ dθ_{2j+1}` on `T^{2n-2}`. -/
noncomputable def stdProductSymplecticVal (n : ℕ) (r : ℝ) (x v₀ v₁ : AmbientSpace n) : ℝ :=
  (r ^ 2 / 4) * sphereAreaVal x.1 v₀.1 v₁.1 +
    ∑ j : Fin (n - 1),
      (circleAngleVal (x.2 (torusEvenIdx j)) (v₀.2 (torusEvenIdx j)) *
          circleAngleVal (x.2 (torusOddIdx j)) (v₁.2 (torusOddIdx j)) -
        circleAngleVal (x.2 (torusEvenIdx j)) (v₁.2 (torusEvenIdx j)) *
          circleAngleVal (x.2 (torusOddIdx j)) (v₀.2 (torusOddIdx j)))

/-- A continuous lcs deformation `{(ω_t, α_t)}_{t ∈ [0, 1]}` of the standard product symplectic
form on `S² × T^{2n-2}` (in the `C⁰` metric topology `d₀` of Definition 2.1): each `(ω_t, α_t)` is
a smooth lcs structure, `ω₀` is the standard product symplectic form of sphere area `π r²`, and the
intrinsic restrictions of `(ω_t, α_t)` to `T (S² × T^{2n-2})` vary `C⁰`-continuously in
`t ∈ [0, 1]`. -/
def IsContinuousLCSDeformation (n : ℕ) (r : ℝ)
    (ω : ℝ → DiffForm n 2) (α : ℝ → DiffForm n 1) : Prop :=
  (∀ t ∈ Set.Icc (0 : ℝ) 1, IsLCSPair (ω t) (α t)) ∧
    (∀ x ∈ prodManifold n, ∀ v₀ v₁ : AmbientSpace n,
      IsTangent n x v₀ → IsTangent n x v₁ →
        ω 0 x ![v₀, v₁] = stdProductSymplecticVal n r x v₀ v₁) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, |s - t| < δ → ∀ x ∈ prodManifold n,
        (∀ v : AmbientSpace n, IsTangent n x v → ‖v‖ ≤ 1 →
          |α s x ![v] - α t x ![v]| < ε) ∧
        (∀ v₀ v₁ : AmbientSpace n,
          IsTangent n x v₀ → IsTangent n x v₁ → ‖v₀‖ ≤ 1 → ‖v₁‖ ≤ 1 →
            |ω s x ![v₀, v₁] - ω t x ![v₀, v₁]| < ε))

/-- Savelyev (arXiv:2208.09404v2, Section 1, Question 2): Do there exist continuous lcs
deformations `{(ω_t, α_t)}` of the standard product symplectic form on `S² × T^{2n-2}`, with `α_t`
the Lee form of `ω_t`, such that `α_t` are not de Rham exact? -/
theorem main :
    ∃ (n : ℕ) (_ : 2 ≤ n) (r : ℝ) (_ : 0 < r)
      (ω : ℝ → DiffForm n 2) (α : ℝ → DiffForm n 1),
      IsContinuousLCSDeformation n r ω α ∧
        ∃ t ∈ Set.Icc (0 : ℝ) 1, ¬ IsDeRhamExact (α t) := by
  sorry

end OMA.S_arxiv_2208_09404
