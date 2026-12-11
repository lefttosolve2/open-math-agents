import Mathlib

/-! # Central Extension of Continuous Loop Group
Source: https://mathoverflow.net/questions/120859

For a compact simply-connected simple Lie group `G` (here `G = SU(n)` for any `n ≥ 2`), the smooth
loop group `LG` admits a well-known universal central extension by `S¹` whose underlying principal
`S¹`-bundle has first Chern class generating `H²(LG, ℤ) ≅ H²(L_c G, ℤ) ≅ ℤ`.

MathOverflow 120859 asks whether this central extension also exists for the continuous loop group
`L_c G = C(S¹, G)` (with the compact-open / uniform topology) as a topological group.

We answer in the negative for every `G = SU(n)` (`n ≥ 2`): in every topological central extension
`1 → S¹ → E → L_c SU(n) → 1` (with continuous embedding `ι : S¹ → E` onto the central kernel of an
open continuous surjective homomorphism `p : E → L_c SU(n)`):
1. Every lift of the standard winding-1 maximal-torus loop `γ` commutes in `E` with every lift of
   every constant maximal-torus loop `u_θ` (ruling out any extension of the smooth Kac-Moody
   central extension at any nonzero level, where `[γ, u_θ] = e^{i k θ}`).
2. The explicit degree-1 sphere generator `F : S² → L_c SU(n)` of `π₂(L_c SU(n)) ≅ π₃(SU(n)) ≅ ℤ`
   always lifts continuously to `Ftilde : S² → E` (so the pullback `S¹`-bundle `F^* E → S²` is
   always trivial, ruling out any nontrivial first Chern class in `H²(L_c SU(n), ℤ)`).
-/

namespace OMA.S_mo_120859

/-- The special unitary group `SU(n)` with its standard subspace topology. -/
abbrev SU (n : ℕ) := Matrix.specialUnitaryGroup (Fin n) ℂ

/-- The continuous loop group `L_c SU(n) = C(S¹, SU(n))` with the compact-open topology. -/
abbrev LoopGroup (n : ℕ) := C(Circle, SU n)

/-- The unit 2-sphere `S² ⊂ ℝ³`. -/
abbrev Sphere2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- `1 → S¹ → E → G → 1` is a topological central extension of topological groups: `E` is a
topological group, `ι : S¹ → E` is a continuous topological embedding onto the central kernel of
`p`, and `p : E → G` is a continuous open surjective homomorphism. (Every locally trivial
principal `S¹`-bundle central extension satisfies this predicate.) -/
def IsTopologicalCentralExtension {G E : Type*} [MulOneClass G] [TopologicalSpace G]
    [Group E] [TopologicalSpace E] (ι : Circle →* E) (p : E →* G) : Prop :=
  IsTopologicalGroup E ∧
  Continuous ι ∧
  Topology.IsEmbedding ι ∧
  Continuous p ∧
  IsOpenMap p ∧
  Function.Surjective p ∧
  (∀ e : E, p e = 1 ↔ e ∈ Set.range ι) ∧
  (∀ (z : Circle) (e : E), ι z * e = e * ι z)

/-- Predicate characterizing the standard winding-1 loop `t ↦ diag(t, t̄, 1, ..., 1)` in
`L_c SU(n)`. -/
def IsStdWindingLoop (n : ℕ) (γ : LoopGroup n) : Prop :=
  ∀ (t : Circle) (i j : Fin n),
    (γ t).1 i j =
      if i.1 = 0 ∧ j.1 = 0 then (t : ℂ)
      else if i.1 = 1 ∧ j.1 = 1 then star (t : ℂ)
      else if i = j then 1
      else 0

/-- Predicate characterizing the constant maximal-torus loop
`t ↦ diag(e^{iθ}, e^{-iθ}, 1, ..., 1)` in `L_c SU(n)`. -/
def IsStdConstTorusLoop (n : ℕ) (θ : ℝ) (u : LoopGroup n) : Prop :=
  ∀ (t : Circle) (i j : Fin n),
    (u t).1 i j =
      if i.1 = 0 ∧ j.1 = 0 then Complex.exp ((θ : ℂ) * Complex.I)
      else if i.1 = 1 ∧ j.1 = 1 then Complex.exp (-(θ : ℂ) * Complex.I)
      else if i = j then 1
      else 0

/-- Predicate characterizing the 1-parameter loop `A_s(t) ∈ SU(n)` acting on the top-left `2 × 2`
block as `[[cos s, -sin s · t̄], [sin s · t, cos s]]` and as the identity elsewhere. -/
def IsBaseAMatrix (n : ℕ) (s : ℝ) (t : Circle) (M : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ i j : Fin n,
    M i j =
      if i.1 = 0 ∧ j.1 = 0 then (Real.cos s : ℂ)
      else if i.1 = 0 ∧ j.1 = 1 then -(Real.sin s : ℂ) * star (t : ℂ)
      else if i.1 = 1 ∧ j.1 = 0 then (Real.sin s : ℂ) * (t : ℂ)
      else if i.1 = 1 ∧ j.1 = 1 then (Real.cos s : ℂ)
      else if i = j then 1
      else 0

/-- Predicate characterizing the degree-1 sphere generator `F : S² → L_c SU(n)` of
`π₂(L_c SU(n)) ≅ π₃(SU(n)) ≅ ℤ`: in spherical coordinates
`v = (sin(2s) cos θ, sin(2s) sin θ, -cos(2s))` (`0 ≤ s ≤ π/2`), `F v` is the pointwise commutator
`[B_s, u_{θ/2}]`, where `B_s(t) = A_s(t) A_s(1)⁻¹`. -/
def IsGenSphereMap (n : ℕ) (F : Sphere2 → LoopGroup n) : Prop :=
  ∀ (v : Sphere2) (s θ : ℝ),
    0 ≤ s → s ≤ Real.pi / 2 →
    v.1 0 = Real.sin (2 * s) * Real.cos θ →
    v.1 1 = Real.sin (2 * s) * Real.sin θ →
    v.1 2 = -Real.cos (2 * s) →
    ∀ (A_s u_th : LoopGroup n),
      (∀ t : Circle, IsBaseAMatrix n s t (A_s t).1) →
      IsStdConstTorusLoop n (θ / 2) u_th →
      ∀ t : Circle,
        F v t = (A_s t * (A_s 1)⁻¹) * u_th t * (A_s t * (A_s 1)⁻¹)⁻¹ * (u_th t)⁻¹

/-- Negative resolution of MO 120859 for `G = SU(n)` (`n ≥ 2`): in every topological central
extension `1 → S¹ → E → L_c SU(n) → 1`, lifts of `γ` and `u_θ` commute, and the degree-1 sphere
generator `F : S² → L_c SU(n)` admits a continuous global lift `Ftilde : S² → E` (so no
nontrivial `S¹`-bundle over `L_c SU(n)` admits a compatible topological central-extension group
structure, and the smooth universal central extension does not extend to `L_c SU(n)`). -/
theorem main :
    ∀ (n : ℕ), 2 ≤ n →
    ∀ (E : Type) [Group E] [TopologicalSpace E]
      (ι : Circle →* E) (p : E →* LoopGroup n),
      IsTopologicalCentralExtension ι p →
      (∃ γ : LoopGroup n, IsStdWindingLoop n γ ∧
        ∀ θ : ℝ, ∃ u : LoopGroup n, IsStdConstTorusLoop n θ u ∧
          ∀ e₁ e₂ : E, p e₁ = γ → p e₂ = u → e₁ * e₂ = e₂ * e₁) ∧
      (∃ F : Sphere2 → LoopGroup n, Continuous F ∧ IsGenSphereMap n F ∧
        ∃ Ftilde : Sphere2 → E, Continuous Ftilde ∧ ∀ v : Sphere2, p (Ftilde v) = F v) := by
  sorry

end OMA.S_mo_120859
