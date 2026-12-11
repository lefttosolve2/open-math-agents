import Mathlib

/-!
# A generalization of the notion of induced representation

Source: https://mathoverflow.net/questions/258659

Given a finite extension of Lie groups `1 → N → G → F → 1` (with `N` an open normal subgroup
of `G` and `F` finite), a dual-numbers representation of `N` on a complex Hilbert space `X` is
a homomorphism `π = (π₀, π₁) : N → ℬ(X)²`, where `ℬ(X)²` carries the multiplication
`(A₀, A₁) · (B₀, B₁) = (A₀ · B₀, A₀ · B₁ + A₁ · B₀)`.

The standard induced representation `π' : G → ℬ(L₂(F, X))²` defined via a coretraction
`σ : F → G` (`φ ∘ σ = id`) does not in general preserve the component-commutativity condition
`π₀(a) · π₁(b) = π₁(b) · π₀(a)`, yielding instead only the shifted identity
`π'₀(a) · π'₁(b) = R_{φ(a)} · π'₁(b) · R_{φ(ab)⁻¹} · π'₀(a) · R_{φ(b)}`.

We resolve the question of whether `π'` can be redefined (on `L₂(F, X)` or on any other Hilbert
space `Y`) so that component-commutativity of `π` implies component-commutativity of `π'`:
1. The standard induced representation is a dual-numbers representation and satisfies the
   shifted identity whenever `π` has commuting components.
2. For any group `G` and any commuting dual-numbers representation `ρ` on any complex Hilbert
   space `Y`, `ρ₁(b) = 0` whenever `b^m ∈ [G, G]` for some `m ≥ 1` (in particular `ρ₁ = 0`
   identically on every finite group, collapsing the finite-group case), and every torsion
   element `u` satisfies `[ρ₀(a), ρ₀(u)] · ρ₁(b) = 0`.
3. In general, no non-degenerate redefinition exists: for the 1-dimensional Lie group
   extension `1 → ℝ → ℝ ⋊ ℤ/2ℤ → ℤ/2ℤ → 1`, `N ≅ ℝ` admits a norm-continuous unital commuting
   dual-numbers representation `π` on `ℂ` with unitary `π₀` and `π₁ ≠ 0` whose standard induced
   representation fails commutativity, yet every commuting dual-numbers representation `ρ` of
   `G` on any complex Hilbert space `Y` has `ρ₁ = 0` identically.
4. By contrast, for a direct-product extension `G = N × F` with `N ≅ ℝ` and `F ≅ S₃`
   non-abelian, the standard induced representation still fails commutativity and every
   commuting `ρ` must have `ρ₀|_F` acting abelianly on `im(ρ₁)`, yet a norm-continuous unital
   commuting extension `ρ` of `π` to `G` on `ℂ` does exist.
-/

open scoped Manifold ContDiff

namespace OMA.S_mo_258659

/-- Multiplication on `ℬ(X)² = (X →L[ℂ] X) × (X →L[ℂ] X)` given by
`(A₀, A₁) · (B₀, B₁) = (A₀ · B₀, A₀ · B₁ + A₁ · B₀)`. -/
def dualMul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (A B : (X →L[ℂ] X) × (X →L[ℂ] X)) : (X →L[ℂ] X) × (X →L[ℂ] X) :=
  (A.1 * B.1, A.1 * B.2 + A.2 * B.1)

/-- A representation of a group `G` in the dual-numbers operator algebra `ℬ(X)²`:
`π₀(a · b) = π₀(a) · π₀(b)` and `π₁(a · b) = π₀(a) · π₁(b) + π₁(a) · π₀(b)`. -/
def IsDualRep {G X : Type*} [Group G] [NormedAddCommGroup X] [NormedSpace ℂ X]
    (π : G → (X →L[ℂ] X) × (X →L[ℂ] X)) : Prop :=
  ∀ a b : G, π (a * b) = dualMul (π a) (π b)

/-- A unital dual-numbers representation: `IsDualRep π` and `π 1 = (1, 0)`. -/
def IsUnitalDualRep {G X : Type*} [Group G] [NormedAddCommGroup X] [NormedSpace ℂ X]
    (π : G → (X →L[ℂ] X) × (X →L[ℂ] X)) : Prop :=
  IsDualRep π ∧ π 1 = (1, 0)

/-- The commutativity condition between the `0`- and `1`-components:
`π₀(a) · π₁(b) = π₁(b) · π₀(a)` for all `a, b ∈ G`. -/
def HasCommutingComponents {G X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (π : G → (X →L[ℂ] X) × (X →L[ℂ] X)) : Prop :=
  ∀ a b : G, (π a).1 * (π b).2 = (π b).2 * (π a).1

/-- Bounded operator on `L₂(F, X) = PiLp 2 (fun _ : F => X)` sending `ξ` to
`t ↦ T t (ξ (idx t))`. -/
noncomputable def weightedShift {F X : Type*} [Fintype F]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (T : F → (X →L[ℂ] X)) (idx : F → F) :
    PiLp 2 (fun _ : F => X) →L[ℂ] PiLp 2 (fun _ : F => X) :=
  ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : F => X)).symm.toContinuousLinearMap).comp
    ((ContinuousLinearMap.pi fun t : F =>
      (T t).comp (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : F => X) (idx t))).comp
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ : F => X)).toContinuousLinearMap)

/-- Right shift operator `R_s` on `L₂(F, X)`: `(R_s ξ)(t) = ξ(t · s)`. -/
noncomputable def rightShift {F X : Type*} [Group F] [Fintype F]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] (s : F) :
    PiLp 2 (fun _ : F => X) →L[ℂ] PiLp 2 (fun _ : F => X) :=
  weightedShift (fun _ => ContinuousLinearMap.id ℂ X) (fun t => t * s)

/-- Schreier cocycle `σ(t) · a · σ(t · φ(a))⁻¹ ∈ ker(φ)` associated to a coretraction `σ`. -/
def cocycle {G F : Type*} [Group G] [Group F] (φ : G →* F) (σ : F → G)
    (hσ : ∀ t : F, φ (σ t) = t) (t : F) (a : G) : φ.ker :=
  ⟨σ t * a * (σ (t * φ a))⁻¹,
    Eq.trans (map_mul φ (σ t * a) (σ (t * φ a))⁻¹)
      (Eq.trans
        (congrArg₂ (· * ·)
          (Eq.trans (map_mul φ (σ t) a) (congrArg (· * φ a) (hσ t)))
          (Eq.trans (map_inv φ (σ (t * φ a))) (congrArg Inv.inv (hσ (t * φ a)))))
        (mul_inv_cancel (t * φ a)))⟩

/-- The standard induced dual-numbers representation `π' : G → ℬ(L₂(F, X))²`:
`π'(a)_k(ξ)(t) = π(σ(t) · a · σ(t · φ(a))⁻¹)_k(ξ(t · φ(a)))`. -/
noncomputable def inducedDualRep {G F X : Type*} [Group G] [Group F] [Fintype F]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (φ : G →* F) (σ : F → G) (hσ : ∀ t : F, φ (σ t) = t)
    (π : φ.ker → (X →L[ℂ] X) × (X →L[ℂ] X)) (a : G) :
    (PiLp 2 (fun _ : F => X) →L[ℂ] PiLp 2 (fun _ : F => X)) ×
    (PiLp 2 (fun _ : F => X) →L[ℂ] PiLp 2 (fun _ : F => X)) :=
  (weightedShift (fun t => (π (cocycle φ σ hσ t a)).1) (fun t => t * φ a),
   weightedShift (fun t => (π (cocycle φ σ hσ t a)).2) (fun t => t * φ a))

universe u

theorem main :
    -- (1) Standard induced representation and the OP's shifted commutativity identity
    (∀ (G F X : Type u) [Group G] [Group F] [Fintype F]
      [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
      (φ : G →* F) (σ : F → G) (hσ : ∀ t : F, φ (σ t) = t)
      (π : φ.ker → (X →L[ℂ] X) × (X →L[ℂ] X)),
      IsDualRep π →
      IsDualRep (inducedDualRep φ σ hσ π) ∧
      (IsUnitalDualRep π → IsUnitalDualRep (inducedDualRep φ σ hσ π)) ∧
      (HasCommutingComponents π →
        ∀ a b : G,
          (inducedDualRep φ σ hσ π a).1 * (inducedDualRep φ σ hσ π b).2 =
            rightShift (φ a) * (inducedDualRep φ σ hσ π b).2 *
              rightShift (φ (a * b))⁻¹ * (inducedDualRep φ σ hσ π a).1 *
              rightShift (φ b))) ∧
    -- (2) Universal torsion-abelianization obstruction and collapse of the finite-group case
    (∀ (G Y : Type u) [Group G]
      [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
      (ρ : G → (Y →L[ℂ] Y) × (Y →L[ℂ] Y)),
      IsDualRep ρ → HasCommutingComponents ρ →
      (∀ (b : G) (m : ℕ), 0 < m → b ^ m ∈ commutator G → (ρ b).2 = 0) ∧
      (Finite G → ∀ b : G, (ρ b).2 = 0) ∧
      (∀ (u a b : G) (m : ℕ), 0 < m → u ^ m = 1 →
        ((ρ a).1 * (ρ u).1 - (ρ u).1 * (ρ a).1) * (ρ b).2 = 0)) ∧
    -- (3) Negative answer for Lie group finite extensions: no non-degenerate redefinition exists
    (∃ (G F X : Type)
      (_ : Group G) (_ : TopologicalSpace G) (_ : T2Space G)
      (_ : ChartedSpace ℝ G) (_ : IsManifold 𝓘(ℝ, ℝ) ∞ G) (_ : LieGroup 𝓘(ℝ, ℝ) ∞ G)
      (_ : Group F) (_ : Fintype F) (_ : TopologicalSpace F) (_ : DiscreteTopology F)
      (_ : NormedAddCommGroup X) (_ : InnerProductSpace ℂ X) (_ : CompleteSpace X)
      (φ : G →* F) (σ : F → G) (hσ : ∀ t : F, φ (σ t) = t)
      (π : φ.ker → (X →L[ℂ] X) × (X →L[ℂ] X)),
      Function.Surjective φ ∧ Continuous φ ∧ IsOpen (φ.ker : Set G) ∧
      Continuous π ∧ IsUnitalDualRep π ∧ HasCommutingComponents π ∧
      (∀ (n : φ.ker) (x : X), ‖(π n).1 x‖ = ‖x‖) ∧
      (∃ n : φ.ker, (π n).2 ≠ 0) ∧
      (∃ a : G, (inducedDualRep φ σ hσ π a).2 ≠ 0) ∧
      ¬ HasCommutingComponents (inducedDualRep φ σ hσ π) ∧
      (∀ (Y : Type u) [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
        (ρ : G → (Y →L[ℂ] Y) × (Y →L[ℂ] Y)),
        IsDualRep ρ → HasCommutingComponents ρ → ∀ a : G, (ρ a).2 = 0)) ∧
    -- (4) Direct-product contrast: non-abelian finite quotient still breaks standard induction
    -- and forces abelian F-action on im(ρ₁), yet a commuting extension to G = N × F exists
    (∃ (N F X : Type)
      (_ : Group N) (_ : TopologicalSpace N) (_ : T2Space N)
      (_ : ChartedSpace ℝ N) (_ : IsManifold 𝓘(ℝ, ℝ) ∞ N) (_ : LieGroup 𝓘(ℝ, ℝ) ∞ N)
      (_ : Group F) (_ : Fintype F) (_ : TopologicalSpace F) (_ : DiscreteTopology F)
      (_ : NormedAddCommGroup X) (_ : InnerProductSpace ℂ X) (_ : CompleteSpace X)
      (σ : F → N × F) (hσ : ∀ t : F, (MonoidHom.snd N F) (σ t) = t)
      (π : (MonoidHom.snd N F).ker → (X →L[ℂ] X) × (X →L[ℂ] X)),
      Continuous π ∧ IsUnitalDualRep π ∧ HasCommutingComponents π ∧
      (∀ (n : (MonoidHom.snd N F).ker) (x : X), ‖(π n).1 x‖ = ‖x‖) ∧
      (∃ n : (MonoidHom.snd N F).ker, (π n).2 ≠ 0) ∧
      ¬ HasCommutingComponents (inducedDualRep (MonoidHom.snd N F) σ hσ π) ∧
      (∀ (Y : Type u) [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
        (ρ : N × F → (Y →L[ℂ] Y) × (Y →L[ℂ] Y)),
        IsDualRep ρ → HasCommutingComponents ρ →
        ∀ (u v : F) (a : N × F),
          ((ρ (1, u)).1 * (ρ (1, v)).1 - (ρ (1, v)).1 * (ρ (1, u)).1) * (ρ a).2 = 0) ∧
      (∃ ρ : N × F → (X →L[ℂ] X) × (X →L[ℂ] X),
        Continuous ρ ∧ IsUnitalDualRep ρ ∧ HasCommutingComponents ρ ∧
        (∀ n : (MonoidHom.snd N F).ker, ρ n = π n) ∧
        (∃ a : N × F, (ρ a).2 ≠ 0))) := by
  sorry

end OMA.S_mo_258659
