import Mathlib

/-!
# Line bundles of characteristic 0 on abelian varieties

Source: https://mathoverflow.net/questions/260421

Let `X = V / Λ` be a `g`-dimensional complex torus with a nondegenerate Hermitian form `H`
on `V` whose imaginary part `E = Im H` is integer-valued on `Λ`. A decomposition of `Λ`
for `H` is an internal direct sum `Λ = Λ₁ ⊕ Λ₂` into `E`-isotropic subgroups, with
associated symmetric semi-character `χ₀(λ₁ + λ₂) = exp(π i E(λ₁, λ₂))`.

We characterize when a symmetric line bundle `L = L(H, χ)` is of characteristic `0` with
respect to some decomposition of `Λ` for `H`, and determine the exact number of two-torsion
twists `L ⊗ M_k` (`1 ≤ k ≤ 2^(2g)`) with this property in terms of the number `r` of odd
elementary divisors of `E` (equivalently, `2r = rank_{𝔽₂}(E mod 2)`).
-/

namespace OMA.S_mo_260421

/-- A full-rank lattice `Λ` in a `g`-dimensional `ℂ`-vector space `V`. -/
def IsLattice {V : Type*} [AddCommGroup V] [Module ℝ V] (g : ℕ) (Λ : AddSubgroup V) : Prop :=
  ∃ b : Module.Basis (Fin (2 * g)) ℝ V, Λ = AddSubgroup.closure (Set.range b)

/-- A sesquilinear form `H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ` is Hermitian. -/
def IsHermitian {V : Type*} [AddCommGroup V] [Module ℂ V]
    (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) : Prop :=
  ∀ v w : V, H w v = starRingEnd ℂ (H v w)

/-- A sesquilinear form `H` is nondegenerate. -/
def IsNondegenerate {V : Type*} [AddCommGroup V] [Module ℂ V]
    (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) : Prop :=
  ∀ v : V, (∀ w : V, H v w = 0) → v = 0

/-- The alternating form `E = Im H` is integer-valued on `Λ`. -/
def IsIntegralIm {V : Type*} [AddCommGroup V] [Module ℂ V]
    (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (Λ : AddSubgroup V) : Prop :=
  ∀ x ∈ Λ, ∀ y ∈ Λ, ∃ k : ℤ, (H x y).im = (k : ℝ)

/-- A semi-character `χ : Λ → ℂ` for `(H, Λ)` in the Appell-Humbert theorem. -/
def IsSemiCharacter {V : Type*} [AddCommGroup V] [Module ℂ V]
    (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (Λ : AddSubgroup V) (χ : Λ → ℂ) : Prop :=
  (∀ x : Λ, ‖χ x‖ = 1) ∧
  (∀ x y : Λ, χ (x + y) = χ x * χ y * Complex.exp (Complex.I * Real.pi * (H x.1 y.1).im))

/-- A symmetric semi-character (`χ(Λ) ⊆ {±1}`). -/
def IsSymmetricSemiCharacter {V : Type*} [AddCommGroup V] [Module ℂ V]
    (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (Λ : AddSubgroup V) (χ : Λ → ℂ) : Prop :=
  IsSemiCharacter H Λ χ ∧ ∀ x : Λ, χ x = 1 ∨ χ x = -1

/-- A decomposition `Λ = Λ₁ ⊕ Λ₂` for `H` into `E`-isotropic subgroups. -/
def IsDecomposition {V : Type*} [AddCommGroup V] [Module ℂ V]
    (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (Λ : AddSubgroup V) (Λ₁ Λ₂ : AddSubgroup Λ) : Prop :=
  IsCompl Λ₁ Λ₂ ∧
  (∀ x ∈ Λ₁, ∀ y ∈ Λ₁, (H x.1 y.1).im = 0) ∧
  (∀ x ∈ Λ₂, ∀ y ∈ Λ₂, (H x.1 y.1).im = 0)

/-- `L(H, χ)` has characteristic `0` with respect to `Λ = Λ₁ ⊕ Λ₂` (i.e., `χ = χ₀`). -/
def IsCharZeroWrt {V : Type*} [AddCommGroup V] [Module ℂ V]
    (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (Λ : AddSubgroup V) (χ : Λ → ℂ)
    (Λ₁ Λ₂ : AddSubgroup Λ) : Prop :=
  IsDecomposition H Λ Λ₁ Λ₂ ∧
  ∀ (x₁ : Λ₁) (x₂ : Λ₂),
    χ (x₁.1 + x₂.1) = Complex.exp (Complex.I * Real.pi * (H x₁.1.1 x₂.1.1).im)

/-- `L(H, χ)` has characteristic `0` with respect to some decomposition of `Λ` for `H`. -/
def HasCharZero {V : Type*} [AddCommGroup V] [Module ℂ V]
    (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (Λ : AddSubgroup V) (χ : Λ → ℂ) : Prop :=
  ∃ Λ₁ Λ₂ : AddSubgroup Λ, IsCharZeroWrt H Λ χ Λ₁ Λ₂

/-- The subgroup `2Λ ≤ Λ`. -/
def twoSub {V : Type*} [AddCommGroup V] (Λ : AddSubgroup V) : AddSubgroup Λ :=
  AddSubgroup.map (AddMonoidHom.id Λ + AddMonoidHom.id Λ) ⊤

/-- `x ∈ Λ` lies in the mod-2 radical of `E = Im H`, i.e., `E(x, Λ) ⊆ 2ℤ`. -/
def IsMod2Radical {V : Type*} [AddCommGroup V] [Module ℂ V]
    (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (Λ : AddSubgroup V) (x : Λ) : Prop :=
  ∀ y : Λ, ∃ k : ℤ, (H x.1 y.1).im = 2 * (k : ℝ)

/-- The mod-2 radical of `E` inside `Λ / 2Λ`. -/
def mod2RadicalCosets {V : Type*} [AddCommGroup V] [Module ℂ V]
    (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (Λ : AddSubgroup V) : Set (Λ ⧸ twoSub Λ) :=
  {q : Λ ⧸ twoSub Λ | ∀ x : Λ, (x : Λ ⧸ twoSub Λ) = q → IsMod2Radical H Λ x}

/-- Number of cosets in `Λ / 2Λ` on which `χ` takes the value `+1`. -/
noncomputable def evenCosetCount {V : Type*} [AddCommGroup V]
    (Λ : AddSubgroup V) (χ : Λ → ℂ) : ℕ :=
  Nat.card {q : Λ ⧸ twoSub Λ // ∀ x : Λ, (x : Λ ⧸ twoSub Λ) = q → χ x = 1}

/-- Number of cosets in `Λ / 2Λ` on which `χ` takes the value `-1`. -/
noncomputable def oddCosetCount {V : Type*} [AddCommGroup V]
    (Λ : AddSubgroup V) (χ : Λ → ℂ) : ℕ :=
  Nat.card {q : Λ ⧸ twoSub Λ // ∀ x : Λ, (x : Λ ⧸ twoSub Λ) = q → χ x = -1}

/-- Two-torsion characters `ψ : Λ → {±1}`, parameterizing `Pic⁰(X)[2]`. -/
def TwoTorsionChar {V : Type*} [AddCommGroup V] (Λ : AddSubgroup V) : Type _ :=
  {ψ : Λ → ℂ // (∀ x y : Λ, ψ (x + y) = ψ x * ψ y) ∧ (∀ x : Λ, ψ x = 1 ∨ ψ x = -1)}

/-- Frobenius elementary divisors `d : Fin g → ℕ` of `E = Im H` on `Λ`. -/
def HasElementaryDivisors {V : Type*} [AddCommGroup V] [Module ℂ V]
    (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (g : ℕ) (Λ : AddSubgroup V) (d : Fin g → ℕ) : Prop :=
  (∀ i, 0 < d i) ∧
  (∀ i j, i ≤ j → d i ∣ d j) ∧
  ∃ b : Module.Basis (Fin g ⊕ Fin g) ℤ Λ,
    (∀ i j, (H (b (Sum.inl i)).1 (b (Sum.inl j)).1).im = 0) ∧
    (∀ i j, (H (b (Sum.inr i)).1 (b (Sum.inr j)).1).im = 0) ∧
    (∀ i j, (H (b (Sum.inl i)).1 (b (Sum.inr j)).1).im =
      if i = j then (d i : ℝ) else 0)

theorem main :
    ∀ (g : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
      [FiniteDimensional ℂ V],
      Module.finrank ℂ V = g →
      ∀ (Λ : AddSubgroup V), IsLattice g Λ →
      ∀ (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ),
        IsHermitian H → IsNondegenerate H → IsIntegralIm H Λ →
        (∃ d : Fin g → ℕ, HasElementaryDivisors H g Λ d) ∧
        ∀ (d : Fin g → ℕ), HasElementaryDivisors H g Λ d →
          let r := (Finset.univ.filter (fun i => Odd (d i))).card
          Nat.card (mod2RadicalCosets H Λ) = 2 ^ (2 * (g - r)) ∧
          ∀ (χ : Λ → ℂ), IsSymmetricSemiCharacter H Λ χ →
            (HasCharZero H Λ χ ↔ oddCosetCount Λ χ < evenCosetCount Λ χ) ∧
            (HasCharZero H Λ χ ↔
              (∀ x : Λ, IsMod2Radical H Λ x → χ x = 1) ∧
              2 * evenCosetCount Λ χ = 2 ^ (2 * g) + 2 ^ (2 * g - r)) ∧
            Nat.card (TwoTorsionChar Λ) = 2 ^ (2 * g) ∧
            Nat.card {ψ : TwoTorsionChar Λ // HasCharZero H Λ (fun x => χ x * ψ.1 x)} =
              2 ^ r * (2 ^ r + 1) / 2 := by
  sorry

end OMA.S_mo_260421
