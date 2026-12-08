import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.Nonarchimedean.Basic

/-!
# Fixed vectors of generic and supercuspidal representations of GL(n, F)

Source: https://mathoverflow.net/questions/133615

Let `F` be a locally compact non-archimedean field with ring of integers `O_F` and maximal ideal
`p_F`. For `n >= 1` and `k : ℕ`, let `φ : GL(n, O_F) → GL(n, O_F / p_F^k)` be the reduction map
modulo `p_F^k`, and let `P_{n,k} = φ⁻¹(B)` be the preimage in `GL(n, O_F) ⊆ GL(n, F)` of the
standard Borel subgroup `B` of upper-triangular matrices in `GL(n, O_F / p_F^k)`.

For a smooth, admissible, irreducible generic complex representation `(π, V)` of `GL(n, F)` having
nonzero `P_{n,k}`-fixed vectors for some `k : ℕ`, let `u(π) = min {k ∈ ℕ | V^{P_{n,k}} ≠ 0}`.
This file formalizes both questions from the post:
- Question 1: Is `dim V^{P_{n, u(π)}} = 1` for every such generic representation?
- Question 2: Does `dim V^{P_{n, u(π)}} = 1` hold for every such supercuspidal representation?

The main statement asserts that at least one of Question 1 or Question 2 holds affirmatively; a
disproof refutes both simultaneously.
-/

namespace OMA.S_mo_133615

/-- Conditions making `(F, O)` a locally compact non-archimedean field with discrete valuation ring
of integers `O`, finite residue field `O / p_F`, and neighborhood basis of `0` given by powers of
the maximal ideal `p_F`. -/
def IsNonarchLocalFieldPair (F O : Type) [Field F] [TopologicalSpace F]
    [IsTopologicalDivisionRing F] [T2Space F] [LocallyCompactSpace F] [NonarchimedeanAddGroup F]
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O F]
    [IsFractionRing O F] : Prop :=
  IsCompact (Set.range (algebraMap O F)) ∧
  IsOpen (Set.range (algebraMap O F)) ∧
  Finite (O ⧸ IsLocalRing.maximalIdeal O) ∧
  ∀ U ∈ nhds (0 : F), ∃ m : ℕ,
    algebraMap O F '' ((IsLocalRing.maximalIdeal O ^ m : Ideal O) : Set O) ⊆ U

/-- The reduction homomorphism `φ : GL(n, O_F) →* GL(n, O_F / p_F^k)`. -/
noncomputable def reductionHom (O : Type) [CommRing O] [IsLocalRing O] (n k : ℕ) :
    GL (Fin n) O →* GL (Fin n) (O ⧸ IsLocalRing.maximalIdeal O ^ k) :=
  Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O ^ k))

/-- The canonical embedding `GL(n, O_F) →* GL(n, F)`. -/
def integralEmbed (F O : Type) [CommRing F] [CommRing O] [Algebra O F] (n : ℕ) :
    GL (Fin n) O →* GL (Fin n) F :=
  Matrix.GeneralLinearGroup.map (algebraMap O F)

/-- A matrix in `GL(n, R)` is upper-triangular (lies in the standard Borel subgroup `B`). -/
def isUpperTriangular {n : ℕ} {R : Type*} [CommRing R] (A : GL (Fin n) R) : Prop :=
  ∀ i j : Fin n, j < i → A.val i j = 0

/-- The congruence subgroup `P_{n,k} = φ⁻¹(B) ⊆ GL(n, O_F) ⊆ GL(n, F)` of integral invertible
matrices whose reduction modulo `p_F^k` is upper-triangular. -/
def borelCongruenceSet (F O : Type) [CommRing F] [CommRing O] [IsLocalRing O] [Algebra O F]
    (n k : ℕ) : Set (GL (Fin n) F) :=
  {g | ∃ A : GL (Fin n) O, integralEmbed F O n A = g ∧ isUpperTriangular (reductionHom O n k A)}

/-- The principal congruence subgroup `K_m = ker(GL(n, O_F) → GL(n, O_F / p_F^m))` inside
`GL(n, F)`. -/
def principalCongruenceSet (F O : Type) [CommRing F] [CommRing O] [IsLocalRing O] [Algebra O F]
    (n m : ℕ) : Set (GL (Fin n) F) :=
  {g | ∃ A : GL (Fin n) O, integralEmbed F O n A = g ∧ reductionHom O n m A = 1}

/-- The `ℂ`-subspace `V^S` of vectors fixed by every element of `S ⊆ GL(n, F)`. -/
def fixedSubspace {F : Type} [CommRing F] {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : GL (Fin n) F →* (V →ₗ[ℂ] V)) (S : Set (GL (Fin n) F)) : Submodule ℂ V where
  carrier := {v | ∀ g ∈ S, π g v = v}
  add_mem' {u v} hu hv g hg := (map_add (π g) u v).trans (congrArg₂ (· + ·) (hu g hg) (hv g hg))
  zero_mem' g _ := map_zero (π g)
  smul_mem' c {v} hv g hg := (map_smul (π g) c v).trans (congrArg (c • ·) (hv g hg))

/-- A representation `π` of `GL(n, F)` is smooth if every vector is fixed by some principal
congruence subgroup `K_m`. -/
def IsSmooth {F : Type} (O : Type) [CommRing F] [CommRing O] [IsLocalRing O] [Algebra O F]
    {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : GL (Fin n) F →* (V →ₗ[ℂ] V)) : Prop :=
  ∀ v : V, ∃ m : ℕ, ∀ g ∈ principalCongruenceSet F O n m, π g v = v

/-- A representation `π` of `GL(n, F)` is admissible if `V^{K_m}` is finite-dimensional over `ℂ`
for every `m : ℕ`. -/
def IsAdmissible {F : Type} (O : Type) [CommRing F] [CommRing O] [IsLocalRing O] [Algebra O F]
    {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : GL (Fin n) F →* (V →ₗ[ℂ] V)) : Prop :=
  ∀ m : ℕ, Module.Finite ℂ (fixedSubspace π (principalCongruenceSet F O n m))

/-- A representation `π` of `GL(n, F)` is irreducible if `V` is nontrivial and has no proper
nonzero `GL(n, F)`-invariant `ℂ`-subspace. -/
def IsIrreducible {F : Type} [CommRing F] {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : GL (Fin n) F →* (V →ₗ[ℂ] V)) : Prop :=
  Nontrivial V ∧ ∀ W : Submodule ℂ V,
    (∀ g : GL (Fin n) F, ∀ v ∈ W, π g v ∈ W) → W = ⊥ ∨ W = ⊤

/-- The upper unitriangular subgroup `U_n(F) ⊆ GL(n, F)`. -/
def upperUnipotentSet (F : Type) [CommRing F] (n : ℕ) : Set (GL (Fin n) F) :=
  {u | (∀ i : Fin n, u.val i i = 1) ∧ (∀ i j : Fin n, j < i → u.val i j = 0)}

/-- A nontrivial smooth additive character `ψ : F → ℂˣ` (trivial on some `p_F^m`). -/
def IsSmoothAdditiveChar (F O : Type) [CommRing F] [CommRing O] [IsLocalRing O] [Algebra O F]
    (ψ : F → ℂ) : Prop :=
  ψ 0 = 1 ∧ (∀ x y : F, ψ (x + y) = ψ x * ψ y) ∧ (∃ x : F, ψ x ≠ 1) ∧
    ∃ m : ℕ, ∀ a : O, a ∈ IsLocalRing.maximalIdeal O ^ m → ψ (algebraMap O F a) = 1

/-- A representation `(π, V)` of `GL(n, F)` is generic if it admits a nonzero Whittaker functional
with respect to the standard nondegenerate character `u ↦ ∏ ψ(u_{i, i+1})` of `U_n(F)`. -/
def IsGeneric {F : Type} (O : Type) [CommRing F] [CommRing O] [IsLocalRing O] [Algebra O F]
    {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : GL (Fin n) F →* (V →ₗ[ℂ] V)) : Prop :=
  ∃ ψ : F → ℂ, IsSmoothAdditiveChar F O ψ ∧
    ∃ Λ : V →ₗ[ℂ] ℂ, Λ ≠ 0 ∧
      ∀ u ∈ upperUnipotentSet F n, ∀ v : V,
        Λ (π u v) =
          (∏ i : Fin (n - 1),
            ψ (u.val ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩
              ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩)) * Λ v

/-- A linear functional `ℓ : V →ₗ[ℂ] ℂ` is smooth if it is invariant under some `K_m`. -/
def IsSmoothFunctional {F : Type} (O : Type) [CommRing F] [CommRing O] [IsLocalRing O]
    [Algebra O F] {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : GL (Fin n) F →* (V →ₗ[ℂ] V)) (ℓ : V →ₗ[ℂ] ℂ) : Prop :=
  ∃ m : ℕ, ∀ g ∈ principalCongruenceSet F O n m, ∀ v : V, ℓ (π g v) = ℓ v

/-- Matrix coefficients `g ↦ ℓ(π(g) v)` are compactly supported modulo the center `Fˣ · I_n`
(equivalently, supported on finitely many `Fˣ · s · GL(n, O_F)` cosets). -/
def HasCompactSupportModCenter {F : Type} (O : Type) [Field F] [CommRing O] [IsLocalRing O]
    [Algebra O F] {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : GL (Fin n) F →* (V →ₗ[ℂ] V)) : Prop :=
  ∀ (v : V) (ℓ : V →ₗ[ℂ] ℂ), IsSmoothFunctional O π ℓ →
    ∃ S : Finset (GL (Fin n) F), ∀ g : GL (Fin n) F, ℓ (π g v) ≠ 0 →
      ∃ z : Fˣ, ∃ s ∈ S, ∃ k : GL (Fin n) O,
        g.val = (z : F) • (s.val * (integralEmbed F O n k).val)

/-- The unipotent radical `N_{r, n-r}(F)` of the maximal standard parabolic subgroup of block
sizes `(r, n - r)`. -/
def parabolicUnipotentSet (F : Type) [CommRing F] (n r : ℕ) : Set (GL (Fin n) F) :=
  {u | (∀ i : Fin n, u.val i i = 1) ∧
    (∀ i j : Fin n, i ≠ j → ¬(i.val < r ∧ r ≤ j.val) → u.val i j = 0)}

/-- Every proper maximal standard parabolic Jacquet module vanishes: `V = V(N_{r, n-r})`. -/
def HasZeroJacquetModules {F : Type} [CommRing F] {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : GL (Fin n) F →* (V →ₗ[ℂ] V)) : Prop :=
  ∀ r : ℕ, 0 < r → r < n →
    Submodule.span ℂ {w : V | ∃ u ∈ parabolicUnipotentSet F n r, ∃ v : V, w = π u v - v} = ⊤

/-- A representation `π` of `GL(n, F)` is supercuspidal if it has compactly supported smooth matrix
coefficients modulo the center and vanishing Jacquet modules along all proper standard parabolic
subgroups. -/
def IsSupercuspidal {F : Type} (O : Type) [Field F] [CommRing O] [IsLocalRing O] [Algebra O F]
    {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : GL (Fin n) F →* (V →ₗ[ℂ] V)) : Prop :=
  HasCompactSupportModCenter O π ∧ HasZeroJacquetModules π

/-- Multiplicity-one property at the minimal level `u(π) = min {k | V^{P_{n,k}} ≠ 0}`. -/
def HasUniqueMinimalBorelFixed {F : Type} (O : Type) [CommRing F] [CommRing O] [IsLocalRing O]
    [Algebra O F] {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : GL (Fin n) F →* (V →ₗ[ℂ] V)) : Prop :=
  ∀ u : ℕ, fixedSubspace π (borelCongruenceSet F O n u) ≠ ⊥ →
    (∀ k : ℕ, k < u → fixedSubspace π (borelCongruenceSet F O n k) = ⊥) →
    Module.finrank ℂ (fixedSubspace π (borelCongruenceSet F O n u)) = 1

/-- Question 1 of MathOverflow 133615: for every smooth, admissible, irreducible generic complex
representation `(π, V)` of `GL(n, F)` possessing a nonzero `P_{n,k}`-fixed vector for some `k`,
is `dim V^{P_{n, u(π)}} = 1`? -/
def Question1 : Prop :=
  ∀ (F O : Type) [Field F] [TopologicalSpace F] [IsTopologicalDivisionRing F] [T2Space F]
    [LocallyCompactSpace F] [NonarchimedeanAddGroup F] [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra O F] [IsFractionRing O F],
    IsNonarchLocalFieldPair F O →
    ∀ n : ℕ, 1 ≤ n →
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (π : GL (Fin n) F →* (V →ₗ[ℂ] V)),
        IsSmooth O π → IsAdmissible O π → IsIrreducible π → IsGeneric O π →
        (∃ k : ℕ, fixedSubspace π (borelCongruenceSet F O n k) ≠ ⊥) →
        HasUniqueMinimalBorelFixed O π

/-- Question 2 of MathOverflow 133615: does `dim V^{P_{n, u(π)}} = 1` hold for every smooth,
admissible, irreducible, generic supercuspidal complex representation `(π, V)` of `GL(n, F)`
possessing a nonzero `P_{n,k}`-fixed vector for some `k`? -/
def Question2 : Prop :=
  ∀ (F O : Type) [Field F] [TopologicalSpace F] [IsTopologicalDivisionRing F] [T2Space F]
    [LocallyCompactSpace F] [NonarchimedeanAddGroup F] [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra O F] [IsFractionRing O F],
    IsNonarchLocalFieldPair F O →
    ∀ n : ℕ, 1 ≤ n →
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (π : GL (Fin n) F →* (V →ₗ[ℂ] V)),
        IsSmooth O π → IsAdmissible O π → IsIrreducible π → IsGeneric O π →
        IsSupercuspidal O π →
        (∃ k : ℕ, fixedSubspace π (borelCongruenceSet F O n k) ≠ ⊥) →
        HasUniqueMinimalBorelFixed O π

/-- Main conjecture encoding Questions 1 and 2 of MathOverflow 133615: at least one of the two
multiplicity-one statements holds. -/
theorem main : Question1 ∨ Question2 := by
  sorry

end OMA.S_mo_133615
