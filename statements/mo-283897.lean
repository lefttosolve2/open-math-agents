import Mathlib.Algebra.Module.Submodule.RestrictScalars
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Classification of quadratic submodules in `ℂ[[t]]`

Source: https://mathoverflow.net/questions/283897 (CC BY-SA).

Let `R = ℂ[[t]]` be the ring of formal power series with complex coefficients, let `M` be a
finite-rank free `R`-module, and let `Q` be a regular (unimodular) quadratic form on `M`.
Following the explicit assumption stated in the source question, we classify all saturated
submodules `N ≤ M` (those with `M ⧸ N` torsion-free), without assuming that `N / (t)` is
non-degenerate as a quadratic space over `ℂ`, into orbits under the orthogonal group `O(Q)`
and the special orthogonal group `SO(Q)`:

1. Every saturated submodule `N` has a unique Jordan orthogonal type `(m₀, exps, z)` over `R`,
   where `Q|_N` admits an orthogonal basis with `m₀` entries equal to `1`, positive exponents
   `exps` (sorted weakly increasing, giving diagonal entries `t^a`), and `z` entries equal to `0`.
2. A triple `(m₀, exps, z)` is realized by a saturated submodule `N ≤ M` if and only if `exps` is
   weakly increasing with all entries `≥ 1` and `m₀ + 2 * (exps.length + z) ≤ rank M`.
3. Two saturated submodules lie in the same `O(Q)`-orbit iff they share the same Jordan type.
4. Each realizable `O(Q)`-orbit is a single `SO(Q)`-orbit unless `m₀ = 0`, `rank M > 0`, and
   `2 * (exps.length + z) = rank M` (i.e., `N / (t)` is a maximal totally isotropic subspace of
   `M / (t)`), in which case it splits into exactly two `SO(Q)`-orbits.
5. In the splitting case, two saturated submodules `N₁, N₂` of type `(0, exps, z)` lie in the same
   `SO(Q)`-orbit iff `(exps.length + z) - dim_ℂ ((N₁ / (t)) ∩ (N₂ / (t)))` is even.
-/

namespace OMA.S_mo_283897

universe u

/-- The ring of formal power series `ℂ[[t]]`. -/
abbrev R : Type := PowerSeries ℂ

/-- A quadratic form `Q` on `M` is regular (unimodular) if its polar bilinear form induces a
bijection `M → Dual R M` (equivalently `associated Q` is unimodular, as `2` is a unit in `R`). -/
def IsRegular {M : Type u} [AddCommGroup M] [Module R M] (Q : QuadraticForm R M) : Prop :=
  Function.Bijective Q.polarBilin

/-- A submodule `N ≤ M` is saturated (primitive) if `M ⧸ N` is torsion-free over `ℂ[[t]]`. -/
def IsSaturated {M : Type u} [AddCommGroup M] [Module R M] (N : Submodule R M) : Prop :=
  Module.IsTorsionFree R (M ⧸ N)

/-- An `R`-linear automorphism preserving `Q` (element of `O(Q)`). -/
def IsOrthogonal {M : Type u} [AddCommGroup M] [Module R M]
    (Q : QuadraticForm R M) (g : M ≃ₗ[R] M) : Prop :=
  ∀ x : M, Q (g x) = Q x

/-- An `R`-linear automorphism preserving `Q` with determinant `1` (element of `SO(Q)`). -/
def IsSpecialOrthogonal {M : Type u} [AddCommGroup M] [Module R M]
    (Q : QuadraticForm R M) (g : M ≃ₗ[R] M) : Prop :=
  IsOrthogonal Q g ∧ LinearMap.det g.toLinearMap = 1

/-- Two submodules lie in the same `O(Q)`-orbit. -/
def SameOOrbit {M : Type u} [AddCommGroup M] [Module R M]
    (Q : QuadraticForm R M) (N₁ N₂ : Submodule R M) : Prop :=
  ∃ g : M ≃ₗ[R] M, IsOrthogonal Q g ∧ N₁.map g.toLinearMap = N₂

/-- Two submodules lie in the same `SO(Q)`-orbit. -/
def SameSOOrbit {M : Type u} [AddCommGroup M] [Module R M]
    (Q : QuadraticForm R M) (N₁ N₂ : Submodule R M) : Prop :=
  ∃ g : M ≃ₗ[R] M, IsSpecialOrthogonal Q g ∧ N₁.map g.toLinearMap = N₂

/-- Index type for a Jordan orthogonal basis of size `m₀ + k + z`. -/
abbrev JordanIndex (m₀ k z : ℕ) : Type :=
  Fin m₀ ⊕ Fin k ⊕ Fin z

/-- Canonical diagonal values `(1, ..., 1, t^{a₁}, ..., t^{aₖ}, 0, ..., 0)` over `ℂ[[t]]`. -/
noncomputable def jordanDiag (m₀ : ℕ) (exps : List ℕ) (z : ℕ) :
    JordanIndex m₀ exps.length z → R
  | Sum.inl _ => 1
  | Sum.inr (Sum.inl i) => PowerSeries.X ^ exps.get i
  | Sum.inr (Sum.inr _) => 0

/-- Admissibility of a Jordan type `(m₀, exps, z)` inside a free module of rank `n`. -/
def ValidJordanType (n m₀ : ℕ) (exps : List ℕ) (z : ℕ) : Prop :=
  exps.Pairwise (· ≤ ·) ∧ (∀ a ∈ exps, 1 ≤ a) ∧ m₀ + 2 * (exps.length + z) ≤ n

/-- Whether `Q` restricted to `N` has Jordan orthogonal type `(m₀, exps, z)`. -/
def HasJordanType {M : Type u} [AddCommGroup M] [Module R M]
    (Q : QuadraticForm R M) (N : Submodule R M)
    (m₀ : ℕ) (exps : List ℕ) (z : ℕ) : Prop :=
  exps.Pairwise (· ≤ ·) ∧ (∀ a ∈ exps, 1 ≤ a) ∧
    ∃ b : Module.Basis (JordanIndex m₀ exps.length z) R N,
      (∀ i, Q (b i : M) = jordanDiag m₀ exps z i) ∧
      (∀ i j, i ≠ j → Q.polarBilin (b i : M) (b j : M) = 0)

/-- The submodule `t M = (t) • M` of `M`. -/
noncomputable def tMul (M : Type u) [AddCommGroup M] [Module R M] : Submodule R M :=
  Ideal.span ({PowerSeries.X} : Set R) • (⊤ : Submodule R M)

/-- The image `N / (t) ⊆ M / (t)` viewed as a `ℂ`-subspace of `M / tM`. -/
noncomputable def modT {M : Type u} [AddCommGroup M] [Module R M] (N : Submodule R M) :
    Submodule ℂ (RestrictScalars ℂ R (M ⧸ tMul M)) where
  carrier := (RestrictScalars.addEquiv ℂ R (M ⧸ tMul M)) ⁻¹'
    (N.map (tMul M).mkQ : Set (M ⧸ tMul M))
  add_mem' := fun ha hb => (N.map (tMul M).mkQ).add_mem ha hb
  zero_mem' := (N.map (tMul M).mkQ).zero_mem
  smul_mem' := fun c _ hx => (N.map (tMul M).mkQ).smul_mem (algebraMap ℂ R c) hx

/-- Complete classification of `O(Q)`-orbits and `SO(Q)`-orbits on saturated submodules `N ≤ M`
of a finite-rank free module `M` over `ℂ[[t]]` equipped with a regular quadratic form `Q`. -/
theorem main :
    ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
      (Q : QuadraticForm R M), IsRegular Q →
      (∀ N : Submodule R M, IsSaturated N →
        ∃! t : ℕ × List ℕ × ℕ, HasJordanType Q N t.1 t.2.1 t.2.2) ∧
      (∀ (m₀ : ℕ) (exps : List ℕ) (z : ℕ),
        (∃ N : Submodule R M, IsSaturated N ∧ HasJordanType Q N m₀ exps z) ↔
          ValidJordanType (Module.finrank R M) m₀ exps z) ∧
      (∀ N₁ N₂ : Submodule R M, IsSaturated N₁ → IsSaturated N₂ →
        (SameOOrbit Q N₁ N₂ ↔
          ∃ m₀ exps z, HasJordanType Q N₁ m₀ exps z ∧ HasJordanType Q N₂ m₀ exps z)) ∧
      (∀ (m₀ : ℕ) (exps : List ℕ) (z : ℕ),
        ValidJordanType (Module.finrank R M) m₀ exps z →
        (¬ (m₀ = 0 ∧ 2 * (exps.length + z) = Module.finrank R M ∧ 0 < Module.finrank R M) →
          ∀ N₁ N₂ : Submodule R M, IsSaturated N₁ → IsSaturated N₂ →
            HasJordanType Q N₁ m₀ exps z → HasJordanType Q N₂ m₀ exps z →
              SameSOOrbit Q N₁ N₂) ∧
        ((m₀ = 0 ∧ 2 * (exps.length + z) = Module.finrank R M ∧ 0 < Module.finrank R M) →
          (∃ N₁ N₂ : Submodule R M,
            IsSaturated N₁ ∧ HasJordanType Q N₁ m₀ exps z ∧
            IsSaturated N₂ ∧ HasJordanType Q N₂ m₀ exps z ∧
            ¬ SameSOOrbit Q N₁ N₂ ∧
            ∀ N : Submodule R M, IsSaturated N → HasJordanType Q N m₀ exps z →
              SameSOOrbit Q N N₁ ∨ SameSOOrbit Q N N₂) ∧
          (∀ N₁ N₂ : Submodule R M, IsSaturated N₁ → IsSaturated N₂ →
            HasJordanType Q N₁ m₀ exps z → HasJordanType Q N₂ m₀ exps z →
              (SameSOOrbit Q N₁ N₂ ↔
                Even (exps.length + z - Module.finrank ℂ ↥(modT N₁ ⊓ modT N₂)))))) := by
  sorry

end OMA.S_mo_283897
