import Mathlib.GroupTheory.Perm.Sign
import Mathlib.SetTheory.Cardinal.Finite

/-!
# About the saturation of the Littlewood Richardson coefficients for rational representations

Source: https://mathoverflow.net/questions/272454

The irreducible rational representations of `GL(n, ℂ)` are parametrized by weakly
decreasing integer weights. The polynomial representations have nonnegative weights.
The multiplicity of `Vγ` in `Vα ⊗ Vβ` is represented by the type A Steinberg
formula on the full integer weight lattice. The formula uses `(n-1, …, 0)` in
place of the half-sum of the positive roots, which differs by a constant vector
and gives the same arguments to the partition function.

Integral honeycombs are represented in their equivalent normalized hive coordinates
as in the appendix of Knutson and Tao, https://arxiv.org/abs/math/9807160.
The boundary differences are `α` along `(0,0)` to `(0,n)`, `β` along `(0,n)`
to `(n,n)`, and `γ` along `(0,0)` to `(n,n)`. The three rhombus conditions compare
the sum at the acute vertices to the sum at the obtuse vertices.

The question asks whether the given polynomial saturation theorem transfers to all
rational weights by twisting the two factors by powers of the determinant, and whether
the honeycomb counting rule extends as well. The two transfers are stated as equivalences
between the polynomial and rational versions for each positive rank. The final clause
gives multiplicity invariance and a bijection of hives under every compatible twist,
including negative powers. The polynomial theorems serve as inputs to the transfers.
-/

namespace OMA.S_mo_272454

open scoped BigOperators

abbrev Weight (n : ℕ) := Fin n → ℤ

def Polynomial {n : ℕ} (w : Weight n) : Prop := ∀ k, 0 ≤ w k

/-- Tensoring with the `a`-th power of the determinant adds `a` to every coordinate. -/
def shift {n : ℕ} (a : ℤ) (w : Weight n) : Weight n := fun k => w k + a

def stretch {n : ℕ} (N : ℕ) (w : Weight n) : Weight n := fun k => (N : ℤ) * w k

abbrev PositiveRoot (n : ℕ) := { r : Fin n × Fin n // r.1 < r.2 }

def root {n : ℕ} (r : PositiveRoot n) (k : Fin n) : ℤ :=
  (if k = r.val.1 then 1 else 0) - (if k = r.val.2 then 1 else 0)

/-- The number of nonnegative integral decompositions into positive roots. -/
noncomputable def kostantPartition {n : ℕ} (μ : Weight n) : ℕ :=
  Nat.card { m : PositiveRoot n → ℕ //
    ∀ k, (∑ r : PositiveRoot n, (m r : ℤ) * root r k) = μ k }

def rho {n : ℕ} (k : Fin n) : ℤ := (n : ℤ) - 1 - (k.val : ℤ)

/-- Steinberg's tensor product multiplicity formula for dominant `GL(n)` weights. -/
noncomputable def coefficient {n : ℕ} (α β γ : Weight n) : ℤ :=
  ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
    (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) *
      (kostantPartition (fun k => α (σ k) + rho (σ k) + β (τ k) + rho (τ k) -
        γ k - 2 * rho k) : ℤ)

/-- Normalized integral hives, with vertex coordinates `0 ≤ i ≤ j ≤ n`. -/
structure Hive {n : ℕ} (α β γ : Weight n) where
  label : (i j : ℕ) → i ≤ j → j ≤ n → ℤ
  normalized : label 0 0 (by omega) (by omega) = 0
  leftBoundary (k : ℕ) (hk : k < n) :
    label 0 (k + 1) (by omega) (by omega) - label 0 k (by omega) (by omega) = α ⟨k, hk⟩
  rightBoundary (k : ℕ) (hk : k < n) :
    label (k + 1) n (by omega) (by omega) - label k n (by omega) (by omega) = β ⟨k, hk⟩
  diagonalBoundary (k : ℕ) (hk : k < n) :
    label (k + 1) (k + 1) (by omega) (by omega) - label k k (by omega) (by omega) = γ ⟨k, hk⟩
  rhombusHorizontal (i j : ℕ) (hij : i < j) (hj : j < n) :
    label (i + 1) j (by omega) (by omega) + label i (j + 1) (by omega) (by omega) ≤
      label i j (by omega) (by omega) + label (i + 1) (j + 1) (by omega) (by omega)
  rhombusLeft (i j : ℕ) (hij : i ≤ j) (hj : j + 2 ≤ n) :
    label i j (by omega) (by omega) + label (i + 1) (j + 2) (by omega) (by omega) ≤
      label i (j + 1) (by omega) (by omega) + label (i + 1) (j + 1) (by omega) (by omega)
  rhombusRight (i j : ℕ) (hij : i < j) (hj : j < n) :
    label i j (by omega) (by omega) + label (i + 2) (j + 1) (by omega) (by omega) ≤
      label (i + 1) j (by omega) (by omega) + label (i + 1) (j + 1) (by omega) (by omega)

def SaturationFor {n : ℕ} (P : Weight n → Prop) : Prop :=
  ∀ (α β γ : Weight n), Antitone α → Antitone β → Antitone γ → P α → P β → P γ →
    ∀ (N : ℕ), 0 < N →
      (0 < coefficient α β γ ↔ 0 < coefficient (stretch N α) (stretch N β) (stretch N γ))

def HoneycombRuleFor {n : ℕ} (P : Weight n → Prop) : Prop :=
  ∀ (α β γ : Weight n), Antitone α → Antitone β → Antitone γ → P α → P β → P γ →
    ∃ m : ℕ, ENat.card (Hive α β γ) = m ∧ coefficient α β γ = m

theorem main :
    ∀ (n : ℕ), 0 < n →
      (SaturationFor (Polynomial (n := n)) ↔ SaturationFor (fun _ : Weight n => True)) ∧
      (HoneycombRuleFor (Polynomial (n := n)) ↔ HoneycombRuleFor (fun _ : Weight n => True)) ∧
      ∀ (α β γ : Weight n), Antitone α → Antitone β → Antitone γ → ∀ (a b : ℤ),
        coefficient (shift a α) (shift b β) (shift (a + b) γ) = coefficient α β γ ∧
        Nonempty (Hive α β γ ≃ Hive (shift a α) (shift b β) (shift (a + b) γ)) := by sorry

end OMA.S_mo_272454
