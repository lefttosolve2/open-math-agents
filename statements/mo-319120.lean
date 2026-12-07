import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Intermediate Jacobian of abelian varieties

Source: https://mathoverflow.net/questions/319120

For a `g`-dimensional complex abelian variety `A = ℂ^g / Λ` and `1 ≤ k ≤ g`, the `k`-th Griffiths
intermediate Jacobian of `A` is the compact complex torus
`J^k(A) = H^{2k-1}(A, ℂ) / (F^k H^{2k-1}(A, ℂ) + H^{2k-1}(A, ℤ))`,
where `H^m(A, ℂ)` is identified with the space of translation-invariant complex alternating
`m`-forms on `ℂ^g`, `F^k H^{2k-1}(A, ℂ) = ⨁_{p + q = 2k-1, p ≥ k} H^{p,q}(A)` is the `k`-th step
of the Hodge filtration, and `H^{2k-1}(A, ℤ)` is the subgroup of forms taking integer values on `Λ`.
By the Riemann–Lefschetz criterion, a complex torus `V / Λ` is a complex abelian variety if and
only if it admits a Riemann form.

Question: Is the intermediate Jacobian of an abelian variety again an abelian variety?
-/

namespace OMA.S_mo_319120

/-- A full lattice in a real vector space `V`: the `ℤ`-span of a finite `ℝ`-basis of `V`. -/
def IsFullLattice (V : Type*) [AddCommGroup V] [Module ℝ V] (Λ : AddSubgroup V) : Prop :=
  ∃ (n : ℕ) (b : Module.Basis (Fin n) ℝ V), Λ = AddSubgroup.closure (Set.range b)

/-- A Riemann form on a complex torus `V / Λ`: an alternating `ℝ`-bilinear form `E` on `V` taking
integer values on `Λ × Λ`, invariant under `Complex.I`, such that `(x, y) ↦ E (I • x) y` is
positive definite. -/
def IsRiemannForm (V : Type*) [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (Λ : AddSubgroup V) (E : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : Prop :=
  (∀ x : V, E x x = 0) ∧
  (∀ x ∈ Λ, ∀ y ∈ Λ, ∃ m : ℤ, E x y = (m : ℝ)) ∧
  (∀ x y : V, E (Complex.I • x) (Complex.I • y) = E x y) ∧
  (∀ x : V, x ≠ 0 → 0 < E (Complex.I • x) x)

/-- A complex torus `V / Λ` is a complex abelian variety if `Λ` is a full lattice in `V` and
`(V, Λ)` admits a Riemann form. -/
def IsComplexAbelianVariety (V : Type*) [AddCommGroup V] [Module ℂ V] [Module ℝ V]
    [IsScalarTower ℝ ℂ V] (Λ : AddSubgroup V) : Prop :=
  IsFullLattice V Λ ∧ ∃ E : V →ₗ[ℝ] V →ₗ[ℝ] ℝ, IsRiemannForm V Λ E

/-- Exterior product `α₀ ∧ ⋯ ∧ α_{m-1}` of `m` real-linear complex `1`-forms on `V`. -/
noncomputable def exteriorProduct (V : Type*) [AddCommGroup V] [Module ℝ V] {m : ℕ}
    (α : Fin m → (V →ₗ[ℝ] ℂ)) : V [⋀^Fin m]→ₗ[ℝ] ℂ :=
  MultilinearMap.alternatization ((MultilinearMap.mkPiAlgebraFin ℝ m ℂ).compLinearMap α)

/-- A real-linear form `φ : V →ₗ[ℝ] ℂ` has Hodge type `(1, 0)` if it is `ℂ`-linear. -/
def IsForm10 {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] (φ : V →ₗ[ℝ] ℂ) : Prop :=
  ∀ v : V, φ (Complex.I • v) = Complex.I * φ v

/-- A real-linear form `φ : V →ₗ[ℝ] ℂ` has Hodge type `(0, 1)` if it is `ℂ`-antilinear. -/
def IsForm01 {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] (φ : V →ₗ[ℝ] ℂ) : Prop :=
  ∀ v : V, φ (Complex.I • v) = -Complex.I * φ v

/-- The `k`-th step `F^k H^m(A, ℂ) = ⨁_{p + q = m, p ≥ k} H^{p,q}(A)` of the Hodge filtration on
`H^m(A, ℂ) ≅ Alt^m_ℝ(V, ℂ)`, spanned over `ℂ` by exterior products of `m` forms of types `(1, 0)`
and `(0, 1)` with at least `k` factors of type `(1, 0)`. -/
noncomputable def hodgeFiltration (V : Type*) [AddCommGroup V] [Module ℂ V] [Module ℝ V]
    [IsScalarTower ℝ ℂ V] (m k : ℕ) : Submodule ℂ (V [⋀^Fin m]→ₗ[ℝ] ℂ) :=
  Submodule.span ℂ
    {η | ∃ (α : Fin m → (V →ₗ[ℝ] ℂ)) (S : Finset (Fin m)),
      k ≤ S.card ∧ (∀ j ∈ S, IsForm10 (α j)) ∧ (∀ j ∉ S, IsForm01 (α j)) ∧
      η = exteriorProduct V α}

/-- A translation-invariant complex `m`-form on `V` represents an integral cohomology class in
`H^m(V / Λ, ℤ)` if it takes integer values on all `m`-tuples of elements of `Λ`. -/
def IsIntegralForm (V : Type*) [AddCommGroup V] [Module ℝ V] (Λ : AddSubgroup V) (m : ℕ)
    (η : V [⋀^Fin m]→ₗ[ℝ] ℂ) : Prop :=
  ∀ v : Fin m → V, (∀ j : Fin m, v j ∈ Λ) → ∃ z : ℤ, η v = (z : ℂ)

/-- The complex vector space `H^{2k-1}(A, ℂ) / F^k H^{2k-1}(A, ℂ)` underlying the `k`-th Griffiths
intermediate Jacobian `J^k(A)` of a complex torus `A = V / Λ`. -/
abbrev GriffithsJacobianSpace (V : Type*) [AddCommGroup V] [Module ℂ V] [Module ℝ V]
    [IsScalarTower ℝ ℂ V] (k : ℕ) : Type _ :=
  (V [⋀^Fin (2 * k - 1)]→ₗ[ℝ] ℂ) ⧸ hodgeFiltration V (2 * k - 1) k

/-- The lattice in `GriffithsJacobianSpace V k` formed by the image of `H^{2k-1}(A, ℤ)` under the
quotient projection `H^{2k-1}(A, ℂ) → H^{2k-1}(A, ℂ) / F^k H^{2k-1}(A, ℂ)`. -/
noncomputable def griffithsJacobianLattice (V : Type*) [AddCommGroup V] [Module ℂ V] [Module ℝ V]
    [IsScalarTower ℝ ℂ V] (Λ : AddSubgroup V) (k : ℕ) :
    AddSubgroup (GriffithsJacobianSpace V k) :=
  AddSubgroup.map
    (Submodule.mkQ (hodgeFiltration V (2 * k - 1) k)).toAddMonoidHom
    (AddSubgroup.closure {η | IsIntegralForm V Λ (2 * k - 1) η})

/-- Is every Griffiths intermediate Jacobian `J^k(A)` (`1 ≤ k ≤ g`) of a complex abelian variety
`A = ℂ^g / Λ` again a complex abelian variety? -/
theorem main :
    ∀ (g : ℕ) (Λ : AddSubgroup (Fin g → ℂ)),
      IsComplexAbelianVariety (Fin g → ℂ) Λ →
      ∀ k : ℕ, 1 ≤ k → k ≤ g →
        IsComplexAbelianVariety (GriffithsJacobianSpace (Fin g → ℂ) k)
          (griffithsJacobianLattice (Fin g → ℂ) Λ k) := by
  sorry

end OMA.S_mo_319120
