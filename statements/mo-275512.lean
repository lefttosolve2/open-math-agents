import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.CategoryTheory.Abelian.Projective.Dimension
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Euler form and tilting modules

Source: https://mathoverflow.net/questions/275512

Let `A` be a representation-finite hereditary algebra over a field `K`, and define the Euler form
on left `A`-modules by `f(M, N) := dim_K Ext¹_A(M, N) - dim_K Hom_A(M, N)`. If `A₁` and `A₂` are
two representation-finite hereditary finite-dimensional algebras over an algebraically closed field
`K` with the same underlying (unoriented Gabriel) quiver, does there exist a bijection between the
isomorphism classes of basic tilting modules of `A₁` and `A₂` preserving `f`?

Convention note: Following standard finite-dimensional algebra representation theory (e.g.
Assem-Simson-Skowronski), algebras are finite-dimensional over an algebraically closed field `K`,
so the underlying unoriented Gabriel quiver is determined by simple-module `Ext¹` dimensions and
left and right heredity coincide; basic tilting modules are finitely generated basic left modules
of projective dimension at most `1` with `Ext¹_A(T, T) = 0` and a short exact coresolution
`0 → A → T₀ → T₁ → 0` with `T₀, T₁ ∈ add(T)`.
-/

namespace OMA.S_mo_275512

open CategoryTheory CategoryTheory.Abelian

/-- The homological Euler form `f(M, N) = dim_K Ext¹_A(M, N) - dim_K Hom_A(M, N)` on left
`A`-modules over a `K`-algebra `A`. -/
noncomputable def eulerForm (K : Type) {A : Type} [Field K] [Ring A] [Algebra K A]
    (M N : ModuleCat.{0} A) : ℤ :=
  (Module.finrank K (Ext M N 1) : ℤ) - (Module.finrank K (M ⟶ N) : ℤ)

/-- `A` is (left) hereditary if every left ideal of `A` is projective as a left `A`-module. -/
def IsHereditaryRing (A : Type) [Ring A] : Prop :=
  ∀ I : Submodule A A, Module.Projective A I

/-- A left `A`-module `M` is indecomposable if it is nonzero and admits no nontrivial direct-sum
decomposition. -/
def IsIndecomposableMod {A : Type} [Ring A] (M : ModuleCat.{0} A) : Prop :=
  Nontrivial M ∧ ∀ U V : Submodule A M, IsCompl U V → U = ⊥ ∨ V = ⊥

/-- `A` is representation-finite if there are only finitely many isomorphism classes of finitely
generated indecomposable left `A`-modules. -/
def IsRepresentationFinite (A : Type) [Ring A] : Prop :=
  ∃ (m : ℕ) (U : Fin m → ModuleCat.{0} A),
    ∀ M : ModuleCat.{0} A, Module.Finite A M → IsIndecomposableMod M →
      ∃ i : Fin m, Nonempty (M ≅ U i)

/-- `S : Fin r → ModuleCat.{0} A` is a complete irredundant list of simple left `A`-modules. -/
def IsCompleteSimpleFamily (A : Type) [Ring A] (r : ℕ) (S : Fin r → ModuleCat.{0} A) : Prop :=
  (∀ i : Fin r, IsSimpleModule A (S i)) ∧
  (∀ i j : Fin r, Nonempty (S i ≅ S j) → i = j) ∧
  (∀ L : ModuleCat.{0} A, IsSimpleModule A L → ∃ i : Fin r, Nonempty (L ≅ S i))

/-- Two finite-dimensional algebras `A₁, A₂` over an algebraically closed field `K` have the same
underlying (unoriented Gabriel) quiver if there is a bijection between their isomorphism classes of
simple modules preserving the loop multiplicity `dim_K Ext¹(S_i, S_i)` at each vertex and the total
unoriented edge multiplicity `dim_K Ext¹(S_i, S_j) + dim_K Ext¹(S_j, S_i)` between distinct
vertices. -/
def HasSameUnderlyingQuiver (K A₁ A₂ : Type) [Field K]
    [Ring A₁] [Algebra K A₁] [Ring A₂] [Algebra K A₂] : Prop :=
  ∃ (r : ℕ) (S₁ : Fin r → ModuleCat.{0} A₁) (S₂ : Fin r → ModuleCat.{0} A₂),
    IsCompleteSimpleFamily A₁ r S₁ ∧
    IsCompleteSimpleFamily A₂ r S₂ ∧
    (∀ i : Fin r,
      Module.finrank K (Ext (S₁ i) (S₁ i) 1) = Module.finrank K (Ext (S₂ i) (S₂ i) 1)) ∧
    (∀ i j : Fin r, i ≠ j →
      Module.finrank K (Ext (S₁ i) (S₁ j) 1) + Module.finrank K (Ext (S₁ j) (S₁ i) 1) =
        Module.finrank K (Ext (S₂ i) (S₂ j) 1) + Module.finrank K (Ext (S₂ j) (S₂ i) 1))

/-- A left `A`-module `T` is basic if it decomposes as a finite direct sum of pairwise
non-isomorphic indecomposable left `A`-modules. -/
def IsBasicMod {A : Type} [Ring A] (T : ModuleCat.{0} A) : Prop :=
  ∃ (s : ℕ) (U : Fin s → ModuleCat.{0} A),
    (∀ i : Fin s, IsIndecomposableMod (U i)) ∧
    (∀ i j : Fin s, Nonempty (U i ≅ U j) → i = j) ∧
    Nonempty (T ≅ ModuleCat.of A (∀ i : Fin s, U i))

/-- `X` belongs to the additive closure `add(T)` if `X` is a direct summand of a finite direct sum
`T^m`. -/
def InAdd {A : Type} [Ring A] (T X : ModuleCat.{0} A) : Prop :=
  ∃ (m : ℕ) (Y : ModuleCat.{0} A),
    Nonempty (ModuleCat.of A (X × Y) ≅ ModuleCat.of A (Fin m → T))

/-- A finitely generated left `A`-module `T` is a basic tilting module if it is basic, has
projective dimension at most `1`, satisfies `Ext¹_A(T, T) = 0`, and admits a short exact sequence
`0 → A → T₀ → T₁ → 0` with `T₀, T₁ ∈ add(T)`. -/
def IsBasicTiltingMod {A : Type} [Ring A] (T : ModuleCat.{0} A) : Prop :=
  Module.Finite A T ∧
  IsBasicMod T ∧
  HasProjectiveDimensionLE T 1 ∧
  Subsingleton (Ext T T 1) ∧
  ∃ S : ShortComplex (ModuleCat.{0} A),
    S.ShortExact ∧
    Nonempty (S.X₁ ≅ ModuleCat.of A A) ∧
    InAdd T S.X₂ ∧
    InAdd T S.X₃

/-- Isomorphism equivalence relation on basic tilting left `A`-modules. -/
def basicTiltingSetoid (A : Type) [Ring A] :
    Setoid {T : ModuleCat.{0} A // IsBasicTiltingMod T} where
  r T₁ T₂ := Nonempty (T₁.1 ≅ T₂.1)
  iseqv := ⟨fun T => ⟨Iso.refl T.1⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩⟩

/-- The type of isomorphism classes of basic tilting left `A`-modules. -/
def BasicTiltingIsoClass (A : Type) [Ring A] : Type 1 :=
  Quotient (basicTiltingSetoid A)

/-- Does every pair of representation-finite hereditary finite-dimensional algebras over an
algebraically closed field with the same underlying quiver admit a bijection between isomorphism
classes of basic tilting modules preserving the Euler form? -/
theorem main :
    ∀ (K A₁ A₂ : Type) [Field K] [IsAlgClosed K]
      [Ring A₁] [Algebra K A₁] [FiniteDimensional K A₁]
      [Ring A₂] [Algebra K A₂] [FiniteDimensional K A₂],
      IsHereditaryRing A₁ →
      IsRepresentationFinite A₁ →
      IsHereditaryRing A₂ →
      IsRepresentationFinite A₂ →
      HasSameUnderlyingQuiver K A₁ A₂ →
      ∃ Φ : BasicTiltingIsoClass A₁ ≃ BasicTiltingIsoClass A₂,
        ∀ (M N : {T : ModuleCat.{0} A₁ // IsBasicTiltingMod T})
          (M' N' : {T : ModuleCat.{0} A₂ // IsBasicTiltingMod T}),
          Φ (Quotient.mk (basicTiltingSetoid A₁) M) =
            Quotient.mk (basicTiltingSetoid A₂) M' →
          Φ (Quotient.mk (basicTiltingSetoid A₁) N) =
            Quotient.mk (basicTiltingSetoid A₂) N' →
          eulerForm K M'.1 N'.1 = eulerForm K M.1 N.1 := by
  sorry

end OMA.S_mo_275512
