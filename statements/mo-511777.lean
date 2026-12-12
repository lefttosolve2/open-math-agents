import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.Homology.DerivedCategory.Linear
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.RingQuot
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Finiteness.Defs

/-!
# Derived brick objects of cyclic Nakayama algebras

Source: https://mathoverflow.net/questions/511777 (YkMz).

Credit: @titxue

Question 1 asks for an open-ended classification. This file states the universal
assertion asked about in Question 2. It includes all `s ≥ 2` and `t ≥ 1`, in
particular the author's cases of interest `t ≤ s` and `t = s`.
-/

namespace OMA.S_mo_511777

open CategoryTheory
open scoped ModuleCat.Algebra

universe u w

noncomputable section

/-- A path generator is indexed by its starting vertex and its length. -/
abbrev pathGen (k : Type u) [Field k] {s t : ℕ} (p : Fin s × Fin t) :=
  FreeAlgebra.ι k p

/-- Presentation on the surviving paths. The length-zero paths sum to the unit.
Multiplication reads from left to right along the oriented cycle. -/
inductive PathRel (k : Type u) [Field k] (s t : ℕ) (ht : 1 ≤ t) :
    FreeAlgebra k (Fin s × Fin t) → FreeAlgebra k (Fin s × Fin t) → Prop where
  | unit : PathRel k s t ht 1 (∑ i : Fin s, pathGen k (i, ⟨0, ht⟩))
  | mul (p q : Fin s × Fin t) : PathRel k s t ht (pathGen k p * pathGen k q)
      (if h : (p.1.val + p.2.val) % s = q.1.val ∧ p.2.val + q.2.val < t then
        pathGen k (p.1, ⟨p.2.val + q.2.val, h.2⟩)
      else 0)

/-- The truncated path algebra `k C_s / J^t`, by generators and relations. -/
abbrev Nakayama (k : Type u) [Field k] (s t : ℕ) (ht : 1 ≤ t) :=
  RingQuot (PathRel k s t ht)

/-- The essential image of bounded complexes of finitely generated modules in
the derived category of all modules. For a finite-dimensional algebra this is
the usual fully faithful realization of the bounded derived category of finite modules. -/
def InBoundedFG {R : Type u} [Ring R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]
    (X : DerivedCategory (ModuleCat.{u} R)) : Prop :=
  ∃ (K : CochainComplex (ModuleCat.{u} R) ℤ) (a b : ℤ),
    K.IsStrictlyGE a ∧ K.IsStrictlyLE b ∧ (∀ i, Module.Finite R (K.X i)) ∧
    Nonempty (X ≅ DerivedCategory.Q.obj K)

/-- The scalar action identifies the base field with the endomorphism algebra.
Injectivity also excludes the zero object. -/
def HasScalarEnd (k : Type u) [Field k] {C : Type*} [Category* C]
    [Preadditive C] [Linear k C] (X : C) : Prop :=
  Function.Bijective (algebraMap k (End X))

theorem main :
    ∀ (k : Type u) [Field k] [IsAlgClosed k] (s t : ℕ) (_ : 2 ≤ s) (ht : 1 ≤ t),
      let R := (Nakayama k s t ht)ᵐᵒᵖ
      letI := HasDerivedCategory.standard (ModuleCat.{u} R)
      ∀ X : DerivedCategory (ModuleCat.{u} R),
        InBoundedFG X → HasScalarEnd k X →
        (∀ (i : ℤ), i < 0 → ∀ f : X ⟶ X⟦i⟧, f = 0) →
        ∃ (M : ModuleCat.{u} R) (n : ℤ), Module.Finite R M ∧ HasScalarEnd k M ∧
          Nonempty (X ≅ ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj M)⟦n⟧) := by
  sorry

end

end OMA.S_mo_511777
