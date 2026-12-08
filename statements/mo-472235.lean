import Mathlib

/-!
# Explicit proof that k[x]/(x^n) is not derived discrete

Source: https://mathoverflow.net/questions/472235
Credit: @bufoproover

Let k be an algebraically closed field and let n be a natural number with n ≥ 3.
Set A = k[x]/(x^n). Is there an explicit family witnessing that A is not
derived discrete?

The affirmative statement asks for a finitely supported vector d of natural
numbers indexed by ℤ and a family P indexed by ℕ, starting at zero. Each P i
is a bounded cochain complex of finite free A-modules, with differentials
raising degree by one. For every i and every j in ℤ, the cohomology H^j(P i)
is finite-dimensional over k and has dimension d j, using restriction of
scalars along the canonical map k → A.

The images of the complexes in the derived category must be pairwise
non-isomorphic and indecomposable. Indecomposable means nonzero and not
isomorphic to a direct sum of two nonzero objects. These conditions are
expressed in the derived category of all A-modules, in which the bounded
derived category of finite-dimensional A-modules is a full subcategory
closed under direct summands. No strict family is required.
-/

namespace OMA.S_mo_472235

open CategoryTheory CategoryTheory.Limits

def IsIndecomposableObject {C : Type*} [Category C] [HasZeroMorphisms C]
    (X : C) : Prop :=
  ¬ IsZero X ∧
    ∀ (Y Z : C) (b : BinaryBicone Y Z),
      Nonempty b.IsBilimit → Nonempty (X ≅ b.pt) → IsZero Y ∨ IsZero Z

noncomputable def HasFixedCohomologyFamily.{u} (k : Type u) [Field k] (n : ℕ) : Prop :=
  let I : Ideal (Polynomial k) := Ideal.span ({(Polynomial.X : Polynomial k) ^ n} :
    Set (Polynomial k))
  let A := Polynomial k ⧸ I
  letI := HasDerivedCategory.standard (ModuleCat.{u} A)
  let Q : CochainComplex (ModuleCat.{u} A) ℤ ⥤ DerivedCategory (ModuleCat.{u} A) :=
    DerivedCategory.Q
  let res : ModuleCat.{u} A ⥤ ModuleCat.{u} k :=
    ModuleCat.restrictScalars ((Ideal.Quotient.mk I).comp Polynomial.C)
  ∃ (d : ℤ →₀ ℕ) (P : ℕ → CochainComplex (ModuleCat.{u} A) ℤ),
    (∀ i, ∃ a b : ℤ,
      CochainComplex.IsStrictlyGE (P i) a ∧ CochainComplex.IsStrictlyLE (P i) b) ∧
    (∀ i j, Module.Free A ((P i).X j) ∧ Module.Finite A ((P i).X j)) ∧
    (∀ i j, Module.Finite k (res.obj ((P i).homology j)) ∧
      Module.finrank k (res.obj ((P i).homology j)) = d j) ∧
    (∀ i, IsIndecomposableObject (Q.obj (P i))) ∧
    (∀ i l, i ≠ l → ¬ Nonempty (Q.obj (P i) ≅ Q.obj (P l)))

theorem main : ∀ (k : Type*) [Field k] [IsAlgClosed k] (n : ℕ),
    3 ≤ n → HasFixedCohomologyFamily k n := by
  sorry

end OMA.S_mo_472235
