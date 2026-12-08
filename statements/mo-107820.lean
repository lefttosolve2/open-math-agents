import Mathlib

/-!
# homotopy pullbacks of tensor product chain complexes (towards Kunneth formula in diff cohomology)

Source: https://mathoverflow.net/questions/107820
Credit: @bufoproover

Given two diagrams of complexes A → C ← B and A′ → C′ ← B′, form their
pointwise tensor product diagram (A ⊗ A′) → (C ⊗ C′) ← (B ⊗ B′). The
source asks how to express its homotopy pullback, and especially its
homology, in terms of the two original homotopy pullbacks. The motivation
is a Künneth formula for ordinary differential cohomology, using a
pullback diagram involving forms with integral periods and real and
integral cohomology.

We use cochain complexes of abelian groups indexed by all integers, with
no boundedness or flatness restrictions, and the ordinary direct-sum
total tensor product over ℤ, not the derived tensor product. The two
arrows of the tensor diagram are the tensors of the corresponding
arrows. For arrows f and g, the homotopy pullback is modeled by the
mapping cocone of (f, −g) : A ⊕ B → C, equivalently the mapping cone
shifted by −1. Homology in degree n means cohomology in cochain degree n.

On the pullback-only reading, a solution would be a single assignment
taking the ordered pair of quasi-isomorphism classes of the original
homotopy pullbacks and an integer n, and returning an abelian group
isomorphic to the degree-n cohomology of the tensor diagram's homotopy
pullback, for every pair of diagrams and every n. No naturality is
required. The statement is that even this cohomology assignment does
not exist, so the two classes cannot determine the full homotopy
pullback either.
-/

namespace OMA.S_mo_107820

open CategoryTheory CategoryTheory.Limits

abbrev IntCochain := CochainComplex (ModuleCat.{0} ℤ) ℤ

noncomputable def homotopyPullback {A B C : IntCochain}
    (f : A ⟶ C) (g : B ⟶ C) : IntCochain :=
  CochainComplex.mappingCocone (biprod.desc f (-g))

noncomputable def sameQuasiIsoType (K L : IntCochain) : Prop :=
  letI := HasDerivedCategory.standard (ModuleCat.{0} ℤ)
  Nonempty (DerivedCategory.Q.obj K ≅ DerivedCategory.Q.obj L)

theorem main :
    ¬ ∃ F : Quot sameQuasiIsoType → Quot sameQuasiIsoType → ℤ → ModuleCat.{0} ℤ,
      ∀ (A B C A' B' C' : IntCochain)
        (f : A ⟶ C) (g : B ⟶ C) (f' : A' ⟶ C') (g' : B' ⟶ C') (n : ℤ),
        Nonempty
          (F (Quot.mk sameQuasiIsoType (homotopyPullback f g))
              (Quot.mk sameQuasiIsoType (homotopyPullback f' g')) n ≅
            (homotopyPullback (HomologicalComplex.tensorHom f f')
              (HomologicalComplex.tensorHom g g')).homology n) := by
  sorry

end OMA.S_mo_107820
