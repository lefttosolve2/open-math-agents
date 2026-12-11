import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Basic

namespace OMA.S_mo_272476

open CategoryTheory Representation

universe u

variable {k G : Type u} [Field k] [Group G]

noncomputable abbrev sumRep (A B : Rep.{u} k G) : Rep.{u} k G := Rep.of (A.ρ.prod B.ρ)

noncomputable abbrev dualTensorRep (A : Rep.{u} k G) : Rep.{u} k G :=
  Rep.of (X := TensorProduct k (Module.Dual k A) A) (tprod A.ρ.dual A.ρ)

def Indecomp (A : Rep.{u} k G) : Prop :=
  Nontrivial A ∧ ∀ (B C : Rep.{u} k G), Nonempty (A ≅ sumRep B C) →
    Subsingleton B ∨ Subsingleton C

/- The decomposition question of mayer_vietoris,
   https://mathoverflow.net/questions/272476, with the stronger modular conclusion from Geoff Robinson's comments
   and Josh Hunt's answer.
   Reference for the decomposition: Carlson, Mazza and Thévenaz,
   https://www.sciencedirect.com/science/article/pii/S002186931300046X.
   The proof uses Mathlib's equivalence of the dual tensor product with
   the conjugation representation. Projectivity in Rep comes from the
   equivalence with modules over the group algebra. -/
theorem main :
    ∀ {k G : Type u} [Field k] [Group G] [Fintype G],
    ∀ (M : Rep.{u} k G) [FiniteDimensional k M] (Q : Rep.{u} k G),
    Projective Q →
    Nonempty (dualTensorRep M ≅ sumRep (Rep.trivial k G k) Q) →
    ∃ U P : Rep.{u} k G, Indecomp U ∧ Projective P ∧
      Nonempty (M ≅ sumRep U P) ∧ (¬ Projective U ↔ (Fintype.card G : k) = 0) ∧
      ((Fintype.card G : k) = 0 → ∀ V R : Rep.{u} k G, Indecomp V → Projective R →
        Nonempty (M ≅ sumRep V R) → Nonempty (U ≅ V)) := by
  sorry

end OMA.S_mo_272476
