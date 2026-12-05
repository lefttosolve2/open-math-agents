import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.IsConnected

/-!
# Ordinary colimits can lose derived descent

Source: https://mathoverflow.net/questions/455781

Consider a constant diagram of one-object rational-linear categories with
endomorphism ring `ℚ`. Its indexing poset has two lower vertices, two upper
vertices, and all four relations from a lower vertex to an upper vertex.
Connectedness ensures that the ordinary colimit is the original category.
The proposed comparison sends a derived object to the constant descent datum.
The opposite poset is isomorphic to the poset by interchanging lower and upper
vertices. Its nerve has no nondegenerate simplices above dimension one, so
equivalence-valued edge data define an object of the homotopy limit. An
equivalence to constant data would induce a natural isomorphism in the ordinary
derived category. The theorem gives an obstruction to that isomorphism.
-/

namespace OMA.S_mo_455781

open CategoryTheory

/-- The four vertices of a poset whose nerve is a circle. -/
inductive Vertex where
  | lower : Bool → Vertex
  | upper : Bool → Vertex
  deriving DecidableEq

def leVertex : Vertex → Vertex → Prop
  | .lower i, .lower j => i = j
  | .upper i, .upper j => i = j
  | .lower _, .upper _ => True
  | .upper _, .lower _ => False

instance : PartialOrder Vertex where
  le := leVertex
  le_refl := by
    intro i
    cases i <;> rfl
  le_trans := by
    intro i j k hij hjk
    change leVertex i j at hij
    change leVertex j k at hjk
    cases i <;> cases j <;> cases k <;> simp_all [leVertex]
  le_antisymm := by
    intro i j hij hji
    change leVertex i j at hij
    change leVertex j i at hji
    cases i <;> cases j <;> simp_all [leVertex]

noncomputable instance : HasDerivedCategory (ModuleCat.{0} ℚ) :=
  HasDerivedCategory.standard _

abbrev D := DerivedCategory (ModuleCat.{0} ℚ)

/-- For this connected index the proposed comparison would have to be essentially
surjective onto locally constant derived diagrams. -/
theorem main :
    IsConnected Vertex →
    ∀ F : Vertex ⥤ D, (∀ {i j} (f : i ⟶ j), IsIso (F.map f)) →
      ∃ X : D, Nonempty (F ≅ (Functor.const Vertex).obj X) := by
  sorry

end OMA.S_mo_455781
