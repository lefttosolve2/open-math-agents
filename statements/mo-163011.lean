import Mathlib

/-!
# Homology of the fixed points of the singular complex of a G-space

https://mathoverflow.net/questions/163011

Cycle-level description of the norm comparison. The kernel and cokernel of the
canonical map from homology of invariant integral chains to invariant homology
are annihilated by the group order.
-/
namespace OMA.S_mo_163011
open CategoryTheory AlgebraicTopology
noncomputable abbrev chains := (singularChainComplexFunctor.{0} (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)
noncomputable abbrev act {G : Type} [Group G] {X : TopCat.{0}} (a : G →* End X) := (chains.mapEnd X).comp a

theorem main : ∀ (G : Type) [Group G] [Fintype G] (X : TopCat.{0}) (a : G →* End X) (n : ℕ),
    let C := chains.obj X
    let T := act a
    let fixed := fun (i : ℕ) (v : C.X i) => ∀ g : G, ((T g).f i).hom v = v
    let cycle := fun (v : C.X n) => ∀ j, (C.d n j).hom v = 0
    (∀ z : C.X n, cycle z → fixed n z → (∃ w : C.X (n+1), (C.d (n+1) n).hom w = z) →
      ∃ w : C.X (n+1), fixed (n+1) w ∧ (C.d (n+1) n).hom w = Fintype.card G • z) ∧
    (∀ z : C.X n, cycle z → (∀ g : G, ∃ w : C.X (n+1), (C.d (n+1) n).hom w = ((T g).f n).hom z - z) →
      ∃ y : C.X n, cycle y ∧ fixed n y ∧ ∃ w : C.X (n+1), (C.d (n+1) n).hom w = y - Fintype.card G • z) := by sorry
end OMA.S_mo_163011
