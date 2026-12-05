import Mathlib
/-! # Stalks of limit sheaves
https://mathoverflow.net/questions/378032

A precise sufficient condition is given: countable intersections of neighborhoods
at a point remain neighborhoods. Under this condition, compatible germs in a
tower of sheaves are represented by compatible local sections, and two such
representations are equal exactly when all their germs agree.
-/
namespace OMA.S_mo_378032
open CategoryTheory TopologicalSpace Opposite
abbrev AbSheaf (X : TopCat.{0}) := TopCat.Sheaf AddCommGrpCat.{0} X
abbrev P {X : TopCat.{0}} (F : AbSheaf X) := F.presheaf
abbrev Sec {X : TopCat.{0}} (F : AbSheaf X) (U : Opens X) := (P F).obj (op U)
abbrev Germ {X : TopCat.{0}} (F : AbSheaf X) (x : X) := ToType ((P F).stalk x)
structure LocalFamily {X : TopCat.{0}} (F : ℕ → AbSheaf X) (d : ∀ n, F (n+1) ⟶ F n) (x : X) where
  U : Opens X
  hx : x ∈ U
  s : ∀ n, Sec (F n) U
  compat : ∀ n, ConcreteCategory.hom ((d n).hom.app (op U)) (s (n+1)) = s n

def Agree {X : TopCat.{0}} {F : ℕ → AbSheaf X} {d : ∀ n, F (n+1) ⟶ F n} {x : X} (a b : LocalFamily F d x) : Prop := ∃ (W : Opens X) (_ : x ∈ W) (ha : W ≤ a.U) (hb : W ≤ b.U), ∀ n, ConcreteCategory.hom ((P (F n)).map (homOfLE ha).op) (a.s n) = ConcreteCategory.hom ((P (F n)).map (homOfLE hb).op) (b.s n)

theorem main : ∀ (X : TopCat.{0}) (x : X),
    (∀ U : ℕ → Opens X, (∀ n, x ∈ U n) → ∃ W : Opens X, x ∈ W ∧ ∀ n, W ≤ U n) →
    ∀ (F : ℕ → AbSheaf X) (d : ∀ n, F (n+1) ⟶ F n),
    (∀ a b : LocalFamily F d x, Agree a b ↔ ∀ n, ConcreteCategory.hom ((P (F n)).germ a.U x a.hx) (a.s n) = ConcreteCategory.hom ((P (F n)).germ b.U x b.hx) (b.s n)) ∧
    (∀ g : ∀ n, Germ (F n) x, (∀ n, ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map (d n).hom) (g (n+1)) = g n) → ∃ a : LocalFamily F d x, ∀ n, ConcreteCategory.hom ((P (F n)).germ a.U x a.hx) (a.s n) = g n) := by sorry
end OMA.S_mo_378032
