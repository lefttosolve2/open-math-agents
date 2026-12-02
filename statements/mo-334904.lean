import Mathlib
/-! # Amenability of the group of outer automorphisms of a connected compact Lie group
https://mathoverflow.net/questions/334904

Counterexample to Question C: for the two-dimensional torus the smooth outer
 automorphism group in the question is the discrete group GL₂(ℤ).
-/
namespace OMA.S_mo_334904
abbrev Γ := (Matrix (Fin 2) (Fin 2) ℤ)ˣ
def Amenable (G : Type*) [Group G] : Prop :=
  ∃ m : Set G → ℝ, m Set.univ = 1 ∧ (∀ S, 0 ≤ m S) ∧
    (∀ A B, Disjoint A B → m (A ∪ B) = m A + m B) ∧
    ∀ g : G, ∀ S, m ((g * ·) '' S) = m S

theorem main : ¬ Amenable Γ := by sorry
end OMA.S_mo_334904
