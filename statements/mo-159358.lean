import Mathlib
/-! # On restriction to centralizers of all elements in group cohomology
https://mathoverflow.net/questions/159358

Use conjugacy-class coordinates on the invariant sum: a family is specified
by its values at representatives, since inner conjugations induce the identity
on cohomology with trivial coefficients. Separate the identity representative,
whose centralizer is G, from the remaining classes.
-/
namespace OMA.S_mo_159358
noncomputable section
open CategoryTheory
abbrev H (G : Type) [Group G] (n : ℕ) := groupCohomology (Rep.trivial ℤ G ℤ) n
abbrev Others (G : Type) [Group G] := {c : ConjClasses G // c ≠ ConjClasses.mk 1}
abbrev Z {G : Type} [Group G] (c : Others G) := Subgroup.centralizer ({Quotient.out c.val} : Set G)
abbrev Rest (G : Type) [Group G] (n : ℕ) := (c : Others G) → H (Z c) n
noncomputable def restrict (G : Type) [Group G] (n : ℕ) : H G n →+ Rest G n :=
  AddMonoidHom.pi fun c => (groupCohomology.map (Z c).subtype (eqToHom (by rfl)) n : H G n ⟶ H (Z c) n).hom.toAddMonoidHom
noncomputable def total (G : Type) [Group G] (n : ℕ) := (AddMonoidHom.id (H G n)).prod (restrict G n)
theorem main : ∀ (G : Type) [Group G] [Finite G] (n : ℕ),
    (total G n).ker = ⊥ ∧ Nonempty (((H G n × Rest G n) ⧸ (total G n).range) ≃+ Rest G n) := by sorry
end
end OMA.S_mo_159358
