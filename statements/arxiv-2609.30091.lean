import Mathlib

/-!
# Reduced modules for comparable inverse families of ideals
Proposition 2.4 of “Reduced and coreduced modules with respect to inverse
families of ideals”. If two inverse families share a greatest member, and
one is cofinal below the other, reducedness transfers and their torsion sets
coincide with the annihilator of the greatest member. The proof needs only
these order properties, not the other inverse-family axioms.
Source: https://arxiv.org/abs/2609.30091, Proposition 2.4
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_arxiv_2609_30091

def killed {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (I : Ideal R) (m : M) : Prop := ∀ r ∈ I, r • m = 0

def reduced {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (F : Set (Ideal R)) (L : Ideal R) : Prop :=
  ∀ I ∈ F, ∀ m : M, killed I m → killed L m

def torsion {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (F : Set (Ideal R)) : Set M := {m | ∃ I ∈ F, killed I m}

theorem main : ∀ (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    (F₁ F₂ : Set (Ideal R)) (L : Ideal R),
    L ∈ F₁ → L ∈ F₂ → (∀ I ∈ F₁, I ≤ L) → (∀ I ∈ F₂, I ≤ L) →
    ((∀ J ∈ F₂, ∃ I ∈ F₁, I ≤ J) → reduced (M := M) F₁ L →
      reduced (M := M) F₂ L ∧ torsion (M := M) F₁ = torsion (M := M) F₂ ∧ torsion (M := M) F₁ = {m | killed L m}) ∧
    ((∀ I ∈ F₁, ∃ J ∈ F₂, J ≤ I) → reduced (M := M) F₂ L →
      reduced (M := M) F₁ L ∧ torsion (M := M) F₁ = torsion (M := M) F₂ ∧ torsion (M := M) F₂ = {m | killed L m}) := by sorry

end OMA.S_arxiv_2609_30091