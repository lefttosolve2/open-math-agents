import Mathlib
/-! # Automorphisms of unipotent groups
https://mathoverflow.net/questions/245079

Obstruction to the first extension: take the product of two upper unitriangular
three-by-three groups over the complex numbers. The nonidentity element of the
constant group of order two (i.e. μ₂) interchanges the two factors. Even on
complex points no torus action by group automorphisms contains this involution.
-/
namespace OMA.S_mo_245079
abbrev H := ℂ × ℂ × ℂ
abbrev U := H × H
noncomputable def hm (a b : H) : H :=
  (a.1+b.1, a.2.1+b.2.1, a.2.2+b.2.2+a.1*b.2.1)
noncomputable def mulU (a b : U) : U := (hm a.1 b.1, hm a.2 b.2)
theorem main : ¬ ∃ (n : ℕ) (ρ : (Fin n → ℂˣ) →* Equiv.Perm U) (t : Fin n → ℂˣ),
    (∀ s a b, ρ s (mulU a b) = mulU (ρ s a) (ρ s b)) ∧
    (∀ a : U, ρ t a = (a.2,a.1)) := by sorry
end OMA.S_mo_245079
