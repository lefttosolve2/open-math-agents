import OMAStatements.S_mo_490023

-- Reduction mo-490023.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_490023_R1

open OMA.S_mo_490023

def H1 : Prop := ∀ (A : Type*) [CommRing A] [Algebra ℝ A] (c : Connection A) (u v w x : VF A) (g f : A), d2 c (u+w) v f = d2 c u v f + d2 c w v f

def H2 : Prop := ∀ (A : Type*) [CommRing A] [Algebra ℝ A] (c : Connection A) (u v w x : VF A) (g f : A), d2 c u (v+w) f = d2 c u v f + d2 c u w f

def H3 : Prop := ∀ (A : Type*) [CommRing A] [Algebra ℝ A] (c : Connection A) (u v w x : VF A) (g f : A), d2 c (g • u) v f = g * d2 c u v f

def H4 : Prop := ∀ (A : Type*) [CommRing A] [Algebra ℝ A] (c : Connection A) (u v w x : VF A) (g f : A), d2 c u (g • v) f = g * d2 c u v f ∧ (let t := -torsion c u v; let r := fun z => -curvature c u v z;
     d2 c u v f - d2 c v u f = t f ∧
     d3 c u v w f - d3 c v u w f - d2 c t w f = r w f ∧
     d4 c u v w x f - d4 c v u w x f - d3 c t w x f - d2 c (r w) x f - d2 c w (r x) f = 0)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_490023.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_490023_R1
