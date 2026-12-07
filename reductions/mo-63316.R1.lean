import OMAStatements.S_mo_63316

-- Reduction mo-63316.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_63316_R1

open OMA.S_mo_63316

def H1 : Prop := ∀ (p : ℕ) (S : Cov p) (ν : ℝ) (c : ℝ≥0∞), Measurable (diagonalDensity S ν c)

def H2 : Prop := ∀ (p : ℕ) (S : Cov p) (ν : ℝ) (c : ℝ≥0∞), Measure.map Prod.fst (inverseWishartLaw S ν c) = volume.withDensity (diagonalDensity S ν c)

def H3 : Prop := ∀ (p : ℕ) (S : Cov p) (ν : ℝ) (c : ℝ≥0∞), (∀ (x : Diag p) (r : Off p → ℝ), (∀ i, 0<x i) →
      let X := fromCoords x (fun a ↦ weight x a*r a)
      let R := correlation r
      X.PosDef ↔ R.PosDef)

def H4 : Prop := ∀ (p : ℕ) (S : Cov p) (ν : ℝ) (c : ℝ≥0∞), (∀ (x : Diag p) (r : Off p → ℝ), (∀ i, 0<x i) →
      let X := fromCoords x (fun a ↦ weight x a*r a)
      X.det = (∏ i, x i)*(correlation r).det ∧
      (S*X⁻¹).trace = ((sd x)⁻¹*S*(sd x)⁻¹*(correlation r)⁻¹).trace)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_63316.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_63316_R1
