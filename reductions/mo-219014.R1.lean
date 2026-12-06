import OMAStatements.S_mo_219014

-- Reduction mo-219014.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_219014_R1

open OMA.S_mo_219014

def H1 : Prop := (∀ s : ℝ, 1 / 4 ≤ s →
      ¬ Summable (fun k : ℕ =>
        (1 + (lam_D k) ^ 2) ^ s * (∫ x in (0 : ℝ)..Real.pi, (1 : ℝ) * ψ_D k x) ^ 2))

def H2 : Prop := (∀ s : ℝ, 1 / 2 ≤ s →
      ¬ Summable (fun k : ℕ =>
        (1 + lam_D k) ^ s * (∫ x in (0 : ℝ)..Real.pi, (1 : ℝ) * ψ_D k x) ^ 2))

def H3 : Prop := (∀ s : ℝ, 3 / 4 ≤ s →
      ¬ Summable (fun k : ℕ =>
        (1 + (lam_N k) ^ 2) ^ s * (∫ x in (0 : ℝ)..Real.pi, x * ψ_N k x) ^ 2))

def H4 : Prop := (∀ s : ℝ, 3 / 2 ≤ s →
      ¬ Summable (fun k : ℕ =>
        (1 + lam_N k) ^ s * (∫ x in (0 : ℝ)..Real.pi, x * ψ_N k x) ^ 2))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_219014.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_219014_R1
