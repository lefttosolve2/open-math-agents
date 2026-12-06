import OMAStatements.S_mo_508845

-- Reduction mo-508845.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_508845_R1

open OMA.S_mo_508845

def H1 : Prop := HasSum (fun k : ℕ => iteratedDeriv 1 S ((k : ℝ) + 1)) (-16 * ζ 3)

def H2 : Prop := HasSum (fun k : ℕ => iteratedDeriv 2 S ((k : ℝ) + 1)) (107 * ζ 4)

def H3 : Prop := HasSum (fun k : ℕ => iteratedDeriv 3 S ((k : ℝ) + 1))
      (20 * (4 * π ^ 2 * ζ 3 - 81 * ζ 5))

def H4 : Prop := HasSum (fun k : ℕ => iteratedDeriv 4 S ((k : ℝ) + 1))
      (21 * (415 * ζ 6 - 128 * ζ 3 ^ 2)) ∧ HasSum (fun k : ℕ => (1 / 30 : ℝ) * iteratedDeriv 5 S ((k : ℝ) + 1))
      (5400 * ζ 2 * ζ 5 + 272 * ζ 3 * ζ 4 - 10761 * ζ 7) ∧ HasSum (fun k : ℕ => (2 / 15 : ℝ) * iteratedDeriv 6 S ((k : ℝ) + 1))
      (90665 * ζ 8 - 138240 * ζ 3 * ζ 5 + 44928 * ζ53 + 53760 * ζ 2 * ζ 3 ^ 2) ∧ HasSum (fun k : ℕ => (1 / 420 : ℝ) * iteratedDeriv 7 S ((k : ℝ) + 1))
      (161415 * ζ 2 * ζ 7 + 2340 * ζ 3 * ζ 6 + 13770 * ζ 4 * ζ 5
        - 6272 * ζ 3 ^ 3 - 284755 * ζ 9)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_508845.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_508845_R1
