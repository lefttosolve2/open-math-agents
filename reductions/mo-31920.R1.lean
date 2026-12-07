import OMAStatements.S_mo_31920

-- Reduction mo-31920.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_31920_R1

open OMA.S_mo_31920

def H1 : Prop := ∀ (r h : ℝ) (hr : 0 < r) (hh : r^2+h^2 = 1) (t : ℝ), sqNorm (latitude r h t) = 1

def H2 : Prop := ∀ (r h : ℝ) (hr : 0 < r) (hh : r^2+h^2 = 1) (t : ℝ), latitude r h (t+2*Real.pi) = latitude r h t

def H3 : Prop := ∀ (r h : ℝ) (hr : 0 < r) (hh : r^2+h^2 = 1) (t : ℝ), sqNorm (fun i => deriv (fun s => latitude r h s i) t) = r^2

def H4 : Prop := ∀ (r h : ℝ) (hr : 0 < r) (hh : r^2+h^2 = 1) (t : ℝ), sqNorm (tangentAcceleration r h t)/r^4 = h^2/r^2

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_31920.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_31920_R1
