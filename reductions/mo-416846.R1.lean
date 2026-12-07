import OMAStatements.S_mo_416846

-- Reduction mo-416846.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_416846_R1

open OMA.S_mo_416846

def H1 : Prop := ∀ (ε l m n : ℝ), 0 < ε → 0 < l → 0 < m → 0 < n →
    (∀ x y z : ℝ, ε * (l + m + n) * (x^2 + y^2 + z^2) ≤
      l * x^2 + m * y^2 + n * z^2) →
    l - ε * (l + m + n) = 0 →
    l = ε * (l + m + n)

def H2 : Prop := ∀ (ε l m n : ℝ), ε * (l + m + n) ≤ m

def H3 : Prop := ∀ (ε l m n : ℝ), ε * (l + m + n) ≤ n

def H4 : Prop := ∀ (ε l m n : ℝ), 0 ≤ m + n - 2*l

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_416846.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_416846_R1
