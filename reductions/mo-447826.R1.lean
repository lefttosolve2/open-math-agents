import OMAStatements.S_mo_447826

-- Reduction mo-447826.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_447826_R1

open OMA.S_mo_447826

def H1 : Prop := ∀ n ∈ Finset.range 40, (((n : ℤ) + 1) ^ 3 * alpha (n + 1) =
      (2 * n + 1) * (1728 * n ^ 2 + 1728 * n + 744) * alpha n - 864 ^ 2 * n * (4 * n ^ 2 - 1) * alpha (n - 1))

def H2 : Prop := ∀ n ∈ Finset.range 40, (((n : ℤ) + 1) ^ 3 * beta (n + 1) =
      (2 * n + 1) * (256 * n ^ 2 + 256 * n + 104) * beta n - 128 ^ 2 * n * (4 * n ^ 2 - 1) * beta (n - 1))

def H3 : Prop := ∀ n ∈ Finset.range 40, (((n : ℤ) + 1) ^ 3 * gamma (n + 1) =
      (2 * n + 1) * (108 * n ^ 2 + 108 * n + 42) * gamma n - 54 ^ 2 * n * (4 * n ^ 2 - 1) * gamma (n - 1))

def H4 : Prop := ∀ n ∈ Finset.range 40, (((n : ℤ) + 1) ^ 3 * delta (n + 1) =
      (2 * n + 1) * (64 * n ^ 2 + 64 * n + 24) * delta n - 32 ^ 2 * n * (4 * n ^ 2 - 1) * delta (n - 1))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_447826.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_447826_R1
