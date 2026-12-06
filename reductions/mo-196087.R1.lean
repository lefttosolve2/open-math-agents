import OMAStatements.S_mo_196087

-- Reduction mo-196087.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_196087_R1

open OMA.S_mo_196087

def H1 : Prop := ∀ x : ℝ, |x| < 1 →
      Summable (fun i : ℕ => x ^ (2 ^ i))

def H2 : Prop := ∀ x : ℝ, (∑' i : ℕ, (x ^ 2) ^ (2 ^ i)) = (∑' i : ℕ, x ^ (2 ^ i)) - x

def H3 : Prop := ∀ x : ℝ, Summable (fun m : ℕ => ∑' i : ℕ, (x ^ (2 * m + 1)) ^ (2 ^ i))

def H4 : Prop := ∀ x : ℝ, (∑' m : ℕ, ∑' i : ℕ, (x ^ (2 * m + 1)) ^ (2 ^ i)) = x / (1 - x)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_196087.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_196087_R1
