import OMAStatements.S_oeis_a010033

-- Reduction oeis-a010033.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_oeis_a010033_R1

open OMA.S_oeis_a010033

def H1 : Prop := (fun n => (b n : ℝ)) =o[atTop] (fun n => (a n : ℝ))

def H2 : Prop := (∀ n : ℕ, n ≠ 1 → n ≠ 3 → 0 < b n)

def H3 : Prop := b 1 = 0

def H4 : Prop := b 3 = 0 ∧ (fun n => (c n : ℝ)) =o[atTop] (fun n => (b n : ℝ))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a010033.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_oeis_a010033_R1
