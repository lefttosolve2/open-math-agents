import OMAStatements.S_mo_504087

-- Reduction mo-504087.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_504087_R1

open OMA.S_mo_504087

def H1 : Prop := diff 1 = 1

def H2 : Prop := diff 2 = 1

def H3 : Prop := ∀ n : ℕ, 3 ≤ n →
    0 < diff n

def H4 : Prop := ¬ forbidden n (diff n) ∧ ∀ x : ℕ, 0 < x → x < diff n → forbidden n x

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_504087.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_504087_R1
