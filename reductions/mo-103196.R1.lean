import OMAStatements.S_mo_103196

-- Reduction mo-103196.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_103196_R1

open OMA.S_mo_103196

def H1 : Prop := ∀ N : ℕ, 6 ≤ N →
    (X + 1 : (ZMod 2)[X]) ≠ 0

def H2 : Prop := ∀ N : ℕ, weight (f N * (X + 1)) + weight (g N * (X + 1)) < weight (f N) + weight (g N)

theorem main : H1 → H2 → type_of% @OMA.S_mo_103196.main := by
  intro h1 h2
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2⟩

end OMA.R_mo_103196_R1
