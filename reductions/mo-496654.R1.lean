import OMAStatements.S_mo_496654

-- Reduction mo-496654.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_496654_R1

open OMA.S_mo_496654

def H1 : Prop := (∀ i j, 0 ≤ star i j ∧ star i j ≤ bipartite i j ∧ bipartite i j ≤ complete i j)

def H2 : Prop := complete.charpoly = (X - 4) * (X + 1)^4

def H3 : Prop := bipartite.charpoly = (X^2 - 6) * X^3

def H4 : Prop := star.charpoly = (X^2 - 3) * X^3 ∧ (0 : Adj).charpoly = X^5 ∧ hasWalks complete ∧ hasWalks bipartite ∧ hasWalks star ∧ (∀ n : ℕ, (directedPath n).charpoly = X^(n+1) ∧
      ∀ i : Fin n, directedPath n i.castSucc i.succ = 1)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_496654.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_496654_R1
