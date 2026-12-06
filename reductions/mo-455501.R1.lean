import OMAStatements.S_mo_455501

-- Reduction mo-455501.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_455501_R1

open OMA.S_mo_455501

def H1 : Prop := (∀ (V : Type) [Fintype V] (G : SimpleGraph V) (r : ℝ),
      eigenvalue G r → (active G).Nonempty →
      r^2+(active G).card ≤ (totalDegree G:ℝ)+1 ∧
      4*((active G).card-1:ℝ)*r^2 ≤ (totalDegree G:ℝ)^2)

def H2 : Prop := (∀ r z : ℕ, 0<r → ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      Fintype.card V = r+1+z ∧ (active G).card=r+1 ∧ totalDegree G=2*r ∧
      topEigen G (Real.sqrt r))

def H3 : Prop := (∀ p q : ℕ, 0<q → q≤p → ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (r : ℝ),
      G.Connected ∧ G.IsBipartite ∧ 0 < meanDegree G ∧ topEigen G r ∧ q*r=p*meanDegree G)

def H4 : Prop := pineapple.Connected ∧ meanDegree pineapple = 5/2 ∧ topEigen pineapple 5

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_455501.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_455501_R1
