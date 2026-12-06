import OMAStatements.S_mo_180411

-- Reduction mo-180411.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_180411_R1

open OMA.S_mo_180411

def H1 : Prop := ∀ n : ℕ, 1 < n →
  IsCompact (Metric.closedBall (0 : E n) 1)

def H2 : Prop := ∀ n : ℕ, ∀ B : Set (E n), IsClosed B → Metric.sphere 0 1 ⊆ B → (0 : E n) ∉ B →
    ¬ reachesInfinity (connectedComponentIn Bᶜ 0)

theorem main : H1 → H2 → type_of% @OMA.S_mo_180411.main := by
  intro h1 h2
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2⟩

end OMA.R_mo_180411_R1
