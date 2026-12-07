import OMAStatements.S_mo_156501

-- Reduction mo-156501.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_156501_R1

open OMA.S_mo_156501

def H1 : Prop := (∀ {m n : ℕ} (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)),
      0 ≤ graphDistance G H ∧ graphDistance G H ≤ 1 ∧
      graphDistance G H = graphDistance H G ∧
      (graphDistance G H = 0 ↔ Nonempty (G ≃g H)))

def H2 : Prop := (∀ {m n k : ℕ} (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n))
      (J : SimpleGraph (Fin k)),
      graphDistance G J ≤ graphDistance G H + graphDistance H J)

def H3 : Prop := (∀ {m m' n n' : ℕ} (G : SimpleGraph (Fin m)) (G' : SimpleGraph (Fin m'))
      (H : SimpleGraph (Fin n)) (H' : SimpleGraph (Fin n')),
      (G ≃g G') → (H ≃g H') → graphDistance G H = graphDistance G' H')

def H4 : Prop := (∀ n : ℕ, 2 ≤ n → ¬ HasNaturalIsoChoice n)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_156501.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_156501_R1
