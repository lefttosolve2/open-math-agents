import OMAStatements.S_mo_508026

-- Reduction mo-508026.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_508026_R1

open OMA.S_mo_508026

def H1 : Prop := (∃ chart : LogShell ≃ₜ G, ∀ z : LogShell, ∀ p q : ℝ,
    Complex.exp ((p:ℂ)*z.val.1) = Complex.exp ((q:ℂ)*z.val.2) ↔ chart z ∈ K p q)

def H2 : Prop := Nonempty (G ≃ₜ (ℝ × ℝ × ℝ))

def H3 : Prop := Nonempty (OnePoint G ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

def H4 : Prop := ∀ p q : ℝ, ConnectedSpace (OnePoint (K p q)) ∧ (p = 0 ∧ q = 0 → K p q = Set.univ) ∧ (p*q ≤ 0 → ¬ (p = 0 ∧ q = 0) → K p q = ∅) ∧ (0 < p*q → ∃ r : Radius, ∀ x : G,
        x ∈ K p q ↔ x.1 = r ∧
          ∃ j : ℤ, p*x.2.1 - q*x.2.2 = 2*Real.pi*j)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_508026.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_508026_R1
