import OMAStatements.S_mo_188409

-- Reduction mo-188409.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_188409_R1

open OMA.S_mo_188409

def H1 : Prop := ∀ a b z r : ℝ, 0 < a → 0 < b → 0 < z → 0 < r →
    (∀ x : State, field a b z r x = 0 ↔ x 1 = 0 ∧ x 2 = 0)

def H2 : Prop := ∀ a b z r : ℝ, ∀ s d : ℝ, 0 ≤ s → 0 ≤ d →
    (∀ h : State, field a b z r (![s,0,0,d] + h) =
      (J a b z r s).mulVec h + ![-a*h 0*h 1,a*h 0*h 1,0,0])

def H3 : Prop := ∀ a b z r : ℝ, (J a b z r s).charpoly = X^2 * (X+C z) * (X-C (a*s-b-r))

def H4 : Prop := ∀ a b z r : ℝ, (a*s ≤ b+r →
      (∀ x : State, 0 ≤ x 1 → 0 ≤ energy a b r s d x ∧
        (energy a b r s d x = 0 ↔ x = ![s,0,0,d])) ∧
      ∀ (x : ℝ → State) (t : ℝ), (∀ i, HasDerivAt (fun u => x u i) (field a b z r (x t) i) t) →
        0 ≤ x t 1 → 0 ≤ x t 2 → deriv (fun u => energy a b r s d (x u)) t ≤ 0)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_188409.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_188409_R1
