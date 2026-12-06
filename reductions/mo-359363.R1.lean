import OMAStatements.S_mo_359363

-- Reduction mo-359363.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_359363_R1

open OMA.S_mo_359363

def H1 : Prop := (∀ (n : ℕ) (A : Mat n), A.IsHermitian →
      ∃ P Y : Mat n, P.PosSemidef ∧ dualFeasible Y ∧ -pair Y A = ‖A-P‖ ∧
        (∀ Z : Mat n, dualFeasible Z → -pair Z A ≤ -pair Y A) ∧
        ∀ X : Mat n, X.PosSemidef →
          ((∀ Q : Mat n, Q.PosSemidef → ‖A-X‖ ≤ ‖A-Q‖) ↔ ‖A-X‖ = -pair Y A))

def H2 : Prop := (∀ (n : ℕ) (A : Mat (n+1)), A.IsHermitian → ∀ T : ℕ, 0<T →
      (streamApprox A T).PosSemidef ∧ ∀ Z : Mat (n+1), Z.PosSemidef →
        ‖A-streamApprox A T‖ ≤ ‖A-Z‖ + descentRadius A / Real.sqrt T)

def H3 : Prop := (∀ (n : ℕ) (A : Mat (n+1)), A.IsHermitian → ∀ ε : ℝ, 0<ε →
      (streamApprox A (stepsFor A ε)).PosSemidef ∧ ∀ Z : Mat (n+1), Z.PosSemidef →
        ‖A-streamApprox A (stepsFor A ε)‖ ≤ ‖A-Z‖+ε)

def H4 : Prop := ∀ (a b : ℝ) (z : ℂ) (r : ℝ),
      (∃ X : Mat 2, X.PosSemidef ∧ ‖X-doubleHerm a b z‖≤r) ↔ radiusTwo a b ‖z‖ ≤ r

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_359363.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_359363_R1
