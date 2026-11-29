import Mathlib

namespace OMA.S_mo_294241

/-- A positive literal contributes its coordinate and a negative
literal contributes the negation of its coordinate. -/
def score {n : ℕ} (v : Fin n → ℝ) (l : Fin n × Bool) : ℝ :=
  if l.2 then v l.1 else -v l.1

/-- Nontrivial feasibility of homogeneous linear and indefinite quadratic
inequalities can encode any 3-SAT instance. The extra coordinate `t`
homogenizes the clause inequalities. Each pair of opposite quadratic
inequalities forces the magnitude of one coordinate to equal `t`. -/
theorem main : ∀ (n m : ℕ) (C : Fin m → Fin 3 → Fin n × Bool),
    (∃ b : Fin n → Bool, ∀ c, ∃ j, b (C c j).1 = (C c j).2) ↔
    ∃ (t : ℝ) (v : Fin n → ℝ), 0 ≤ t ∧ (t ≠ 0 ∨ v ≠ 0) ∧
      (∀ i, 0 ≤ (v i)^2 - t^2 ∧ 0 ≤ t^2 - (v i)^2) ∧
      ∀ c, 0 ≤ t + ∑ j, score v (C c j) := by
  sorry

end OMA.S_mo_294241
