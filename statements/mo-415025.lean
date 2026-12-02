import Mathlib

namespace OMA.S_mo_415025

theorem main :
    ∃ A B : ℕ → ℤ,
      A 0 = 1 ∧ B 0 = 0 ∧ A 1 = 0 ∧ B 1 = -1 ∧
      ∀ (p : ℕ) [Fact p.Prime] (k : ℕ),
        HasSum (fun n : ℕ => ((n ^ k * n.factorial : ℕ) : ℚ_[p]))
          ((A k : ℚ_[p]) * (∑' n : ℕ, ((n.factorial : ℕ) : ℚ_[p])) + (B k : ℚ_[p])) := by
  sorry

end OMA.S_mo_415025
