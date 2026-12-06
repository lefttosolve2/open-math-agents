import OMAStatements.S_mo_484075

-- Reduction mo-484075.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_484075_R1

open OMA.S_mo_484075

def H1 : Prop := ∀ r : ℝ, 0 ≤ r → r < 1 →
      Summable (fun pq : ℕ × ℕ => originalTerm r pq.1 pq.2)

def H2 : Prop := ∀ r : ℝ, originalValue r = value r

def H3 : Prop := ∀ r : ℝ, |originalValue r - singularPart r| ≤ 24

def H4 : Prop := ∀ r : ℝ, (∀ N : ℕ, 0 ≤ originalValue r - truncation r N ∧
        originalValue r - truncation r N ≤ tailBound r N) ∧ (∀ (p q : ℕ) (z : ℝ), 0 ≤ z → z ≤ 1 → kummer p q z = elementaryKummer p q z)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_484075.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_484075_R1
