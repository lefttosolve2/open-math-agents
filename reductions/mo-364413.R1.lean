import OMAStatements.S_mo_364413

-- Reduction mo-364413.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_364413_R1

open OMA.S_mo_364413

def H1 : Prop := ∀ t ∈ ([(2, 3, 1), (3, 5, 2), (5, 7, 4), (7, 11, 6), (11, 13, 20), (13, 17, 60),
      (17, 19, 120), (19, 23, 144), (23, 29, 7920)] : List (ℕ × ℕ × ℕ)), t.1.Prime

def H2 : Prop := ∀ t ∈ ([(2, 3, 1), (3, 5, 2), (5, 7, 4), (7, 11, 6), (11, 13, 20), (13, 17, 60),
      (17, 19, 120), (19, 23, 144), (23, 29, 7920)] : List (ℕ × ℕ × ℕ)), t.2.1.Prime

def H3 : Prop := ∀ t ∈ ([(2, 3, 1), (3, 5, 2), (5, 7, 4), (7, 11, 6), (11, 13, 20), (13, 17, 60),
      (17, 19, 120), (19, 23, 144), (23, 29, 7920)] : List (ℕ × ℕ × ℕ)), (∀ p, t.1 < p → p < t.2.1 → ¬ p.Prime)

def H4 : Prop := ∀ t ∈ ([(2, 3, 1), (3, 5, 2), (5, 7, 4), (7, 11, 6), (11, 13, 20), (13, 17, 60),
      (17, 19, 120), (19, 23, 144), (23, 29, 7920)] : List (ℕ × ℕ × ℕ)), IsLeast {k : ℕ | 0 < k ∧ t.2.1 ^ k ≡ 1 [MOD primorial t.1]} t.2.2

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_364413.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_364413_R1
