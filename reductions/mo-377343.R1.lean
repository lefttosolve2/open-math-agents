import OMAStatements.S_mo_377343

-- Reduction mo-377343.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_377343_R1

open OMA.S_mo_377343

def H1 : Prop := ∀ (n : ℕ) (c : Fin n → ℚ) (x : Fin n → ℚ) (r : ℚ), (∀ i, x i = 0 ∨ x i = 1) → ∑ i, c i * x i = r →
    (r = ∑ i ∈ Finset.univ.filter (fun i => 0 < c i), c i →
      (∀ i, 0 < c i → x i = 1) ∧ (∀ i, c i < 0 → x i = 0))

def H2 : Prop := ∀ (n : ℕ) (c : Fin n → ℚ) (x : Fin n → ℚ) (r : ℚ), (r = ∑ i ∈ Finset.univ.filter (fun i => c i < 0), c i →
      (∀ i, c i < 0 → x i = 1) ∧ (∀ i, 0 < c i → x i = 0))

def H3 : Prop := ∀ (n : ℕ) (c : Fin n → ℚ) (x : Fin n → ℚ) (r : ℚ), (r = 0 → (∀ i, 0 ≤ c i) → ∀ i, 0 < c i → x i = 0)

def H4 : Prop := ∀ (n : ℕ) (c : Fin n → ℚ) (x : Fin n → ℚ) (r : ℚ), (r = 0 → (∀ i, c i ≤ 0) → ∀ i, c i < 0 → x i = 0)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_377343.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_377343_R1
