import OMAStatements.S_mo_88260

-- Reduction mo-88260.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_88260_R1

open OMA.S_mo_88260

def H1 : Prop := ∀ n : ℕ, 2 ≤ n →
    -- lower bounds, turning index `n / 4`
    (∀ i, i < n / 4 → L n i < L n (i + 1))

def H2 : Prop := ∀ n : ℕ, L n (n / 4) ≥ L n (n / 4 + 1)

def H3 : Prop := ∀ n : ℕ, (L n (n / 4) = L n (n / 4 + 1) ↔ n % 4 = 3)

def H4 : Prop := ∀ n : ℕ, (∀ i, n / 4 < i → 2 * (i + 1) ≤ n → L n i > L n (i + 1)) ∧ -- upper bounds, turning index `(n - 2) / 4`
    (∀ i, i < (n - 2) / 4 → U n i > U n (i + 1)) ∧ (2 * ((n - 2) / 4) + 3 ≤ n →
      U n ((n - 2) / 4) ≤ U n ((n - 2) / 4 + 1) ∧
        (U n ((n - 2) / 4) = U n ((n - 2) / 4 + 1) ↔ n % 4 = 1)) ∧ (∀ i, (n - 2) / 4 < i → 2 * i + 3 ≤ n → U n i < U n (i + 1)) ∧ -- nesting `I_n ⊇ I_{n+1}`
    (L n (n / 4) ≤ L (n + 1) ((n + 1) / 4) ∧
      U (n + 1) ((n + 1 - 2) / 4) ≤ U n ((n - 2) / 4))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_88260.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_88260_R1
