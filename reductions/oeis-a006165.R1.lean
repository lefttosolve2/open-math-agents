import OMAStatements.S_oeis_a006165

-- Reduction oeis-a006165.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_oeis_a006165_R1

open OMA.S_oeis_a006165

def H1 : Prop := (∀ n ≥ 2, a n + a (n - a (n - a (n - a (n - a n)))) = n)

def H2 : Prop := (∀ n ≥ 2, a (n - a (n - a (n - a n))) = a (n - a (n - a (n - a (n - a (n - a n))))))

def H3 : Prop := (∀ n ≥ 2, a^[2] n = a (n - a (n - a (n - a n))))

def H4 : Prop := (∀ n ≥ 2, n - a n = a (n - a^[2] n)) ∧ (∀ n ≥ 2, a (n - a n) = a^[2] (n - a^[2] (n - a^[2] (n - a^[2] n)))) ∧ (∀ k ≥ 2, ∀ n ≥ 2,
      a^[k] (n - a^[k] n) = a^[k] (n - a^[k] (n - a^[k] (n - a^[k] n)))) ∧ (∀ k ≥ 1,
      (∀ n ≥ 1, (n + 1) - a^[k] (n + 1) = n - a^[k] n ∨
        (n + 1) - a^[k] (n + 1) = n - a^[k] n + 1) ∧
      (∀ n₁ n₂ : ℕ, 1 ≤ n₁ → 1 ≤ n₂ → n₁ ≠ n₂ → n₁ - a^[k] n₁ = n₂ - a^[k] n₂ →
        ∃ m : ℕ, n₁ - a^[k] n₁ = (2 ^ k - 1) * 2 ^ m) ∧
      (∀ m : ℕ, {n : ℕ | 1 ≤ n ∧ n - a^[k] n = (2 ^ k - 1) * 2 ^ m}.ncard = 2 ^ m + 1))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a006165.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_oeis_a006165_R1
