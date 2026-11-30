import OMAStatements.S_oeis_a303432

/-!
Split the three independent ternary-like representation conjectures in OEIS A303432 into H1, H2, and H3.
-/

namespace OMA.R_oeis_a303432_R1

def H1 : Prop :=
  ∀ n : ℕ, 1 < n → ∃ a b c d : ℕ,
    n = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d

def H2 : Prop :=
  ∀ n : ℕ, 1 < n → ∃ a b c d : ℕ,
    n = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d

def H3 : Prop :=
  ∀ n : ℕ, 1 < n → ∃ a b c d : ℕ,
    n = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a303432.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a303432_R1
