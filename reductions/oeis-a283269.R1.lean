import OMAStatements.S_oeis_a283269

/-!
Split the four independent three-square representation conjectures in OEIS A283269
into H1, H2, H3, and H4.
-/

namespace OMA.R_oeis_a283269_R1

def H1 : Prop :=
  ∀ k m : ℕ, Odd k → Odd m → OMA.S_oeis_a283269.Rep (2 ^ k * m)

def H2 : Prop :=
  ∀ n : ℕ, ¬ OMA.S_oeis_a283269.Rep (4 * n + 1) ↔ n = 63

def H3 : Prop :=
  ∀ k m : ℕ, Odd k → Odd m → ∃ x y z s : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = 2 ^ k * m ∧
    x + 3 * y + 5 * z = 2 * s ^ 2

def H4 : Prop :=
  ∀ n : ℕ, Odd n → n % 8 ≠ 7 → ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = n ∧
    IsSquare (x + 3 * y + 4 * z)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a283269.main := by
  intro h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end OMA.R_oeis_a283269_R1
