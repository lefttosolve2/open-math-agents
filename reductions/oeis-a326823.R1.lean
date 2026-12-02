import OMAStatements.S_oeis_a326823

-- Reduction oeis-a326823.R1 of A326823 (every orbit reaches 1 or 11)
-- Credit: @richardhazinski-create
-- Split at n = 1000: H1 is the finite range 1 <= n <= 1000, H2 is the open part n > 1000.

namespace OMA.R_oeis_a326823_R1

open OMA.S_oeis_a326823

/-- The finite part `1 ≤ n ≤ 1000`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 1000 → ∃ i : ℕ, f^[i] n = 1 ∨ f^[i] n = 11

/-- The open part `n > 1000`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → 1000 < n → ∃ i : ℕ, f^[i] n = 1 ∨ f^[i] n = 11

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a326823.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 1000 n with hb | hb
  · exact h2 n hn hb
  · exact h1 n hn hb

end OMA.R_oeis_a326823_R1
