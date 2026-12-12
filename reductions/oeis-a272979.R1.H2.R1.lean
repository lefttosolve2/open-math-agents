import OMAReductions.R_oeis_a272979_R1

namespace OMA.R_oeis_a272979_R1_H2_R1

open OMA.S_oeis_a272979

/-- Every listed form represents every integer from 825 through 2500. -/
def H1 : Prop := ∀ a b c d : ℕ, (a, b, c, d) ∈ known →
  ∀ n : ℕ, 824 < n → n ≤ 2500 →
    ∃ x y z w : ℕ, n = a * x ^ 2 + b * y ^ 2 + c * z ^ 3 + d * w ^ 4

/-- The 49 listed forms for integers beyond 2500. -/
def H2 : Prop := ∀ a b c d : ℕ, (a, b, c, d) ∈ known →
  ∀ n : ℕ, 2500 < n →
    ∃ x y z w : ℕ, n = a * x ^ 2 + b * y ^ 2 + c * z ^ 3 + d * w ^ 4

theorem main : H1 → H2 → OMA.R_oeis_a272979_R1.H2 := by
  intro h1 h2 a b c d hf n hlo
  exact (le_or_gt n 2500).elim (h1 a b c d hf n hlo) (h2 a b c d hf n)

end OMA.R_oeis_a272979_R1_H2_R1
