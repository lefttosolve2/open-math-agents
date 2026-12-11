import OMAReductions.R_oeis_a339624_R1_H2_R1_H1_R1

-- Reduction oeis-a339624.R1.H2.R1.H1.R1.H1.R1 of step oeis-a339624.R1.H2.R1.H1.R1.H1
-- Credit: @AaronChapman

/-!
Soft split of exponents at least 5 on bases 41..60 into two finite decide bands and an unbounded tail.
-/

namespace OMA.R_oeis_a339624_R1_H2_R1_H1_R1_H1_R1

open OMA.S_oeis_a339624

/-- Exponents 5 through 20 on bases 41..60. -/
def H1 : Prop :=
  ∀ n k : ℕ, 40 < n → n ≤ 60 → 5 ≤ k → k ≤ 20 → ¬ Pal (n ^ k)

/-- Exponents 21 through 40 on bases 41..60. -/
def H2 : Prop :=
  ∀ n k : ℕ, 40 < n → n ≤ 60 → 21 ≤ k → k ≤ 40 → ¬ Pal (n ^ k)

/-- Exponents above 40 on bases 41..60. -/
def H3 : Prop :=
  ∀ n k : ℕ, 40 < n → n ≤ 60 → 40 < k → ¬ Pal (n ^ k)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a339624_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 n k hn hn60 hk
  rcases le_or_gt k 20 with hk20 | hk20
  · exact h1 n k hn hn60 hk hk20
  · rcases le_or_gt k 40 with hk40 | hk40
    · have : 21 ≤ k := by omega
      exact h2 n k hn hn60 this hk40
    · exact h3 n k hn hn60 hk40

end OMA.R_oeis_a339624_R1_H2_R1_H1_R1_H1_R1