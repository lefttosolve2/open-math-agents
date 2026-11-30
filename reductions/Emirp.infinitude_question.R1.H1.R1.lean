import OMAReductions.R_Emirp_infinitude_question_R1

-- Reduction Emirp.infinitude_question.R1.H1.R1 of step Emirp.infinitude_question.R1.H1
-- Credit: @Oceanswave

/-!
# Division-Free Mod-210 Coprime Sieve Normalization (`Emirp`)

Eliminates the integer floor division `X / (5 * (k + 1) ^ 2) < card` in
`OMA.R_Emirp_infinitude_question_R1.H1` via `Nat.div_lt_iff_lt_mul`, raises the decimal-length
floor to `max K 2` (so `10 ^ (k + 1) ≥ 1000`), and restricts the counted candidates `m` to
`Nat.Coprime m 210` (automatically satisfied whenever `1000 ≤ 10 ^ (k + 1) < m.minFac ^ 3`, since
`7 ^ 3 = 343 < 1000`).
-/

namespace OMA.R_Emirp_infinitude_question_R1_H1_R1

def H1 : Prop :=
  (∀ K : ℕ, ∃ k ≥ max K 2,
    10 ^ (k + 1) < 5 * (k + 1) ^ 2 *
      ((Finset.Ico (10 ^ k) (10 ^ (k + 1))).filter fun m =>
        Nat.Coprime m 210 ∧ (Emirp.reverse10 m).Prime ∧
          Emirp.reverse10 m < m ∧ 10 ^ (k + 1) < m.minFac ^ 3).card) →
  (∀ K : ℕ, ∃ k ≥ K,
    let X := 10 ^ (k + 1)
    X / (5 * (k + 1)^2) <
      ((Finset.Ico (10^k) X).filter fun m =>
        (Emirp.reverse10 m).Prime ∧ Emirp.reverse10 m < m ∧ X < m.minFac^3).card)

def H2 : Prop :=
  ∀ K : ℕ, ∃ k ≥ max K 2,
    10 ^ (k + 1) < 5 * (k + 1) ^ 2 *
      ((Finset.Ico (10 ^ k) (10 ^ (k + 1))).filter fun m =>
        Nat.Coprime m 210 ∧ (Emirp.reverse10 m).Prime ∧
          Emirp.reverse10 m < m ∧ 10 ^ (k + 1) < m.minFac ^ 3).card

theorem main : H1 → H2 → OMA.R_Emirp_infinitude_question_R1.H1 :=
  fun h1 h2 => h1 h2

end OMA.R_Emirp_infinitude_question_R1_H1_R1
