import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2

/-!
# Factor-chain reduction for the branch divisible by three and avoiding five

The hypotheses split on the 3-adic exponent and then on a concrete finite
set of candidate sixth-power divisors. The proof in the same batch excludes
the wholly bounded case by verified divisor-sum and abundance contradictions.

Credit: @pRizz
-/

namespace OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H2_R2

/-- The 3-adic exponent is at least six. -/
def H1 : Prop :=
  ∀ n : ℕ, Nat.Perfect n → Odd n → 3 ∣ n → ¬ 5 ∣ n →
    6 ≤ n.factorization 3 → False

/-- The 3-adic exponent is at most five and a different listed exponent is at least six. -/
def H2 : Prop :=
  ∀ n : ℕ, Nat.Perfect n → Odd n → 3 ∣ n → ¬ 5 ∣ n →
    n.factorization 3 ≤ 5 →
    (∃ p ∈ ({3, 7, 11, 13, 19, 31, 37, 43, 61, 67, 79, 97, 127, 151, 157, 193, 331, 433, 631, 761, 911, 1093, 2801, 4591, 4933, 14083, 30941, 262209281} : Finset ℕ), p ≠ 3 ∧ 6 ≤ n.factorization p) → False

/-- Every exponent in the finite factor-chain list is at most five. -/
def H3 : Prop :=
  ∀ n : ℕ, Nat.Perfect n → Odd n → 3 ∣ n → ¬ 5 ∣ n →
    (∀ p ∈ ({3, 7, 11, 13, 19, 31, 37, 43, 61, 67, 79, 97, 127, 151, 157, 193, 331, 433, 631, 761, 911, 1093, 2801, 4591, 4933, 14083, 30941, 262209281} : Finset ℕ), n.factorization p ≤ 5) → False

theorem main : H1 → H2 → H3 → OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2.H2 := by
  classical
  intro highThree highOther bounded n hn odd three restrict
  have missing : ¬ 5 ∣ n := by
    intro five
    have mem := (by decide : Nat.Prime 5).mem_primeFactors five hn.2.ne'
    exact (restrict 5 mem).1 rfl
  by_cases ht : 6 ≤ n.factorization 3
  · exact highThree n hn odd three missing ht
  · by_cases ho : ∃ p ∈ ({3, 7, 11, 13, 19, 31, 37, 43, 61, 67, 79, 97, 127, 151, 157, 193, 331, 433, 631, 761, 911, 1093, 2801, 4591, 4933, 14083, 30941, 262209281} : Finset ℕ), p ≠ 3 ∧ 6 ≤ n.factorization p
    · exact highOther n hn odd three missing (by omega) ho
    · apply bounded n hn odd three missing
      intro p hp
      by_cases hp3 : p = 3
      · subst p
        omega
      · by_contra! large
        exact ho ⟨p, hp, hp3, by omega⟩

end OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H2_R2
