import OMAStatements.S_mse_2431879

/-!
# Reduction mse-2431879.R1: the two conjectures, with their smallest cases settled

The statement is the conjunction of two representation conjectures for odd numbers. One uses
`O = p - 2q` with distinct odd primes. The other uses `O = 2q - p` with `q < p`, where `q` is `1` or an odd
prime. They are independent, so each is a separate step. `main` settles the smallest odd value of each by
an explicit witness: `5 = 11 - 2·3` and `1 = 2·3 - 5`. This leaves:

* `H1`: every odd `O ≥ 7` is `p - 2q` with distinct odd primes `p, q`;
* `H2`: every odd `O ≥ 3` is `2q - p` with `p` an odd prime and `q < p`, `q = 1` or an odd prime.
-/

namespace OMA.R_mse_2431879_R1

/-- Odd `O ≥ 7` as `p - 2q` with distinct odd primes. -/
def H1 : Prop :=
  ∀ O : ℕ, 7 ≤ O → Odd O → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≠ q ∧
      (O : ℤ) = p - 2 * q

/-- Odd `O ≥ 3` as `2q - p`. -/
def H2 : Prop :=
  ∀ O : ℕ, 3 ≤ O → Odd O → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ (q = 1 ∨ (q.Prime ∧ q ≠ 2)) ∧ q < p ∧
      (O : ℤ) = 2 * q - p

theorem main : H1 → H2 → type_of% @OMA.S_mse_2431879.main := by
  intro h1 h2
  refine ⟨fun O h5 ho => ?_, fun O h1' ho => ?_⟩
  · by_cases h : O = 5
    · subst h
      exact ⟨11, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · obtain ⟨k, hk⟩ := ho
      exact h1 O (by omega) ⟨k, hk⟩
  · by_cases h : O = 1
    · subst h
      exact ⟨5, 3, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩, by norm_num,
        by norm_num⟩
    · obtain ⟨k, hk⟩ := ho
      exact h2 O (by omega) ⟨k, hk⟩

end OMA.R_mse_2431879_R1
