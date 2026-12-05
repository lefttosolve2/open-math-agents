import OMAReductions.R_mo_509986_R1
import Mathlib

/-!
Step mo-509986.R1.H1: hypothesis H1 of reduction mo-509986.R1 (Chebyshev's lower bound for
`π(2k)`).

For every `k ≥ 4`, `k ≤ (⌊log₂ k⌋ + 1) · π(2k)`.

Proof. Every prime power exactly dividing the central binomial coefficient `C(2k, k)` is at most
`2k`, and only primes `p ≤ 2k` divide it, so `C(2k, k) ≤ (2k)^π(2k)`. Mathlib's
`Nat.four_pow_lt_mul_centralBinom` gives `4^k < k · C(2k, k)` for `k ≥ 4`. With `L = ⌊log₂ k⌋` we
have `k < 2^(L+1)` and `2k < 2^(L+2)`, hence `2^(2k) < 2^((L+1) + (L+2)·π(2k))`, so
`2k < L + 1 + (L + 2)·π(2k)`. Since `π(2k) ≥ 1`, this gives `k ≤ (L + 1)·π(2k)`.
-/

namespace OMA.Mo509986R1H1Proof

open Finset Nat

/-- `π(2k)` counts the primes in `range (2k + 1)`. -/
theorem primeCounting_eq_card (k : ℕ) :
    primeCounting (2 * k) = ((range (2 * k + 1)).filter Nat.Prime).card := by
  rw [primeCounting, primeCounting', count_eq_card_filter_range]

/-- The central binomial coefficient is at most `(2k)^π(2k)`. -/
theorem centralBinom_le (k : ℕ) (hk : 0 < k) :
    centralBinom k ≤ (2 * k) ^ primeCounting (2 * k) := by
  have hprod : centralBinom k =
      ∏ p ∈ (range (2 * k + 1)).filter Nat.Prime, p ^ (centralBinom k).factorization p := by
    conv_lhs => rw [← prod_pow_factorization_centralBinom k]
    rw [prod_filter]
    apply prod_congr rfl
    intro p _
    split_ifs with hp
    · rfl
    · rw [factorization_eq_zero_of_not_prime _ hp, pow_zero]
  rw [primeCounting_eq_card, hprod]
  calc ∏ p ∈ (range (2 * k + 1)).filter Nat.Prime, p ^ (centralBinom k).factorization p
      ≤ ∏ _p ∈ (range (2 * k + 1)).filter Nat.Prime, 2 * k := by
        apply prod_le_prod'
        intro p _
        rw [centralBinom_eq_two_mul_choose]
        exact pow_factorization_choose_le (by omega)
    _ = (2 * k) ^ ((range (2 * k + 1)).filter Nat.Prime).card := prod_const _

end OMA.Mo509986R1H1Proof

theorem OMA.solution : OMA.R_mo_509986_R1.H1 := by
  refine ⟨4, fun k hk => ?_⟩
  have hlt : k < 2 ^ (Nat.log 2 k + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
  have h4 : 4 ^ k < k * Nat.centralBinom k := Nat.four_pow_lt_mul_centralBinom k hk
  have hC := OMA.Mo509986R1H1Proof.centralBinom_le k (by omega)
  have h2k : 2 * k ≤ 2 ^ (Nat.log 2 k + 2) := by rw [pow_succ]; omega
  have hP1 : 1 ≤ Nat.primeCounting (2 * k) := by
    rw [OMA.Mo509986R1H1Proof.primeCounting_eq_card]
    exact Finset.card_pos.2 ⟨2, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), Nat.prime_two⟩⟩
  have hbound : 2 ^ (2 * k) <
      2 ^ ((Nat.log 2 k + 1) + (Nat.log 2 k + 2) * Nat.primeCounting (2 * k)) := by
    calc 2 ^ (2 * k) = 4 ^ k := by rw [pow_mul]; norm_num
      _ < k * Nat.centralBinom k := h4
      _ ≤ 2 ^ (Nat.log 2 k + 1) * (2 * k) ^ Nat.primeCounting (2 * k) :=
        Nat.mul_le_mul hlt.le hC
      _ ≤ 2 ^ (Nat.log 2 k + 1) * (2 ^ (Nat.log 2 k + 2)) ^ Nat.primeCounting (2 * k) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2k _)
      _ = 2 ^ ((Nat.log 2 k + 1) + (Nat.log 2 k + 2) * Nat.primeCounting (2 * k)) := by
        rw [← pow_mul, ← pow_add]
  have hexp : 2 * k < (Nat.log 2 k + 1) + (Nat.log 2 k + 2) * Nat.primeCounting (2 * k) :=
    (Nat.pow_lt_pow_iff_right (by norm_num)).1 hbound
  have hLP : Nat.log 2 k * 1 ≤ Nat.log 2 k * Nat.primeCounting (2 * k) := Nat.mul_le_mul_left _ hP1
  nlinarith
