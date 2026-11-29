import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R1_H2_R1

namespace OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset

-- Legendre's factorial contribution and the unmatched borrow levels suffice
-- after deleting levels common to borrowing and doubling carries.
def H1 : Prop :=
  ∀ n k p : ℕ, k < n → p.Prime →
    let borrows := (Ico 1 (n + 1)).filter fun j => n % p ^ j < (k + 1) % p ^ j
    let carries := (Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)
    (k + 1).factorial.factorization p + (borrows \ carries).card ≤
      (carries \ borrows).card →
    (∑ j ∈ Ico 1 (n + 1), ((k + 1) / p ^ j +
      if n % p ^ j < (k + 1) % p ^ j then 1 else 0)) ≤ carries.card

-- A prime missing the whole window contributes no quotient or borrow.
def H2 : Prop :=
  ∀ n k p : ℕ, k < n → p.Prime → (∀ i ≤ k, ¬ p ∣ n - i) →
    (∑ j ∈ Ico 1 (n + 1), ((k + 1) / p ^ j +
      if n % p ^ j < (k + 1) % p ^ j then 1 else 0)) = 0

-- Beyond both cutoffs a window divisor cannot produce a doubling carry.
-- Only primes below one of the cutoffs need a digit balance.
def H3 : Prop :=
  ∀ K : ℕ, ∃ k n : ℕ, K ≤ k ∧ k < n ∧
    (∀ i ≤ k, ∀ p : ℕ, p.Prime → p ∣ n - i → p ≤ 2 * (k + 1) ∨ p * p ≤ 2 * n) ∧
    (∀ p : ℕ, p.Prime → p ≤ n → (p ≤ 2 * (k + 1) ∨ p * p ≤ 2 * n) →
      let borrows := (Ico 1 (n + 1)).filter fun j => n % p ^ j < (k + 1) % p ^ j
      let carries := (Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)
      (k + 1).factorial.factorization p + (borrows \ carries).card ≤
        (carries \ borrows).card)

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro cancel absent windows K
  obtain ⟨k, n, hk, hkn, smooth, balance⟩ := windows K
  refine ⟨k, hk, 0, n, hkn, ?_, ?_⟩
  · intro p hp hzero
    exact False.elim ((Nat.not_lt_of_ge hzero) hp.pos)
  · intro p hp _ hpn
    by_cases h : p ≤ 2 * (k + 1) ∨ p * p ≤ 2 * n
    · exact cancel n k p hkn hp (balance p hp hpn h)
    · rw [absent n k p hkn hp (fun i hi hd => h (smooth i hi p hp hd))]
      exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
