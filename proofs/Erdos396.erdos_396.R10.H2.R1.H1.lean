import OMAReductions.R_Erdos396_erdos_396_R10_H2_R1
import Mathlib

-- Step Erdos396.erdos_396.R10.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R10.H2.R1
-- Credit: @zzzfu411

/-! Kummer bookkeeping. The descending factorial is (k + 1)! times the binomial coefficient,
whose p-adic valuation counts the borrows of n - (k + 1) in base p (a carry of (k + 1) + (n - (k + 1))
is the same as a borrow), while the valuation of the central binomial coefficient counts the
carries of n + n. The hypothesis compares exactly these two counts. -/

namespace OMA.W9Kum

/-- A carry when adding `K` and `n - K` modulo `q` is the same as a borrow when subtracting `K`
from `n` modulo `q`. -/
theorem kummer_borrow (n K q : ℕ) (hq : 0 < q) (hK : K ≤ n) :
    q ≤ K % q + (n - K) % q ↔ n % q < K % q := by
  have ha : K % q < q := Nat.mod_lt _ hq
  have hb : (n - K) % q < q := Nat.mod_lt _ hq
  have hc : n % q = (K % q + (n - K) % q) % q := by
    conv_lhs => rw [show n = K + (n - K) by omega]
    exact Nat.add_mod _ _ _
  rcases lt_or_ge (K % q + (n - K) % q) q with h | h
  · rw [Nat.mod_eq_of_lt h] at hc
    omega
  · have h2 : (K % q + (n - K) % q) % q = K % q + (n - K) % q - q := by
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    rw [h2] at hc
    omega

theorem main (k n p : ℕ) (hkn : k < n) (hp : p.Prime)
    (h : ((k + 1).factorial).factorization p +
      ((Finset.Ico 1 (Nat.log p n + 1)).filter (fun i => n % p ^ i < (k + 1) % p ^ i)).card ≤
      ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter (fun i => p ^ i ≤ 2 * (n % p ^ i))).card) :
    (Nat.descFactorial n (k + 1)).factorization p ≤ (Nat.centralBinom n).factorization p := by
  have hK : k + 1 ≤ n := hkn
  have hc : (Nat.choose n (k + 1)).factorization p =
      ((Finset.Ico 1 (Nat.log p n + 1)).filter (fun i => n % p ^ i < (k + 1) % p ^ i)).card := by
    rw [Nat.factorization_choose hp hK (by omega : Nat.log p n < Nat.log p n + 1)]
    congr 1
    apply Finset.filter_congr
    intro i _
    exact kummer_borrow n (k + 1) (p ^ i) (pow_pos hp.pos i) hK
  have hcb : (Nat.centralBinom n).factorization p =
      ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter (fun i => p ^ i ≤ 2 * (n % p ^ i))).card := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
      Nat.factorization_choose' hp (by omega : Nat.log p (n + n) < Nat.log p (n + n) + 1)]
    congr 1
    apply Finset.filter_congr
    intro i _
    rw [two_mul]
  rw [Nat.descFactorial_eq_factorial_mul_choose,
    Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.choose_pos hK).ne', Finsupp.add_apply,
    hc, hcb]
  exact h

end OMA.W9Kum

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R10_H2_R1.H1 := by
  intro k n p hkn hp h
  exact OMA.W9Kum.main k n p hkn hp h
