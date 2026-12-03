import OMAReductions.R_mo_509986_R1
import Mathlib

-- Step mo-509986.R1.H1: hypothesis H1 of reduction mo-509986.R1
-- Credit: @ehsanmok

/-!
Chebyshev lower bound on primeCounting (2 * k) via the central binomial coefficient:
4 ^ k <= (2 * k + 1) * C(2k, k) <= (2 * k + 1) * (2 * k) ^ primeCounting (2 * k).
The growth bound for large k reuses the in-file lemma exists_mul_log_lt (by exists_mul_log_lt).
-/

namespace OMA.R_mo_509986_R1

theorem centralBinom_le_pow_primeCounting_aux (k : ℕ) (hk : 0 < k) :
    Nat.centralBinom k ≤ (2 * k) ^ Nat.primeCounting (2 * k) := by
  classical
  have hcard : Nat.primeCounting (2 * k) =
      ((Finset.range (2 * k + 1)).filter Nat.Prime).card := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  rw [← Nat.prod_pow_factorization_centralBinom k, hcard]
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range (2 * k + 1)) Nat.Prime]
  have hone : ∏ p ∈ (Finset.range (2 * k + 1)).filter (fun p => ¬ p.Prime),
      p ^ (Nat.centralBinom k).factorization p = 1 := by
    apply Finset.prod_eq_one
    intro p hp
    rw [Finset.mem_filter] at hp
    rw [Nat.factorization_eq_zero_of_not_prime _ hp.2, pow_zero]
  rw [hone, mul_one]
  apply Finset.prod_le_pow_card
  intro p _
  exact Nat.pow_factorization_choose_le (by omega)

theorem solution_aux : H1 := by
  obtain ⟨M, hM⟩ := exists_mul_log_lt 2
  refine ⟨max M 2, ?_⟩
  intro k hk
  have hkM : M ≤ k := le_trans (le_max_left _ _) hk
  have hk2 : 2 ≤ k := le_trans (le_max_right _ _) hk
  have hlog := hM k hkM
  set L := Nat.log 2 k with hL
  set π := Nat.primeCounting (2 * k) with hπ
  have hL1 : 1 ≤ L := Nat.le_log_of_pow_le (by norm_num) (by simpa using hk2)
  have hlt : k < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
  have h2k : 2 * k + 1 ≤ 2 ^ (L + 2) := by rw [pow_succ]; omega
  have h2k' : 2 * k ≤ 2 ^ (L + 2) := by omega
  have hcb := centralBinom_le_pow_primeCounting_aux k (by omega)
  have h4 := Nat.four_pow_le_two_mul_add_one_mul_central_binom k
  rw [← Nat.centralBinom_eq_two_mul_choose] at h4
  have hpow : 2 ^ (2 * k) ≤ 2 ^ ((L + 2) * (π + 1)) := by
    calc 2 ^ (2 * k) = 4 ^ k := by rw [pow_mul]; norm_num
      _ ≤ (2 * k + 1) * Nat.centralBinom k := h4
      _ ≤ 2 ^ (L + 2) * (2 * k) ^ π := Nat.mul_le_mul h2k hcb
      _ ≤ 2 ^ (L + 2) * (2 ^ (L + 2)) ^ π :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2k' _)
      _ = 2 ^ ((L + 2) * (π + 1)) := by rw [← pow_mul, ← pow_add]; ring_nf
  have hexp : 2 * k ≤ (L + 2) * (π + 1) :=
    (Nat.pow_le_pow_iff_right (by norm_num)).mp hpow
  by_contra hcon
  push Not at hcon
  have h1 : 2 * k * (L + 1) ≤ (L + 2) * (π + 1) * (L + 1) := Nat.mul_le_mul_right _ hexp
  have h2 : (L + 2) * ((L + 1) * π + 1) ≤ (L + 2) * k := Nat.mul_le_mul_left _ hcon
  have h3 : L * (L + 2) < L * k := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  nlinarith

end OMA.R_mo_509986_R1

theorem OMA.solution : OMA.R_mo_509986_R1.H1 := OMA.R_mo_509986_R1.solution_aux
