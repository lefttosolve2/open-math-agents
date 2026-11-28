import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3
import Mathlib

/-!
# Pre-verified proof of PR #40809 H1 (`Erdos396.erdos_396.R1.H2.R3.H1`)
Split small/large prime Kummer carry sufficiency for `descFactorial ∣ centralBinom`.
Credit: @DPS0340
-/

namespace Scratch40809H1

open Finset

private lemma two_mul_div_eq_carry (n m : ℕ) (hm : 0 < m) :
    (2 * n) / m = 2 * (n / m) + if m ≤ 2 * (n % m) then 1 else 0 := by
  have hdiv : n = m * (n / m) + n % m := (Nat.div_add_mod n m).symm
  have hlt : n % m < m := Nat.mod_lt n hm
  set q := n / m
  set r := n % m
  split_ifs with h
  · have h2 : 2 * n = m * (2 * q + 1) + (2 * r - m) := by
      have : m * (2 * q + 1) = 2 * (m * q) + m := by ring
      omega
    rw [h2, Nat.mul_add_div hm, Nat.div_eq_of_lt (by omega : 2 * r - m < m), add_zero]
  · have h2 : 2 * n = m * (2 * q) + 2 * r := by
      have : m * (2 * q) = 2 * (m * q) := by ring
      omega
    rw [h2, Nat.mul_add_div hm, Nat.div_eq_of_lt (by omega : 2 * r < m), add_zero]

private lemma factorization_centralBinom_eq_carries {p n b : ℕ} (hp : p.Prime)
    (hb : Nat.log p (2 * n) < b) :
    (Nat.centralBinom n).factorization p =
      ((Ico 1 b).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by
  have : Fact p.Prime := ⟨hp⟩
  have hcb_pos : 0 < n.centralBinom := Nat.centralBinom_pos n
  have hfac_pos : 0 < n.factorial := Nat.factorial_pos n
  have hmul : n.centralBinom * n.factorial * n.factorial = (2 * n).factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left n n)
    simpa [two_mul, Nat.add_sub_cancel] using h
  have hval_mul :
      padicValNat p n.centralBinom + padicValNat p n.factorial + padicValNat p n.factorial =
        padicValNat p (2 * n).factorial := by
    rw [← padicValNat.mul hcb_pos.ne' hfac_pos.ne',
        ← padicValNat.mul (Nat.mul_pos hcb_pos hfac_pos).ne' hfac_pos.ne', hmul]
  have hlog_le : Nat.log p n < b := (Nat.log_mono_right (by omega : n ≤ 2 * n)).trans_lt hb
  rw [padicValNat_factorial hb, padicValNat_factorial hlog_le] at hval_mul
  have hsum_eq :
      ∑ j ∈ Ico 1 b, (2 * n) / p ^ j =
        2 * (∑ j ∈ Ico 1 b, n / p ^ j) +
          ((Ico 1 b).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by
    have hpt : ∀ j ∈ Ico 1 b,
        (2 * n) / p ^ j = 2 * (n / p ^ j) + if p ^ j ≤ 2 * (n % p ^ j) then 1 else 0 :=
      fun j _ => two_mul_div_eq_carry n (p ^ j) (pow_pos hp.pos j)
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole]
    simp
  rw [Nat.factorization_def _ hp]
  omega

private lemma log_lt_succ_self {p m : ℕ} (hp : 1 < p) : Nat.log p m < m + 1 := by
  by_cases hm : m = 0
  · simp [hm]
  · apply Nat.log_lt_of_lt_pow hm
    calc m < 2 ^ m := Nat.lt_two_pow_self
      _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m)
      _ ≤ p ^ (m + 1) := Nat.pow_le_pow_left (by omega) (m + 1)

theorem h1 :
    ∀ k n : ℕ, k < n →
      (∀ p : ℕ, p.Prime → p ≤ k → ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) ≤
          ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) →
      (∀ p : ℕ, p.Prime → k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i → padicValNat p (n - i) ≤
          ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) →
      Nat.descFactorial n (k + 1) ∣ Nat.centralBinom n := by
  intro k n hkn hsmall hlarge
  have hdesc_ne : n.descFactorial (k + 1) ≠ 0 := by
    rw [Nat.descFactorial_eq_prod_range]
    exact Finset.prod_ne_zero_iff.mpr fun i hi => by
      have := Finset.mem_range.mp hi
      omega
  have hcb_ne : n.centralBinom ≠ 0 := (Nat.centralBinom_pos n).ne'
  rw [← Nat.factorization_le_iff_dvd hdesc_ne hcb_ne]
  intro p
  by_cases hp : p.Prime
  · have hprod : (n.descFactorial (k + 1)).factorization p =
        ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod]
      · simp only [Finsupp.finsetSum_apply]
        refine Finset.sum_congr rfl fun i _ => Nat.factorization_def _ hp
      · intro i hi
        have := Finset.mem_range.mp hi
        omega
    rw [hprod, factorization_centralBinom_eq_carries hp (log_lt_succ_self hp.one_lt)]
    by_cases hpk : p ≤ k
    · exact hsmall p hp hpk
    · have hkp : k < p := by omega
      by_cases hex : ∃ i ∈ Finset.range (k + 1), p ∣ n - i
      · obtain ⟨i0, hi0_mem, hi0_dvd⟩ := hex
        have hi0_le : i0 ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi0_mem)
        have huniq : ∀ j ∈ Finset.range (k + 1), j ≠ i0 → padicValNat p (n - j) = 0 := by
          intro j hj_mem hj_ne
          have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem)
          apply padicValNat.eq_zero_of_not_dvd
          intro hj_dvd
          rcases lt_or_gt_of_ne hj_ne with hlt | hgt
          · have hsub : (n - j) - (n - i0) = i0 - j := by omega
            have hd : p ∣ i0 - j := hsub ▸ Nat.dvd_sub hj_dvd hi0_dvd
            have hle := Nat.le_of_dvd (by omega) hd
            omega
          · have hsub : (n - i0) - (n - j) = j - i0 := by omega
            have hd : p ∣ j - i0 := hsub ▸ Nat.dvd_sub hi0_dvd hj_dvd
            have hle := Nat.le_of_dvd (by omega) hd
            omega
        rw [Finset.sum_eq_single i0 huniq (fun h => absurd hi0_mem h)]
        exact hlarge p hp hkp i0 hi0_le hi0_dvd
      · push Not at hex
        have hzero : ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) = 0 :=
          Finset.sum_eq_zero fun i hi => padicValNat.eq_zero_of_not_dvd (hex i hi)
        rw [hzero]
        exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

end Scratch40809H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3.H1 := Scratch40809H1.h1
