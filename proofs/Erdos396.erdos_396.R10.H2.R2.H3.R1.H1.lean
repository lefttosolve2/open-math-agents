import OMAReductions.R_Erdos396_erdos_396_R10_H2_R2_H3_R1
import Mathlib

open Finset

namespace OMAR10H2R2H3R1H1Aux

theorem mod_eq (n q : ℕ) (hq : 1 ≤ q) (h : q ∣ n + 1) : n % q = q - 1 := by
  obtain ⟨c, hc⟩ := h
  rcases c with _ | c
  · omega
  · have hn : n = (q - 1) + q * c := by rw [mul_add, mul_one] at hc; omega
    rw [hn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

theorem val_le (n i k t p : ℕ) (hp : p.Prime) (hi : i ≤ k) (hik : i < n) (hkt : k + 1 ≤ t)
    (hpt : p ^ t ∣ n + 1) : (n - i).factorization p ≤ k := by
  by_contra hc
  push_neg at hc
  have h1 : p ^ (k + 1) ∣ n - i := (hp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
  have h2 : p ^ (k + 1) ∣ n + 1 := (pow_dvd_pow p hkt).trans hpt
  have h3 := Nat.dvd_sub h2 h1
  rw [show n + 1 - (n - i) = i + 1 by omega] at h3
  have h4 := Nat.le_of_dvd (by omega) h3
  have h5 : k + 1 < p ^ (k + 1) := Nat.lt_pow_self hp.one_lt
  omega

end OMAR10H2R2H3R1H1Aux

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R10_H2_R2_H3_R1.H1 := by
  intro k
  refine ⟨(k + 1) * (k + 1), fun n hkn hdvd p hp hple => ?_⟩
  set t := (k + 1) * (k + 1) with ht
  have hp1 := hp.one_lt
  have hpt : p ^ t ∣ n + 1 :=
    (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hple) t).trans hdvd
  have htn : t ≤ n := by
    have h1 := Nat.le_of_dvd (by omega) hpt
    have h2 : t < p ^ t := Nat.lt_pow_self hp1
    omega
  have hcar : t ≤ ((Icc 1 (2 * n)).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by
    calc t = (Icc 1 t).card := by simp
      _ ≤ _ := by
        apply card_le_card
        intro j hj
        rw [mem_Icc] at hj
        rw [mem_filter, mem_Icc]
        have hq : 2 ≤ p ^ j := by
          calc 2 ≤ p := hp.two_le
            _ = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj.1
        rw [OMAR10H2R2H3R1H1Aux.mod_eq n (p ^ j) (by omega) ((pow_dvd_pow p hj.2).trans hpt)]
        refine ⟨⟨hj.1, by omega⟩, by omega⟩
  have hdesc : (n.descFactorial (k + 1)).factorization p ≤ (k + 1) * k := by
    rw [Nat.descFactorial_eq_prod_range,
      Nat.factorization_prod (fun i hi => by rw [mem_range] at hi; omega)]
    simp only [Finsupp.coe_finset_sum, Finset.sum_apply]
    calc _ ≤ ∑ _i ∈ range (k + 1), k := sum_le_sum (fun i hi => by
          rw [mem_range] at hi
          exact OMAR10H2R2H3R1H1Aux.val_le n i k t p hp (by omega) (by omega) (by nlinarith) hpt)
      _ = (k + 1) * k := by simp
  have : (k + 1) * k ≤ t := by rw [ht]; exact Nat.mul_le_mul_left _ (Nat.le_succ k)
  omega
