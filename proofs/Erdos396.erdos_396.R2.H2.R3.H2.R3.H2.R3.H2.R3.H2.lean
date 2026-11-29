import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3_H2_R3
import Mathlib

open Finset

private lemma carry_dvd (n p j : ℕ) (hp : p.Prime) (hj : 1 ≤ j) (hcarry : p ^ j ≤ 2 * (n % p ^ j)) :
    p ∣ n.centralBinom := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, ← pow_one p,
    padicValNat_dvd_iff_le (Nat.choose_pos (by omega)).ne',
    padicValNat_choose' (lt_add_one (Nat.log p (n + n)))]
  refine Finset.one_le_card.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj, ?_⟩, by omega⟩⟩
  have hle : j ≤ Nat.log p (n + n) :=
    Nat.le_log_of_pow_le hp.one_lt (by have := Nat.mod_le n (p ^ j); omega)
  omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3_H2_R3.H2 := by
  intro p n hp ⟨j, hj1, hj⟩
  have hdvd : p ∣ n.centralBinom := carry_dvd n p j hp hj1 hj
  have : Fact p.Prime := ⟨hp⟩
  have hfac : (2 * n).choose n * (n.factorial * n.factorial) = (2 * n).factorial := by
    simpa [two_mul, mul_assoc] using Nat.add_choose_mul_factorial_mul_factorial n n
  have hval : padicValNat p (2 * n).factorial =
      padicValNat p ((2 * n).choose n) + 2 * padicValNat p n.factorial := by
    rw [← hfac,
      padicValNat.mul (Nat.choose_pos (by omega)).ne'
        (mul_ne_zero (Nat.factorial_ne_zero n) (Nat.factorial_ne_zero n)),
      padicValNat.mul (Nat.factorial_ne_zero n) (Nat.factorial_ne_zero n)]
    ring
  have hleg1 := sub_one_mul_padicValNat_factorial (p := p) n
  have hleg2 := sub_one_mul_padicValNat_factorial (p := p) (2 * n)
  have hd1 : (Nat.digits p n).sum ≤ n := Nat.digit_sum_le p n
  have hd2 : (Nat.digits p (2 * n)).sum ≤ 2 * n := Nat.digit_sum_le p (2 * n)
  have hmul : (p - 1) * padicValNat p (2 * n).factorial =
      (p - 1) * padicValNat p ((2 * n).choose n) + 2 * ((p - 1) * padicValNat p n.factorial) := by
    rw [hval]
    ring
  have hv1 : 1 ≤ padicValNat p ((2 * n).choose n) := by
    rw [← Nat.centralBinom_eq_two_mul_choose]
    exact one_le_padicValNat_of_dvd (Nat.centralBinom_pos n).ne' hdvd
  have hpos : 1 ≤ (p - 1) * padicValNat p ((2 * n).choose n) :=
    Nat.mul_pos (by have := hp.two_le; omega) hv1
  omega
