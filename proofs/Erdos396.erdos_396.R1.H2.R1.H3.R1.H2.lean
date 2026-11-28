import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1
import Mathlib

/-!
# Pre-verified proof of PR #40765 H2 (`Erdos396.erdos_396.R1.H2.R1.H3.R1.H2`)
If `(L!)^2 ∣ n + 1` and `L ≤ n`, then `Nat.Coprime (n.choose L) L!`.
Credit: @DPS0340
-/

namespace Scratch40765H2

open Finset

private lemma factorization_sub_eq_of_pow_dvd {p a b E : ℕ} (hp : p.Prime)
    (ha : a ≠ 0) (hb : b ≠ 0) (hdvd : p ^ E ∣ a + b) (hlt : b.factorization p < E) :
    a.factorization p = b.factorization p := by
  set v := b.factorization p
  have hvb : p ^ v ∣ b := Nat.ordProj_dvd b p
  have hv_le : p ^ v ∣ a + b := dvd_trans (Nat.pow_dvd_pow p (by omega)) hdvd
  have hva : p ^ v ∣ a := (Nat.dvd_add_left hvb).mp hv_le
  have hge : v ≤ a.factorization p := (hp.pow_dvd_iff_le_factorization ha).mp hva
  have hnot : ¬ (v + 1 ≤ a.factorization p) := by
    intro hge1
    have ha1 : p ^ (v + 1) ∣ a := (hp.pow_dvd_iff_le_factorization ha).mpr hge1
    have hab1 : p ^ (v + 1) ∣ a + b := dvd_trans (Nat.pow_dvd_pow p (by omega)) hdvd
    have hb1 : p ^ (v + 1) ∣ b := (Nat.dvd_add_right ha1).mp hab1
    have hle1 : v + 1 ≤ v := (hp.pow_dvd_iff_le_factorization hb).mp hb1
    omega
  omega

private lemma factorial_eq_prod_range (m : ℕ) : m.factorial = ∏ i ∈ range m, (i + 1) := by
  induction m with
  | zero => simp
  | succ k ih => rw [Nat.factorial_succ, Finset.prod_range_succ, ← ih, mul_comm]

theorem h2 :
    ∀ n L : ℕ, L ≤ n → L.factorial ^ 2 ∣ n + 1 →
      Nat.Coprime (n.choose L) L.factorial := by
  intro n L hLn hdvd
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne1
  obtain ⟨p, hp, hpgcd⟩ := Nat.exists_prime_and_dvd hne1
  have hp_choose : p ∣ n.choose L := dvd_trans hpgcd (Nat.gcd_dvd_left _ _)
  have hp_fac : p ∣ L.factorial := dvd_trans hpgcd (Nat.gcd_dvd_right _ _)
  have hfac_ne : L.factorial ≠ 0 := (Nat.factorial_pos L).ne'
  have hch_ne : n.choose L ≠ 0 := (Nat.choose_pos hLn).ne'
  set v := L.factorial.factorization p
  have hv_pos : 1 ≤ v := by
    have : p ^ 1 ∣ L.factorial := by simpa using hp_fac
    exact (hp.pow_dvd_iff_le_factorization hfac_ne).mp this
  have hp2v_dvd : p ^ (2 * v) ∣ n + 1 := by
    have h1 : (p ^ v) ^ 2 ∣ L.factorial ^ 2 := pow_dvd_pow_of_dvd (Nat.ordProj_dvd L.factorial p) 2
    rw [← pow_mul, mul_comm v 2] at h1
    exact dvd_trans h1 hdvd
  have hdesc_eq : (n.descFactorial L).factorization p = L.factorial.factorization p := by
    have h1 : (n.descFactorial L).factorization p = ∑ i ∈ range L, (n - i).factorization p := by
      rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod]
      · simp only [Finsupp.finsetSum_apply]
      · intro i hi
        have := Finset.mem_range.mp hi
        omega
    have h2 : L.factorial.factorization p = ∑ i ∈ range L, (i + 1).factorization p := by
      have hfac_prod : L.factorial = ∏ i ∈ range L, (i + 1) := factorial_eq_prod_range L
      rw [hfac_prod, Nat.factorization_prod]
      · simp only [Finsupp.finsetSum_apply]
      · intro i _
        exact Nat.succ_ne_zero i
    rw [h1, h2]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_lt : i < L := Finset.mem_range.mp hi
    have hi1_dvd : i + 1 ∣ L.factorial := Nat.dvd_factorial (Nat.succ_pos i) hi_lt
    have hi1_le : (i + 1).factorization p ≤ v :=
      (Nat.factorization_le_iff_dvd (Nat.succ_ne_zero i) hfac_ne).mpr hi1_dvd p
    have hsum : (n - i) + (i + 1) = n + 1 := by omega
    exact factorization_sub_eq_of_pow_dvd hp (by omega) (Nat.succ_ne_zero i)
      (hsum ▸ hp2v_dvd) (by omega)
  have hmul_fac : (n.descFactorial L).factorization p =
      L.factorial.factorization p + (n.choose L).factorization p := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.factorization_mul hfac_ne hch_ne]
    simp
  have hch_ge1 : 1 ≤ (n.choose L).factorization p :=
    (hp.pow_dvd_iff_le_factorization hch_ne).mp (by simpa using hp_choose)
  omega

end Scratch40765H2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1.H2 := Scratch40765H2.h2
