import OMAReductions.R_CasasAlvero_casas_alvero_conjecture_R2_H2_R1
import Mathlib

/-!
Reduction of `CasasAlvero.casas_alvero_conjecture.R2.H2.R1.H3` (centered Casas-Alvero conjecture
in open degrees `d ≥ 12`, neither prime power nor twice a prime power) by proving `Q.IsRoot 0`,
discharging degrees `13` (prime) and `14 = 2 * 7` (twice a prime), and proving the existence of
two distinct prime divisors of `Q.natDegree`, then splitting the smallest open degree `d = 12`
(`H1`) from `d ≥ 15` (`H2`).
-/

namespace OMA.R_CasasAlvero_casas_alvero_conjecture_R2_H2_R1_H3_R1

open Polynomial CasasAlvero

private lemma fifteen_le_of_gt_twelve {d : ℕ} (hd : 12 < d)
    (h1 : ¬ IsPrimePow d) (h2 : ¬ (2 ∣ d ∧ IsPrimePow (d / 2))) : 15 ≤ d := by
  by_contra hlt
  have h14 : d ≤ 14 := by omega
  interval_cases d
  · exact h1 (by decide : Nat.Prime 13).isPrimePow
  · exact h2 ⟨by decide, (by decide : Nat.Prime 7).isPrimePow⟩

private lemma exists_two_distinct_prime_factors {d : ℕ} (hd : 2 ≤ d) (hnp : ¬ IsPrimePow d) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ d ∧ q ∣ d := by
  have hd0 : d ≠ 0 := by omega
  have hd1 : d ≠ 1 := by omega
  set p := d.minFac
  have hp : p.Prime := Nat.minFac_prime hd1
  have hpd : p ∣ d := Nat.minFac_dvd d
  set k := d.factorization p
  have hk_pos : 0 < k := hp.factorization_pos_of_dvd hd0 hpd
  set m := d / p ^ k
  have hpk_dvd : p ^ k ∣ d := Nat.ordProj_dvd d p
  have hmul : p ^ k * m = d := Nat.mul_div_cancel' hpk_dvd
  have hnot_dvd : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hd0
  have hm_ne_zero : m ≠ 0 := by
    intro hm0
    rw [hm0, mul_zero] at hmul
    exact hd0 hmul.symm
  have hm_ne_one : m ≠ 1 := by
    intro hm1
    rw [hm1, mul_one] at hmul
    exact hnp ⟨p, k, hp.prime, hk_pos, hmul⟩
  set q := m.minFac
  have hq : q.Prime := Nat.minFac_prime hm_ne_one
  have hqm : q ∣ m := Nat.minFac_dvd m
  have hqd : q ∣ d := dvd_trans hqm (by rw [← hmul]; exact dvd_mul_left m (p ^ k))
  have hpq : p ≠ q := by
    intro hEq
    exact hnot_dvd (hEq ▸ hqm)
  exact ⟨p, q, hp, hq, hpq, hpd, hqd⟩

/-- Smallest open degree `d = 12` of the centered Casas-Alvero conjecture in characteristic zero. -/
def H1 : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] (Q : K[X]),
    Q.Monic → Q.natDegree = 12 → Q.IsRoot 0 →
    Q.coeff 11 = 0 → Q.coeff 0 = 0 →
    HasCasasAlveroProp Q → Q = X ^ 12

/-- Higher open degrees `d ≥ 15` (neither prime power nor twice a prime power, hence divisible by
at least two distinct primes) of the centered Casas-Alvero conjecture in characteristic zero. -/
def H2 : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] (Q : K[X]),
    Q.Monic → 15 ≤ Q.natDegree →
    ¬ IsPrimePow Q.natDegree → ¬ (2 ∣ Q.natDegree ∧ IsPrimePow (Q.natDegree / 2)) →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ Q.natDegree ∧ q ∣ Q.natDegree) →
    Q.IsRoot 0 → Q.coeff (Q.natDegree - 1) = 0 → Q.coeff 0 = 0 →
    HasCasasAlveroProp Q → Q = X ^ Q.natDegree

theorem main : H1 → H2 → OMA.R_CasasAlvero_casas_alvero_conjecture_R2_H2_R1.H3 := by
  intro h1 h2 K _ _ Q hQm hd12 hnp h2np hpred h0 hca
  have hroot0 : Q.IsRoot 0 := by
    rw [Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero]
    exact h0
  rcases eq_or_lt_of_le hd12 with hdEq | hdGt
  · have hd_eq12 : Q.natDegree = 12 := hdEq.symm
    rw [hd_eq12]
    exact h1 Q hQm hd_eq12 hroot0 (by simpa [hd_eq12] using hpred) h0 hca
  · have hd15 : 15 ≤ Q.natDegree := fifteen_le_of_gt_twelve hdGt hnp h2np
    have hfac := exists_two_distinct_prime_factors (by omega : 2 ≤ Q.natDegree) hnp
    exact h2 Q hQm hd15 hnp h2np hfac hroot0 hpred h0 hca

end OMA.R_CasasAlvero_casas_alvero_conjecture_R2_H2_R1_H3_R1
