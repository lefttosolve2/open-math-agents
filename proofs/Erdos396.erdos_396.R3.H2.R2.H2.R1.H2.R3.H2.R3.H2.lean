import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R3
import Mathlib

open Finset

private lemma lt_two_pow_self_aux (m : ℕ) : m < 2 ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Nat.pow_succ]
    omega

private lemma mod_eq_pred_of_pow_dvd {p j n : ℕ} (hp : p.Prime) (hdvd : p ^ j ∣ n + 1) :
    n % p ^ j = p ^ j - 1 := by
  obtain ⟨c, hc⟩ := hdvd
  have hc1 : 1 ≤ c := by
    by_contra h0
    have hc0 : c = 0 := by omega
    subst hc0
    omega
  have hpj : 1 ≤ p ^ j := Nat.one_le_pow j p hp.pos
  have hmul : p ^ j * (c - 1) + p ^ j = p ^ j * c := by
    cases c with
    | zero => omega
    | succ m => simp [Nat.mul_succ]
  have hn_eq : n = (p ^ j - 1) + p ^ j * (c - 1) := by omega
  conv_lhs => rw [hn_eq]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : p ^ j - 1 < p ^ j)]

private lemma carry_facts_of_pow_dvd {p a n j : ℕ} (hp : p.Prime) (hj1 : 1 ≤ j) (hja : j ≤ a)
    (hdvd : p ^ a ∣ n + 1) :
    1 ≤ n ∧ p ^ j ≤ n + 1 ∧ p ^ j ≤ 2 * (n % p ^ j) ∧ j ≤ Nat.log p (2 * n) := by
  have hdj : p ^ j ∣ n + 1 := (pow_dvd_pow p hja).trans hdvd
  have hpj2 : 2 ≤ p ^ j := calc
    2 ≤ p ^ 1 := by simpa using hp.two_le
    _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj1
  have hpj_le : p ^ j ≤ n + 1 := Nat.le_of_dvd (by omega) hdj
  have hn1 : 1 ≤ n := by omega
  have hmod : n % p ^ j = p ^ j - 1 := mod_eq_pred_of_pow_dvd hp hdj
  refine ⟨hn1, hpj_le, by rw [hmod]; omega, ?_⟩
  exact Nat.le_log_of_pow_le hp.one_lt (by omega : p ^ j ≤ 2 * n)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R3.H2 := by
  intro p a n hp _ hdvd
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  · have hsub : Icc 1 a ⊆ (Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
      intro j hj
      obtain ⟨hj1, hja⟩ := Finset.mem_Icc.mp hj
      obtain ⟨_, _, hcarry, hlog⟩ := carry_facts_of_pow_dvd hp hj1 hja hdvd
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, hlog⟩, hcarry⟩
    have hcard : (Icc 1 a).card = a := by simp
    rw [← hcard]
    exact Finset.card_le_card hsub
