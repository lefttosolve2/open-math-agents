import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R1_H3_R3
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

private lemma mod_pow_succ_eq {n p r : ℕ} (hp : 0 < p) :
    n % p ^ (r + 1) = ((n / p ^ r) % p) * p ^ r + n % p ^ r := by
  let q := n / p ^ r
  have hpr : 0 < p ^ r := pow_pos hp r
  have hlt1 : n % p ^ r < p ^ r := Nat.mod_lt n hpr
  have hlt2 : q % p < p := Nat.mod_lt q hp
  have hlow_lt : (q % p) * p ^ r + n % p ^ r < p ^ (r + 1) := by
    calc
      (q % p) * p ^ r + n % p ^ r < (q % p) * p ^ r + p ^ r := Nat.add_lt_add_left hlt1 _
      _ = (q % p + 1) * p ^ r := by ring
      _ ≤ p * p ^ r := Nat.mul_le_mul_right _ hlt2
      _ = p ^ (r + 1) := by rw [pow_succ']
  have hdecomp : n = ((q % p) * p ^ r + n % p ^ r) + p ^ (r + 1) * (q / p) := by
    have hn1 := (Nat.div_add_mod n (p ^ r)).symm
    have hq1 := (Nat.div_add_mod q p).symm
    calc
      n = p ^ r * q + n % p ^ r := hn1
      _ = p ^ r * (p * (q / p) + q % p) + n % p ^ r := by rw [← hq1]
      _ = ((q % p) * p ^ r + n % p ^ r) + (p * p ^ r) * (q / p) := by ring
      _ = ((q % p) * p ^ r + n % p ^ r) + p ^ (r + 1) * (q / p) := by rw [pow_succ']
  conv_lhs => rw [hdecomp]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlow_lt]

private lemma digit_facts_of_pow_dvd {p a n j : ℕ} (hp : p.Prime) (hj1 : 1 ≤ j) (hja : j ≤ a)
    (hdvd : p ^ a ∣ n + 1) :
    p ≤ 2 * ((n / p ^ (j - 1)) % p) ∧ j < Nat.log p n + 2 := by
  let r := j - 1
  have hrj : r + 1 = j := by dsimp [r]; omega
  have hdj : p ^ (r + 1) ∣ n + 1 := hrj.symm ▸ (pow_dvd_pow p hja).trans hdvd
  have hdr : p ^ r ∣ n + 1 := (pow_dvd_pow p (Nat.le_succ r)).trans hdj
  have hm1 : n % p ^ (r + 1) = p ^ (r + 1) - 1 := mod_eq_pred_of_pow_dvd hp hdj
  have hm0 : n % p ^ r = p ^ r - 1 := mod_eq_pred_of_pow_dvd hp hdr
  have heq := mod_pow_succ_eq (n := n) (r := r) hp.pos
  rw [hm1, hm0] at heq
  have hpr1 : 1 ≤ p ^ r := Nat.one_le_pow r p hp.pos
  have hps : p ^ (r + 1) = p * p ^ r := pow_succ' p r
  have h2p : 2 ≤ p := hp.two_le
  have hmul_eq : ((n / p ^ r) % p) * p ^ r = (p - 1) * p ^ r := by
    have hps' : p ^ (r + 1) = (p - 1) * p ^ r + p ^ r := by
      calc
        p ^ (r + 1) = ((p - 1) + 1) * p ^ r := by rw [hps, Nat.sub_add_cancel (by omega : 1 ≤ p)]
        _ = (p - 1) * p ^ r + p ^ r := by ring
    omega
  have hdig : (n / p ^ r) % p = p - 1 :=
    Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos r) hmul_eq
  refine ⟨by change p ≤ 2 * ((n / p ^ r) % p); rw [hdig]; omega, ?_⟩
  rcases Nat.eq_zero_or_pos r with hr0 | hrpos
  · omega
  · have hpj_le : p ^ (r + 1) ≤ n + 1 := Nat.le_of_dvd (by omega) hdj
    have h2pr : 2 * p ^ r ≤ p ^ (r + 1) := by
      rw [hps]
      exact Nat.mul_le_mul_right _ h2p
    have hpr_le_n : p ^ r ≤ n := by omega
    have hr_log : r ≤ Nat.log p n := Nat.le_log_of_pow_le hp.one_lt hpr_le_n
    omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R1_H3_R3.H2 := by
  intro p a n hp _ hdvd
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  · have hsub : Icc 1 a ⊆ (Ico 1 (Nat.log p n + 2)).filter (fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p)) := by
      intro j hj
      obtain ⟨hj1, hja⟩ := Finset.mem_Icc.mp hj
      obtain ⟨hdig, hlt⟩ := digit_facts_of_pow_dvd hp hj1 hja hdvd
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj1, hlt⟩, hdig⟩
    have hcard : (Icc 1 a).card = a := by simp
    rw [← hcard]
    exact Finset.card_le_card hsub
