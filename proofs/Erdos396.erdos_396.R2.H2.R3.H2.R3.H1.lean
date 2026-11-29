import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3

open Finset

private lemma legendre_digits_sum {p : ℕ} (hp : 1 < p) :
    ∀ L m : ℕ, m < p ^ (L + 1) →
      (p - 1) * (∑ j ∈ range L, m / p ^ (j + 1)) + (Nat.digits p m).sum = m := by
  intro L
  induction L with
  | zero =>
    intro m hm
    simp only [range_zero, sum_empty, mul_zero, zero_add]
    rw [pow_one] at hm
    by_cases hm0 : m = 0
    · subst hm0
      simp
    · rw [Nat.digits_def' hp (Nat.pos_of_ne_zero hm0),
          Nat.div_eq_of_lt hm, Nat.mod_eq_of_lt hm, Nat.digits_zero]
      simp
  | succ L ih =>
    intro m hm
    by_cases hm0 : m = 0
    · subst hm0
      simp
    · have hdiv_lt : m / p < p ^ (L + 1) := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        simpa [pow_succ] using hm
      have hih := ih (m / p) hdiv_lt
      have hsum :
          ∑ j ∈ range (L + 1), m / p ^ (j + 1) =
            m / p + ∑ j ∈ range L, (m / p) / p ^ (j + 1) := by
        rw [Finset.sum_range_succ']
        have hcong :
            ∑ j ∈ range L, m / p ^ (j + 1 + 1) =
              ∑ j ∈ range L, (m / p) / p ^ (j + 1) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [pow_succ', ← Nat.div_div_eq_div_mul]
        rw [hcong, pow_one, add_comm]
      have hdig : (Nat.digits p m).sum = m % p + (Nat.digits p (m / p)).sum := by
        rw [Nat.digits_def' hp (Nat.pos_of_ne_zero hm0), List.sum_cons]
      have hdm := Nat.div_add_mod m p
      rw [hsum, hdig]
      have hmul : (p - 1) * (m / p) + m / p = p * (m / p) := by
        have hp1 : 1 ≤ p := by omega
        calc
          (p - 1) * (m / p) + m / p = (p - 1 + 1) * (m / p) := by ring
          _ = p * (m / p) := by rw [Nat.sub_add_cancel hp1]
      linarith

private lemma two_mul_div_le (n m : ℕ) : 2 * (n / m) ≤ (2 * n) / m := by
  by_cases hm : m = 0
  · subst hm
    simp
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    rw [Nat.le_div_iff_mul_le hm_pos]
    have hdm := Nat.div_add_mod n m
    calc
      2 * (n / m) * m = 2 * (m * (n / m)) := by ring
      _ ≤ 2 * n := by omega

private lemma two_mul_div_eq_of_small {n p : ℕ} (hp : 0 < p) (hsmall : 2 * (n % p) < p) :
    (2 * n) / p = 2 * (n / p) := by
  have hdecomp : 2 * n = p * (2 * (n / p)) + 2 * (n % p) := by
    have := Nat.div_add_mod n p
    linarith
  rw [hdecomp, Nat.mul_add_div hp, Nat.div_eq_of_lt hsmall, add_zero]

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3.H1 := by
  intro n p hp hsmall
  have hp1 : 1 < p := hp.one_lt
  set L : ℕ := 2 * n
  have h2n_lt : 2 * n < p ^ (L + 1) := by
    have h1 : 2 * n < 2 ^ (2 * n) := Nat.lt_two_pow_self
    have h2 : 2 ^ (2 * n) ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : 2 ^ (L + 1) ≤ p ^ (L + 1) := Nat.pow_le_pow_left hp.two_le (L + 1)
    omega
  have hn_lt : n < p ^ (L + 1) := by omega
  have hid_n := legendre_digits_sum hp1 L n hn_lt
  have hid_2n := legendre_digits_sum hp1 L (2 * n) h2n_lt
  set Sn : ℕ := ∑ j ∈ range L, n / p ^ (j + 1)
  set S2n : ℕ := ∑ j ∈ range L, (2 * n) / p ^ (j + 1)
  have hS_le : 2 * Sn ≤ S2n := by
    change 2 * (∑ j ∈ range L, n / p ^ (j + 1)) ≤ ∑ j ∈ range L, (2 * n) / p ^ (j + 1)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => two_mul_div_le n (p ^ (j + 1))
  have hbalance :
      (p - 1) * S2n + (Nat.digits p (2 * n)).sum =
        2 * ((p - 1) * Sn + (Nat.digits p n).sum) := by
    change (p - 1) * S2n + (Nat.digits p (2 * n)).sum =
      2 * ((p - 1) * Sn + (Nat.digits p n).sum)
    omega
  have hp_sub : 1 ≤ p - 1 := by omega
  constructor
  · intro hdig_lt
    have hS_lt : 2 * Sn < S2n := by
      by_contra hge
      push Not at hge
      have hEq : S2n = 2 * Sn := le_antisymm hge hS_le
      rw [hEq] at hbalance
      nlinarith
    have hex : ∃ j ∈ range L, 2 * (n / p ^ (j + 1)) < (2 * n) / p ^ (j + 1) := by
      by_contra hall
      push Not at hall
      have hge : S2n ≤ 2 * Sn := by
        change ∑ j ∈ range L, (2 * n) / p ^ (j + 1) ≤ 2 * (∑ j ∈ range L, n / p ^ (j + 1))
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j hj => hall j hj
      omega
    obtain ⟨j, _, hj_lt⟩ := hex
    have hj_ne0 : j ≠ 0 := by
      intro h0
      subst h0
      rw [zero_add, pow_one, two_mul_div_eq_of_small hp.pos hsmall] at hj_lt
      omega
    have hj2 : 2 ≤ j + 1 := by omega
    have hpos_div : 1 ≤ (2 * n) / p ^ (j + 1) := by omega
    have hpj_le : p ^ (j + 1) ≤ 2 * n := by
      have := (Nat.le_div_iff_mul_le (pow_pos hp.pos (j + 1))).mp hpos_div
      simpa using this
    have hp2 : p ^ 2 ≤ 2 * n := (Nat.pow_le_pow_right hp.pos hj2).trans hpj_le
    exact ⟨hp2, j + 1, hj2, hj_lt⟩
  · rintro ⟨_, j, hj2, hj_lt⟩
    have hpos_div : 1 ≤ (2 * n) / p ^ j := by
      change 1 ≤ L / p ^ j
      omega
    have hpj_le : p ^ j ≤ 2 * n := by
      have := (Nat.le_div_iff_mul_le (pow_pos hp.pos j)).mp hpos_div
      simpa using this
    have hj_le_L : j ≤ L := by
      by_contra hgt
      push Not at hgt
      have hpow_ge : p ^ (L + 1) ≤ p ^ j := Nat.pow_le_pow_right hp.pos (by omega)
      omega
    have hj_mem : j - 1 ∈ range L := Finset.mem_range.mpr (by omega)
    have hS_lt : 2 * Sn < S2n := by
      change 2 * (∑ i ∈ range L, n / p ^ (i + 1)) < ∑ i ∈ range L, (2 * n) / p ^ (i + 1)
      rw [Finset.mul_sum]
      refine Finset.sum_lt_sum (fun i _ => two_mul_div_le n (p ^ (i + 1))) ?_
      refine ⟨j - 1, hj_mem, ?_⟩
      have hsub : j - 1 + 1 = j := by omega
      rw [hsub]
      exact hj_lt
    nlinarith
