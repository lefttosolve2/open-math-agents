import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3
import Mathlib

namespace E396W49913H1

lemma digits_sum_step {p : ℕ} (hp : 1 < p) (m : ℕ) :
    (Nat.digits p m).sum = m % p + (Nat.digits p (m / p)).sum := by
  rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
  · simp
  · rw [Nat.digits_def' hp hm, List.sum_cons]

lemma legendre_digits {p : ℕ} (hp : 1 < p) :
    ∀ B m : ℕ, m < p ^ B →
      (Nat.digits p m).sum + (p - 1) * ∑ j ∈ Finset.range B, m / p ^ (j + 1) = m := by
  intro B
  induction B with
  | zero =>
    intro m hm
    have hm0 : m = 0 := by simpa using hm
    subst hm0
    simp
  | succ B ih =>
    intro m hm
    have hdiv_lt : m / p < p ^ B := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      simpa [pow_succ] using hm
    have hih := ih (m / p) hdiv_lt
    have hsum : ∑ j ∈ Finset.range (B + 1), m / p ^ (j + 1) =
        (∑ k ∈ Finset.range B, (m / p) / p ^ (k + 1)) + m / p := by
      rw [Finset.sum_range_succ' (fun j => m / p ^ (j + 1)) B]
      simp only [Nat.zero_add, pow_one]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show k + 1 + 1 = 1 + (k + 1) by omega, pow_add, pow_one, Nat.div_div_eq_div_mul]
    rw [digits_sum_step hp m, hsum, mul_add]
    have h1 : (Nat.digits p (m / p)).sum +
        (p - 1) * ∑ k ∈ Finset.range B, (m / p) / p ^ (k + 1) = m / p := hih
    have h2 : m % p + p * (m / p) = m := Nat.mod_add_div m p
    have h3 : m / p + (p - 1) * (m / p) = p * (m / p) := by
      have hp1 : 1 + (p - 1) = p := by omega
      calc m / p + (p - 1) * (m / p)
          = (1 + (p - 1)) * (m / p) := by ring
        _ = p * (m / p) := by rw [hp1]
    omega

lemma two_mul_div_le (n d : ℕ) : 2 * (n / d) ≤ (2 * n) / d := by
  rcases eq_or_lt_of_le (Nat.zero_le d) with rfl | hd
  · simp
  · rw [Nat.le_div_iff_mul_le hd]
    calc 2 * (n / d) * d
        = 2 * (n / d * d) := by ring
      _ ≤ 2 * n := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self n d)

end E396W49913H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3.H1 := by
  intro n p hp hsmall
  have hp1 : 1 < p := hp.one_lt
  let B := 2 * n + 1
  have hpowB : B < p ^ B := Nat.lt_pow_self hp1
  have hln := E396W49913H1.legendre_digits hp1 B n (by omega)
  have hl2n := E396W49913H1.legendre_digits hp1 B (2 * n) (by omega)
  have h2mul : 2 * ((p - 1) * ∑ j ∈ Finset.range B, n / p ^ (j + 1)) =
      (p - 1) * ∑ j ∈ Finset.range B, 2 * (n / p ^ (j + 1)) := by
    calc 2 * ((p - 1) * ∑ j ∈ Finset.range B, n / p ^ (j + 1))
        = (p - 1) * (2 * ∑ j ∈ Finset.range B, n / p ^ (j + 1)) := by ring
      _ = (p - 1) * ∑ j ∈ Finset.range B, 2 * (n / p ^ (j + 1)) := by rw [Finset.mul_sum]
  have hdiv1 : (2 * n) / p = 2 * (n / p) := by
    have heq : 2 * n = 2 * (n % p) + p * (2 * (n / p)) := by
      have h := (Nat.div_add_mod n p).symm
      calc 2 * n = 2 * (p * (n / p) + n % p) := congrArg (2 * ·) h
        _ = 2 * (n % p) + p * (2 * (n / p)) := by ring
    rw [heq, Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt hsmall, zero_add]
  have hiff_sum : (Nat.digits p (2 * n)).sum < 2 * (Nat.digits p n).sum ↔
      ∑ j ∈ Finset.range B, 2 * (n / p ^ (j + 1)) <
        ∑ j ∈ Finset.range B, (2 * n) / p ^ (j + 1) := by
    have hpm1 : 0 < p - 1 := by omega
    constructor
    · intro hlt
      have hm : (p - 1) * ∑ j ∈ Finset.range B, 2 * (n / p ^ (j + 1)) <
          (p - 1) * ∑ j ∈ Finset.range B, (2 * n) / p ^ (j + 1) := by omega
      exact (Nat.mul_lt_mul_left hpm1).mp hm
    · intro hlt
      have hm : (p - 1) * ∑ j ∈ Finset.range B, 2 * (n / p ^ (j + 1)) <
          (p - 1) * ∑ j ∈ Finset.range B, (2 * n) / p ^ (j + 1) :=
        (Nat.mul_lt_mul_left hpm1).mpr hlt
      omega
  rw [hiff_sum]
  constructor
  · intro hlt
    obtain ⟨j, hjB, hjlt⟩ := Finset.exists_lt_of_sum_lt hlt
    have hj_ne0 : j ≠ 0 := by
      rintro rfl
      simp only [Nat.zero_add, pow_one, hdiv1, lt_self_iff_false] at hjlt
    have hj2 : 2 ≤ j + 1 := by omega
    have hpos_div : 1 ≤ (2 * n) / p ^ (j + 1) := by omega
    have hpj_le : p ^ (j + 1) ≤ 2 * n := by
      simpa using (Nat.le_div_iff_mul_le (pow_pos hp.pos (j + 1))).mp hpos_div
    have hp2_le : p ^ 2 ≤ p ^ (j + 1) := Nat.pow_le_pow_right hp.pos hj2
    exact ⟨hp2_le.trans hpj_le, j + 1, hj2, hjlt⟩
  · rintro ⟨_, j, hj2, hjlt⟩
    have hpos_div : 1 ≤ (2 * n) / p ^ j := by omega
    have hpj_le : p ^ j ≤ 2 * n := by
      simpa using (Nat.le_div_iff_mul_le (pow_pos hp.pos j)).mp hpos_div
    have hj_lt_pow : j < p ^ j := Nat.lt_pow_self hp1
    have hjm1_mem : j - 1 ∈ Finset.range B := Finset.mem_range.mpr (by omega)
    have hjm1_eq : j - 1 + 1 = j := by omega
    exact Finset.sum_lt_sum
      (fun i _ => E396W49913H1.two_mul_div_le n (p ^ (i + 1)))
      ⟨j - 1, hjm1_mem, by simpa [hjm1_eq] using hjlt⟩
