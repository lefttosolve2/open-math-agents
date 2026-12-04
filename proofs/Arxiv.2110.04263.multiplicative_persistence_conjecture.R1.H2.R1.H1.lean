import OMAReductions.R_Arxiv_2110_04263_multiplicative_persistence_conjecture_R1_H2_R1

/-!
# Proof of `Arxiv.2110.04263.multiplicative_persistence_conjecture.R1.H2.R1.H1`

Discharges the single-digit case `(b, c, d) = (0, 0, 0)`, peels the trailing digit `5` from
`3 ^ b * 5 ^ (c + 1) * 7 ^ d`, and handles even `digitProduct (m / 10)` via divisibility by `10`.
-/

open Arxiv.«2110.04263»

private lemma digitProduct_eq_prod_digits {n : ℕ} (hn : 0 < n) :
    digitProduct n = (Nat.digits 10 n).prod := by
  cases n with
  | zero => omega
  | succ k => rfl

private lemma digitProduct_eq_zero_of_ten_dvd {n : ℕ} (hn : 10 ∣ n) :
    digitProduct n = 0 := by
  cases n with
  | zero => rfl
  | succ k =>
    rw [digitProduct, Nat.digits_def' (by decide) (Nat.succ_pos k),
      Nat.mod_eq_zero_of_dvd hn, List.prod_cons, zero_mul]

private lemma odd_three_five_seven (b c d : ℕ) :
    Odd (3 ^ b * 5 ^ (c + 1) * 7 ^ d) := by
  refine Odd.mul (Odd.mul ?_ ?_) ?_
  · exact Odd.pow (by decide)
  · exact Odd.pow (by decide)
  · exact Odd.pow (by decide)

private lemma ten_le_of_pos_exp {b c d : ℕ} (hpos : 1 ≤ b ∨ 1 ≤ c ∨ 1 ≤ d) :
    10 ≤ 3 ^ b * 5 ^ (c + 1) * 7 ^ d := by
  have h3 : 1 ≤ 3 ^ b := Nat.one_le_pow b 3 (by decide)
  have h5 : 5 ≤ 5 ^ (c + 1) := by
    calc 5 = 5 ^ 1 := by decide
      _ ≤ 5 ^ (c + 1) := Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (Nat.zero_le c))
  have h7 : 1 ≤ 7 ^ d := Nat.one_le_pow d 7 (by decide)
  rcases hpos with hb | hc | hd
  · have h3' : 3 ≤ 3 ^ b := by
      calc 3 = 3 ^ 1 := by decide
        _ ≤ 3 ^ b := Nat.pow_le_pow_right (by decide) hb
    calc 10 ≤ 3 * 5 * 1 := by decide
      _ ≤ 3 ^ b * 5 ^ (c + 1) * 7 ^ d :=
        Nat.mul_le_mul (Nat.mul_le_mul h3' h5) h7
  · have h5' : 25 ≤ 5 ^ (c + 1) := by
      calc 25 = 5 ^ 2 := by decide
        _ ≤ 5 ^ (c + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    calc 10 ≤ 1 * 25 * 1 := by decide
      _ ≤ 3 ^ b * 5 ^ (c + 1) * 7 ^ d :=
        Nat.mul_le_mul (Nat.mul_le_mul h3 h5') h7
  · have h7' : 7 ≤ 7 ^ d := by
      calc 7 = 7 ^ 1 := by decide
        _ ≤ 7 ^ d := Nat.pow_le_pow_right (by decide) hd
    calc 10 ≤ 1 * 5 * 7 := by decide
      _ ≤ 3 ^ b * 5 ^ (c + 1) * 7 ^ d :=
        Nat.mul_le_mul (Nat.mul_le_mul h3 h5) h7'

theorem OMA.solution : OMA.R_Arxiv_2110_04263_multiplicative_persistence_conjecture_R1_H2_R1.H1 := by
  intro h b c d
  by_cases h0 : b = 0 ∧ c = 0 ∧ d = 0
  · rcases h0 with ⟨rfl, rfl, rfl⟩
    have h5 : 3 ^ 0 * 5 ^ (0 + 1) * 7 ^ 0 = 5 := by decide
    rw [h5]
    have hfix : (digitProduct^[10]) 5 = 5 :=
      Function.iterate_fixed (digit_product_eq_of_lt_ten (by decide)) 10
    omega
  · have hpos : 1 ≤ b ∨ 1 ≤ c ∨ 1 ≤ d := by omega
    set m := 3 ^ b * 5 ^ (c + 1) * 7 ^ d with hm_def
    have hm_ge : 10 ≤ m := ten_le_of_pos_exp hpos
    have hm_pos : 0 < m := by omega
    have hdiv_pos : 0 < m / 10 := by omega
    have hmod5 : m % 5 = 0 := by
      apply Nat.mod_eq_zero_of_dvd
      refine ⟨3 ^ b * 5 ^ c * 7 ^ d, ?_⟩
      rw [hm_def, pow_succ]
      ring
    have hmod2 : m % 2 = 1 := Nat.odd_iff.mp (odd_three_five_seven b c d)
    have hmod10 : m % 10 = 5 := by omega
    have hstep : digitProduct m = 5 * digitProduct (m / 10) := by
      rw [digitProduct_eq_prod_digits hm_pos,
        Nat.digits_def' (by decide) hm_pos,
        hmod10, List.prod_cons,
        ← digitProduct_eq_prod_digits hdiv_pos]
    rw [Function.iterate_succ_apply digitProduct 9 m, hstep]
    rcases Nat.even_or_odd (digitProduct (m / 10)) with heven | hodd
    · rcases heven with ⟨k, hk⟩
      have hdvd : 10 ∣ 5 * digitProduct (m / 10) := ⟨k, by omega⟩
      rw [Function.iterate_succ_apply digitProduct 8,
        digitProduct_eq_zero_of_ten_dvd hdvd,
        Function.iterate_fixed digitProduct_zero 8]
      decide
    · exact h b c d hpos hodd
