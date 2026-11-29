import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H1_R1_H2_R1

/-! The exact unitary divisor sum bounds the relative deficit of the core coprime to six. -/

open OMA.R_Erdos1052_erdos_1052_R4

private lemma deficit_bound (D x y m S : ℕ) (hx : 6 * D < x) (hy : 6 * D < y)
    (hm : 0 < m) (h : (1 + x) * (1 + y) * S = 2 * (x * y * m)) :
    D * (2 * m - S) < m := by
  by_cases hs : S ≤ 2 * m
  · have hsub := Nat.sub_add_cancel hs
    let t := 2 * m - S
    change D * t < m
    have ht : t + S = 2 * m := hsub
    have he : ((1 + x) * (1 + y)) * t = 2 * (1 + x + y) * m := by
      nlinarith only [congrArg (fun z : ℕ => (1 + x) * (1 + y) * z) ht, h]
    have hsmall : D * (2 * (1 + x + y)) < (1 + x) * (1 + y) := by
      nlinarith [Nat.mul_le_mul_right y hx.le, Nat.mul_le_mul_right x hy.le]
    apply lt_of_mul_lt_mul_left (a := (1 + x) * (1 + y))
    calc
      (1 + x) * (1 + y) * (D * t) = D * (((1 + x) * (1 + y)) * t) := by ring
      _ = (D * (2 * (1 + x + y))) * m := by rw [he]; ring
      _ < _ := Nat.mul_lt_mul_of_pos_right hsmall hm
    exact Nat.zero_le _
  · simp [Nat.sub_eq_zero_of_le (by omega : 2 * m ≤ S), hm]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H1_R1_H2_R1.H1 := by
  intro D
  refine ⟨6 * D + 1, ?_⟩
  intro a b m ha hb hm hc hp
  have h23 : Nat.Coprime (2 ^ a) (3 ^ b) :=
    ((by decide : Nat.Coprime 2 3).pow_left a).pow_right b
  have hc' : Nat.Coprime m (2 * 3) := hc
  obtain ⟨h2, h3⟩ := Nat.coprime_mul_iff_right.mp hc'
  have hcprod := (h2.symm.pow_left a).mul_left (h3.symm.pow_left b)
  have he := usig_of_perfect hp
  rw [usig_mul_of_coprime hcprod, usig_mul_of_coprime h23,
    usig_prime_pow Nat.prime_two (by omega : a ≠ 0),
    usig_prime_pow Nat.prime_three (by omega : b ≠ 0), usig_eq_prod hm.ne'] at he
  apply deficit_bound D (2 ^ a) (3 ^ b) m
  · exact lt_trans (by omega) a.lt_two_pow_self
  · exact lt_of_lt_of_le (lt_trans (by omega : 6 * D < b) b.lt_two_pow_self)
      (Nat.pow_le_pow_left (by decide : 2 ≤ 3) b)
  · exact hm
  · simpa only [Nat.add_comm 1] using he
