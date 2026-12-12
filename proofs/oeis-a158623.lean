import OMAStatements.S_oeis_a158623

open OMA.S_oeis_a158623

lemma F (m : ℕ) (hm : 2 ≤ m) : fraction m = 2 * ((m : ℚ) ^ 2 + m + 1) / (3 * m * (m + 1)) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num [fraction]
  | succ k hk ih =>
    rw [fraction, Finset.prod_Icc_succ_top (by omega), ← fraction, ih]
    push_cast
    field_simp
    ring

lemma L (m : ℕ) (hm : 2 ≤ m) : 2 * term m = (if m % 3 = 1 then 1 else 3) * (m * (m + 1)) := by
  obtain ⟨t, ht⟩ := Nat.even_mul_succ_self m
  have P : 0<t := by nlinarith
  have h : fraction m = mkRat ((2*t+1 : ℕ):ℤ) (3*t) := by
    rw [←Rat.divInt_ofNat, Rat.divInt_eq_div, F m hm]
    push_cast
    qify at ht
    field_simp
    linear_combination -ht
  have C : (2*t+1).Coprime t := by simp [Nat.coprime_mul_right_add_left]
  rw [term,h,Rat.den_mkRat,Int.natAbs_natCast,if_neg (by omega),C.symm.gcd_mul_right_cancel 3,Nat.gcd_rec]
  have E := Nat.mul_mod m (m+1) 3
  have H : (2*t+1)%3 = if m%3=1 then 0 else 1 := by
    rcases (by omega : m%3=0 ∨ m%3=1 ∨ m%3=2) with e|e|e <;> rw [e] at E ⊢ <;> norm_num at E ⊢ <;> omega
  rw [H]
  split_ifs <;> simp [ht,two_mul,mul_add]

theorem OMA.solution : type_of% @OMA.S_oeis_a158623.main := by
  intro n hn
  have := L n hn
  have := L (n + 3) (by omega)
  have := L (n + 6) (by omega)
  have := L (n + 9) (by omega)
  split_ifs at * <;> (try omega) <;> linarith
