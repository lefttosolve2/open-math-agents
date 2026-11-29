import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H1_R1

-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R3.H1.R1.H2
-- Credit: @filandra

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H1_R1.H2 := by
  intro p e hp hp2 hc
  have h2 : Nat.Prime 2 := by norm_num
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  set x := 1 + p ^ e with hx
  have hx2 : 2 ∣ x := by
    have : Even x := by
      rw [hx, add_comm]
      exact hpodd.pow.add_one
    exact even_iff_two_dvd.mp this
  have hx4 : ¬ 4 ∣ x := by
    rcases hc with ⟨k, hk⟩ | hpm
    · have hk2 : e = 2 * k := by omega
      subst hk2
      have h8 : p ^ 2 ≡ 1 [MOD 8] := by
        have hp8 : p ≡ p % 8 [MOD 8] := (Nat.mod_modEq p 8).symm
        have hlt : p % 8 < 8 := Nat.mod_lt p (by norm_num)
        have hodd8 : Odd (p % 8) := by
          rw [Nat.odd_iff, Nat.mod_mod_of_dvd p (by norm_num : 2 ∣ 8)]
          exact Nat.odd_iff.mp hpodd
        set r := p % 8 with hr
        interval_cases r <;> first
          | exact absurd hodd8 (by decide)
          | exact (hp8.pow 2).trans (by norm_num)
      have hpe : p ^ (2*k) ≡ 1 [MOD 8] := by
        rw [Nat.pow_mul]
        exact (h8.pow k).trans (by norm_num)
      have hx8 : x ≡ 2 [MOD 8] := by
        rw [hx]
        exact (Nat.ModEq.refl 1).add hpe
      intro h4
      have h04 : x ≡ 0 [MOD 4] := (Nat.modEq_zero_iff_dvd).2 h4
      have h24 : (2:ℕ) ≡ 0 [MOD 4] := (hx8.of_dvd (by norm_num : 4 ∣ 8)).symm.trans h04
      exact absurd h24 (by norm_num)
    · have hp4 : p ≡ 1 [MOD 4] := hpm
      have hpe : p ^ e ≡ 1 [MOD 4] := (hp4.pow e).trans (by norm_num)
      have hx4' : x ≡ 2 [MOD 4] := by
        rw [hx]
        exact (Nat.ModEq.refl 1).add hpe
      intro h4
      have h04 : x ≡ 0 [MOD 4] := (Nat.modEq_zero_iff_dvd).2 h4
      have h24 : (2:ℕ) ≡ 0 [MOD 4] := hx4'.symm.trans h04
      exact absurd h24 (by norm_num)
  have hxeq : x = 2 * (x / 2) := (Nat.mul_div_cancel' hx2).symm
  have hodd2 : ¬ 2 ∣ x / 2 := by
    intro h
    apply hx4
    have h22 : (4:ℕ) = 2 * 2 := by norm_num
    rw [hxeq, h22]
    exact Nat.mul_dvd_mul_left 2 h
  have hdiv0 : x / 2 ≠ 0 :=
    (Nat.div_pos (by have h1 : 1 ≤ p ^ e := Nat.one_le_pow e p hp.pos; omega) (by norm_num)).ne'
  rw [hxeq, Nat.factorization_mul (by norm_num : (2:ℕ) ≠ 0) hdiv0, Finsupp.add_apply,
    h2.factorization_self, Nat.factorization_eq_zero_of_not_dvd hodd2]

