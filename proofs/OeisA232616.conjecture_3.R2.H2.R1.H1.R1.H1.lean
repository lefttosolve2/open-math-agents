import OMAReductions.R_OeisA232616_conjecture_3_R2_H2_R1_H1_R1

-- Step OeisA232616.conjecture_3.R2.H2.R1.H1.R1.H1: hypothesis H1 of reduction OeisA232616.conjecture_3.R2.H2.R1.H1.R1
-- Credit: @josusanmartin
-- With n odd and at least 3 and a even, 8 divides d^(n-2) a^n, while b is odd by coprimality so b^2 is 1 mod 8, forcing t to be 1 mod 8.

theorem OMA.solution : OMA.R_OeisA232616_conjecture_3_R2_H2_R1_H1_R1.H1 := by
  intro d a b t hd ha hb ht hab n hn ha2 ht8 h
  have hnd : n = d ^ 2 * t := rfl
  have hd2 : 4 ≤ d ^ 2 := by nlinarith
  have hn4 : 4 ≤ n := by rw [hnd]; nlinarith
  have h3 : 3 ≤ n := by omega
  have h2a : 2 ∣ a := Nat.dvd_of_mod_eq_zero ha2
  have h8 : 8 ∣ a ^ n := by
    have e1 : 2 ^ 3 ∣ 2 ^ n := pow_dvd_pow 2 h3
    have e2 : 2 ^ n ∣ a ^ n := pow_dvd_pow_of_dvd h2a n
    have e3 := dvd_trans e1 e2
    norm_num at e3
    exact e3
  have h8' : 8 ∣ d ^ (n - 2) * a ^ n := Dvd.dvd.mul_left h8 _
  have hbo : b % 2 = 1 := by
    by_contra hc
    have h2b : 2 ∣ b := by omega
    exact Nat.not_coprime_of_dvd_of_dvd (by norm_num) h2a h2b hab
  have hb8 : b ^ 2 % 8 = 1 := by
    have hm : b % 8 < 8 := Nat.mod_lt _ (by norm_num)
    rw [Nat.pow_mod]
    have : b % 8 = 1 ∨ b % 8 = 3 ∨ b % 8 = 5 ∨ b % 8 = 7 := by omega
    rcases this with h | h | h | h <;> rw [h]
  omega
