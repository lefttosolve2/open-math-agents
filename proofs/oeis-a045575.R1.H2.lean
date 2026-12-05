import OMAReductions.R_oeis_a045575_R1

lemma oma_a045575_step (y : ℕ) (hy : 12 ≤ y) : (y + 1) ^ 10 ≤ 10 * y ^ 10 := by
  have h1 : 12 * (y + 1) ≤ 13 * y := by omega
  have h2 : (12 * (y + 1)) ^ 10 ≤ (13 * y) ^ 10 := Nat.pow_le_pow_left h1 10
  rw [mul_pow, mul_pow] at h2
  have h3 : (13 : ℕ) ^ 10 * y ^ 10 ≤ 12 ^ 10 * (10 * y ^ 10) := by
    have h4 : (13 : ℕ) ^ 10 ≤ 12 ^ 10 * 10 := by norm_num
    calc (13 : ℕ) ^ 10 * y ^ 10 ≤ (12 ^ 10 * 10) * y ^ 10 := Nat.mul_le_mul_right _ h4
      _ = 12 ^ 10 * (10 * y ^ 10) := by ring
  exact Nat.le_of_mul_le_mul_left (h2.trans h3) (by norm_num)

lemma oma_a045575_key (y : ℕ) (hy : 12 ≤ y) : y ^ 10 * 10 < 10 ^ y := by
  induction y, hy using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hs := oma_a045575_step n hn
    rw [pow_succ (10 : ℕ) n]
    omega

theorem OMA.solution : OMA.R_oeis_a045575_R1.H2 := by
  intro d x y hd hx _ hy hle hlo hhi
  subst hx
  have hpos : 0 < y ^ 10 := pow_pos (by omega : 0 < y) 10
  have hdy : d ≤ y := by
    by_contra h
    push_neg at h
    have h1 : 10 ^ y ≤ 10 ^ (d - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hyd : y ≤ d := by
    by_contra h
    push_neg at h
    have hk := oma_a045575_key y (by omega)
    have h1 : 10 ^ d ≤ 10 ^ (y - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 10 ^ y = 10 ^ (y - 1) * 10 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ y)]
    omega
  have hyd' : y = d := le_antisymm hyd hdy
  subst hyd'
  exact le_refl _
