import OMAStatements.S_oeis_a390112

lemma pow_1000_ne_10000 (k : ℕ) (hk : 0 < k) : 10000 ≠ 1000 ^ k := by
  match k with
  | 1 => norm_num
  | k' + 2 =>
    have h1 : 1 ≤ 1000 ^ k' := Nat.one_le_pow k' 1000 (by norm_num)
    have h2 : 1000000 ≤ 1000 ^ (k' + 2) := by
      calc 1000000 = 1 * 1000 ^ 2 := by norm_num
        _ ≤ 1000 ^ k' * 1000 ^ 2 := Nat.mul_le_mul_right _ h1
        _ = 1000 ^ (k' + 2) := (pow_add 1000 k' 2).symm
    omega

lemma blockSum_of_lt_1000 {d : ℕ} (hd0 : d ≠ 0) (hd : d < 1000) :
    OMA.S_oeis_a390112.blockSum d = d := by
  have hdig : Nat.digits 1000 d = [d] := Nat.digits_of_lt 1000 d hd0 hd
  rw [OMA.S_oeis_a390112.blockSum, hdig]
  simp only [OMA.S_oeis_a390112.alternating, sub_zero, Int.natAbs_natCast]

lemma blockSum_pow_ten_step (m : ℕ) :
    OMA.S_oeis_a390112.blockSum (10 ^ (m + 3)) = OMA.S_oeis_a390112.blockSum (10 ^ m) := by
  have hm_pos : 0 < 10 ^ m := pow_pos (by norm_num) m
  have hmul : 10 ^ (m + 3) = 1000 * 10 ^ m := by ring
  have hdigits : Nat.digits 1000 (10 ^ (m + 3)) = 0 :: Nat.digits 1000 (10 ^ m) := by
    rw [hmul, Nat.digits_eq_cons_digits_div (by norm_num) (by omega)]
    have hmod : 1000 * 10 ^ m % 1000 = 0 := Nat.mul_mod_right 1000 (10 ^ m)
    have hdiv : 1000 * 10 ^ m / 1000 = 10 ^ m := Nat.mul_div_right (10 ^ m) (by norm_num)
    rw [hmod, hdiv]
  rw [OMA.S_oeis_a390112.blockSum, OMA.S_oeis_a390112.blockSum, hdigits]
  simp only [OMA.S_oeis_a390112.alternating, Nat.cast_zero, zero_sub, Int.natAbs_neg]

lemma blockSum_pow_ten_le : ∀ m : ℕ, OMA.S_oeis_a390112.blockSum (10 ^ m) ≤ 100
  | 0 => by
    have h : OMA.S_oeis_a390112.blockSum 1 = 1 := blockSum_of_lt_1000 (by norm_num) (by norm_num)
    change OMA.S_oeis_a390112.blockSum 1 ≤ 100
    omega
  | 1 => by
    have h : OMA.S_oeis_a390112.blockSum 10 = 10 := blockSum_of_lt_1000 (by norm_num) (by norm_num)
    change OMA.S_oeis_a390112.blockSum 10 ≤ 100
    omega
  | 2 => by
    have h : OMA.S_oeis_a390112.blockSum 100 = 100 := blockSum_of_lt_1000 (by norm_num) (by norm_num)
    change OMA.S_oeis_a390112.blockSum 100 ≤ 100
    omega
  | m + 3 => by
    rw [blockSum_pow_ten_step]
    exact blockSum_pow_ten_le m

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a390112.main) := by
  intro h
  rcases h 10000 pow_1000_ne_10000 with ⟨b, _, hb⟩
  have hpow : (10000 : ℕ) ^ b = 10 ^ (4 * b) := by
    calc (10000 : ℕ) ^ b = (10 ^ 4) ^ b := by norm_num
      _ = 10 ^ (4 * b) := (pow_mul 10 4 b).symm
  have hle : OMA.S_oeis_a390112.blockSum (10000 ^ b) ≤ 100 := by
    rw [hpow]
    exact blockSum_pow_ten_le (4 * b)
  omega
