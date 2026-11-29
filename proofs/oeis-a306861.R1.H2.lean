import OMAReductions.R_oeis_a306861_R1

-- Step oeis-a306861.R1.H2: hypothesis H2 of reduction oeis-a306861.R1
-- Credit: @rubencampanacho

open OMA.S_oeis_a306861

private lemma nine_mul_repunit (k : ℕ) : 9 * repunit k + 1 = 10 ^ k := by
  unfold repunit
  have h1 : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by decide)
  have hdvd : 9 ∣ 10 ^ k - 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih (Nat.one_le_pow k 10 (by decide))
      have h1k : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by decide)
      refine ⟨10 * q + 1, ?_⟩
      rw [pow_succ]
      omega
  have hmul := Nat.mul_div_cancel' hdvd
  omega

private lemma digits_length_eq {d : ℕ} (hd : 3 ≤ d) :
    (Nat.digits 10 (10 ^ d / 8 - 1)).length = d := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hd
  have hpow : 10 ^ (3 + t) = 8 * (125 * 10 ^ t) := by
    rw [pow_add]; ring
  have hdiv : 10 ^ (3 + t) / 8 = 125 * 10 ^ t := by
    rw [hpow, Nat.mul_div_cancel_left _ (by decide)]
  have ht_pos : 1 ≤ 10 ^ t := Nat.one_le_pow t 10 (by decide)
  have hne : 10 ^ (3 + t) / 8 - 1 ≠ 0 := by rw [hdiv]; omega
  rw [Nat.digits_len 10 _ (by decide) hne]
  have hlog : Nat.log 10 (10 ^ (3 + t) / 8 - 1) = 2 + t := by
    rw [Nat.log_eq_iff (Or.inr ⟨by decide, hne⟩)]
    constructor
    · rw [hdiv, pow_add]; norm_num; omega
    · rw [hdiv, show 2 + t + 1 = 3 + t by omega, pow_add]; norm_num; omega
  omega

theorem OMA.solution : OMA.R_oeis_a306861_R1.H2 := by
  intro d k hd
  unfold wrap
  rw [digits_length_eq hd]
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hd
  have hpow : 10 ^ (3 + t) = 8 * (125 * 10 ^ t) := by
    rw [pow_add]; ring
  have hdiv : 10 ^ (3 + t) / 8 = 125 * 10 ^ t := by
    rw [hpow, Nat.mul_div_cancel_left _ (by decide)]
  have hrep := nine_mul_repunit k
  have h1k : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by decide)
  have h1t : 1 ≤ 10 ^ t := Nat.one_le_pow t 10 (by decide)
  set m := 125 * 10 ^ t
  have hm1 : 1 ≤ m := by omega
  have hmk1 : 1 ≤ m * 10 ^ k := Nat.mul_pos hm1 h1k
  rw [hdiv, pow_add, hpow]
  zify [hm1, hmk1]
  have hrepZ : (9 : ℤ) * (repunit k : ℤ) + 1 = (10 ^ k : ℕ) := by exact_mod_cast hrep
  linarith [show (repunit k : ℤ) * ((8 : ℤ) * m * (10 ^ k : ℕ)) + ((m : ℤ) - 1) * (10 ^ k : ℕ) + (repunit k : ℤ) -
      (8 * (repunit k : ℤ) + 1) * ((m : ℤ) * (10 ^ k : ℕ) - 1) =
      (9 * (repunit k : ℤ) + 1 - (10 ^ k : ℕ)) by ring]
