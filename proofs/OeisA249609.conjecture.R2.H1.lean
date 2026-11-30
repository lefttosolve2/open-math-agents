import OMAReductions.R_OeisA249609_conjecture_R2

/-- Binary 1-counts add across disjoint bit blocks: if `a < 2 ^ k` then
`a + 2 ^ k * b` has the 1-bits of `a` and of `b`. -/
lemma count_one_digits_add_two_pow_mul (a b k : ℕ) (ha : a < 2 ^ k) :
    (Nat.digits 2 (a + 2 ^ k * b)).count 1 = (Nat.digits 2 a).count 1 + (Nat.digits 2 b).count 1 := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  have hlen : (Nat.digits 2 a).length ≤ k := (Nat.digits_length_le_iff (by norm_num) a).2 ha
  have hk : k = (Nat.digits 2 a).length + (k - (Nat.digits 2 a).length) := by omega
  rw [hk, ← Nat.digits_append_zeroes_append_digits (by norm_num) hb]
  simp [List.count_append, List.count_replicate]

/-- `2 * C(n, 2) = n * (n - 1)`. -/
lemma two_mul_choose_two' (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd

/-- The binary weight of `C(2^e + d, 2)` when `2d - 1 < 2^e` and `d(d-1) < 2^e`. -/
theorem a249609_count : ∀ e d : ℕ, 0 < d → 2 * d - 1 < 2 ^ e → d * (d - 1) < 2 ^ e →
    (Nat.digits 2 ((2 ^ e + d).choose 2)).count 1 =
      2 + (Nat.digits 2 (d - 1)).count 1 + (Nat.digits 2 (d.choose 2)).count 1 := by
  intro e d hd h1 h2
  obtain ⟨c, rfl⟩ : ∃ c, d = c + 1 := ⟨d - 1, by omega⟩
  have he : 1 ≤ e := by
    rcases Nat.eq_zero_or_pos e with rfl | he
    · simp at h1; omega
    · exact he
  obtain ⟨f, rfl⟩ : ∃ f, e = f + 1 := ⟨e - 1, by omega⟩
  set P := 2 ^ f with hP
  have hpow : 2 ^ (f + 1) = 2 * P := by rw [pow_succ]; ring
  rw [hpow] at h1 h2 ⊢
  simp only [Nat.add_sub_cancel] at h2 ⊢
  -- the three disjoint blocks
  have hsplit : (2 * P + (c + 1)).choose 2 = (c + 1).choose 2 + P * ((2 * c + 1) + 2 * P * 1) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by norm_num)
    rw [mul_add, two_mul_choose_two', two_mul_choose_two']
    simp only [Nat.add_sub_cancel, show 2 * P + (c + 1) - 1 = 2 * P + c by omega]
    ring
  have hlow : (c + 1).choose 2 < P := by
    have := two_mul_choose_two' (c + 1)
    simp only [Nat.add_sub_cancel] at this
    omega
  have hmid : 2 * c + 1 < 2 * P := by omega
  have hA := count_one_digits_add_two_pow_mul ((c + 1).choose 2) ((2 * c + 1) + 2 * P * 1) f
    (by rw [← hP]; exact hlow)
  have hB := count_one_digits_add_two_pow_mul (2 * c + 1) 1 (f + 1) (by rw [hpow]; exact hmid)
  have hC := count_one_digits_add_two_pow_mul 1 c 1 (by norm_num)
  rw [← hP] at hA
  rw [hpow] at hB
  rw [show 1 + 2 ^ 1 * c = 2 * c + 1 by ring] at hC
  rw [hsplit, hA, hB, hC]
  norm_num
  omega

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R2.H1 := a249609_count
