import OMAStatements.S_mo_452461

theorem DP10_odd_div (n : ℕ) : ∀ m : ℕ, m ∣ n ^ 2 + 1 → m % 2 = 1 → m % 4 = 1 := by
  intro m
  induction m using Nat.recOnMul with
  | zero => intro h; simp at h
  | one => intros; rfl
  | prime p hp =>
    intro hd hodd
    haveI := Fact.mk hp
    have h0 : ((n : ZMod p)) ^ 2 = -1 := by
      have : ((n ^ 2 + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
      push_cast at this
      linear_combination this
    have := ZMod.mod_four_ne_three_of_sq_eq_neg_one h0
    omega
  | mul a b ha hb =>
    intro hd hodd
    have hao : a % 2 = 1 := by
      rcases Nat.even_or_odd a with h | h
      · exfalso; have := Nat.even_iff.mp (Nat.even_mul.mpr (Or.inl h) : Even (a * b)); omega
      · exact Nat.odd_iff.mp h
    have hbo : b % 2 = 1 := by
      rcases Nat.even_or_odd b with h | h
      · exfalso; have := Nat.even_iff.mp (Nat.even_mul.mpr (Or.inr h) : Even (a * b)); omega
      · exact Nat.odd_iff.mp h
    have h1 := ha (dvd_trans (dvd_mul_right a b) hd) hao
    have h2 := hb (dvd_trans (dvd_mul_left b a) hd) hbo
    rw [Nat.mul_mod, h1, h2]

theorem DP10_sq_mod (m : ℕ) : m ^ 2 % 4 = 0 ∨ m ^ 2 % 4 = 1 := by
  rw [Nat.pow_mod]
  have := Nat.mod_lt m (show 4 > 0 by norm_num)
  interval_cases (m % 4) <;> simp

theorem OMA.solution : type_of% @OMA.S_mo_452461.main := by
  refine ⟨?_, ⟨3 / 2, -1, 1 / 2, by norm_num⟩⟩
  rintro ⟨x, y, z, h⟩
  have hy : y < 0 := by nlinarith [sq_nonneg z, sq_nonneg x, sq_nonneg (y + x ^ 2)]
  have hb : 0 < y + x ^ 2 := by nlinarith [sq_nonneg z, sq_nonneg x]
  set n := z.natAbs
  set A := (-y).toNat
  set B := (y + x ^ 2).toNat
  have hA : (A : ℤ) = -y := Int.toNat_of_nonneg (by omega)
  have hB : (B : ℤ) = y + x ^ 2 := Int.toNat_of_nonneg (by omega)
  have hn : ((n : ℤ)) ^ 2 = z ^ 2 := Int.natAbs_sq z
  have hprod : A * B = n ^ 2 + 1 := by
    have : (A : ℤ) * B = (n : ℤ) ^ 2 + 1 := by rw [hA, hB, hn]; linear_combination -h
    exact_mod_cast this
  have hsum : A + B = x.natAbs ^ 2 := by
    have : (A : ℤ) + B = (x.natAbs : ℤ) ^ 2 := by rw [hA, hB, Int.natAbs_sq]; ring
    exact_mod_cast this
  have hn4 : (n ^ 2 + 1) % 4 ≠ 0 := by
    have := DP10_sq_mod n
    omega
  have hAm : A % 4 = 1 ∨ A % 4 = 2 := by
    rcases Nat.even_or_odd A with he | ho
    · right
      have h2 : A % 2 = 0 := Nat.even_iff.mp he
      have : A % 4 ≠ 0 := by
        intro h0
        apply hn4
        rw [← hprod, Nat.mul_mod, h0, zero_mul, Nat.zero_mod]
      omega
    · left
      exact DP10_odd_div n A (hprod ▸ dvd_mul_right A B) (Nat.odd_iff.mp ho)
  have hBm : B % 4 = 1 ∨ B % 4 = 2 := by
    rcases Nat.even_or_odd B with he | ho
    · right
      have h2 : B % 2 = 0 := Nat.even_iff.mp he
      have : B % 4 ≠ 0 := by
        intro h0
        apply hn4
        rw [← hprod, Nat.mul_mod, h0, mul_zero, Nat.zero_mod]
      omega
    · left
      exact DP10_odd_div n B (hprod ▸ dvd_mul_left B A) (Nat.odd_iff.mp ho)
  have hnot22 : ¬ (A % 4 = 2 ∧ B % 4 = 2) := by
    rintro ⟨h1, h2⟩
    apply hn4
    rw [← hprod, Nat.mul_mod, h1, h2]
  have hsq := DP10_sq_mod x.natAbs
  rw [← hsum] at hsq
  omega
