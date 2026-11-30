import OMAStatements.S_arxiv_2301_00962

theorem OMA.solution : type_of% @OMA.S_arxiv_2301_00962.main := by
  intro p q hp hpq hcop a b ha hb c
  have hset : {m : ℕ × ℕ | (q * m.1 + p * m.2 : ℤ) = a * q + b * p + c * q * p} =
      {m : ℕ × ℕ | ∃ k : ℕ, (k : ℤ) ≤ c ∧ m = (a + k * p, b + (c.toNat - k) * q)} := by
    ext ⟨i, j⟩
    simp only [Set.mem_setOf_eq, Prod.mk.injEq]
    constructor
    · intro h
      have hcop' : IsCoprime (p : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
      have hdvd : (p : ℤ) ∣ q * ((i : ℤ) - a) := ⟨b + c * q - j, by linear_combination h⟩
      obtain ⟨k, hk⟩ := hcop'.dvd_of_dvd_mul_left hdvd
      have hpz : (0 : ℤ) < p := by exact_mod_cast hp
      have hqz : (0 : ℤ) < q := by omega
      have hk0 : 0 ≤ k := by
        by_contra hneg
        have h1 : (p : ℤ) * k ≤ p * (-1) := mul_le_mul_of_nonneg_left (by omega) hpz.le
        have h2 : (0 : ℤ) ≤ i := Int.natCast_nonneg i
        have h3 : (a : ℤ) < p := by exact_mod_cast ha
        linarith
      have hj : (j : ℤ) = b + (c - k) * q := by
        apply mul_left_cancel₀ hpz.ne.symm
        linear_combination h - q * hk
      have hck : 0 ≤ c - k := by
        by_contra hneg
        have h1 : (c - k) * (q : ℤ) ≤ (-1) * q := mul_le_mul_of_nonneg_right (by omega) hqz.le
        have h2 : (0 : ℤ) ≤ j := Int.natCast_nonneg j
        have h3 : (b : ℤ) < q := by exact_mod_cast hb
        linarith
      lift k to ℕ using hk0
      have hc0 : 0 ≤ c := by omega
      lift c to ℕ using hc0
      have hkc : k ≤ c := by omega
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hkc
      refine ⟨k, by omega, ?_, ?_⟩
      · zify
        linear_combination hk
      · simp only [Int.toNat_natCast, Nat.add_sub_cancel_left]
        zify
        push_cast at hj
        linear_combination hj
    · rintro ⟨k, hkc, rfl, rfl⟩
      have hc0 : 0 ≤ c := by omega
      lift c to ℕ using hc0
      have hkc' : k ≤ c := by exact_mod_cast hkc
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hkc'
      simp only [Int.toNat_natCast, Nat.add_sub_cancel_left]
      push_cast
      ring
  refine ⟨hset, ?_⟩
  rw [hset]
  rcases lt_or_ge c 0 with hc | hc
  · have hempty : {m : ℕ × ℕ | ∃ k : ℕ, (k : ℤ) ≤ c ∧
        m = (a + k * p, b + (c.toNat - k) * q)} = ∅ := by
      ext m
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨k, hk, -⟩
      omega
    rw [hempty, Set.ncard_empty, max_eq_right (by omega)]
    simp
  · lift c to ℕ using hc
    have himg : {m : ℕ × ℕ | ∃ k : ℕ, (k : ℤ) ≤ (c : ℤ) ∧
        m = (a + k * p, b + ((c : ℤ).toNat - k) * q)} =
        (fun k : ℕ => (a + k * p, b + (c - k) * q)) '' (↑(Finset.range (c + 1)) : Set ℕ) := by
      ext m
      simp only [Set.mem_setOf_eq, Set.mem_image, Finset.coe_range, Set.mem_Iio,
        Int.toNat_natCast]
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact ⟨k, by omega, rfl⟩
      · rintro ⟨k, hk, rfl⟩
        exact ⟨k, by omega, rfl⟩
    rw [himg, Set.ncard_image_of_injOn, Set.ncard_coe_finset, Finset.card_range,
      max_eq_left (by omega)]
    · push_cast
      ring
    · intro k _ k' _ h
      simp only [Prod.mk.injEq] at h
      exact Nat.eq_of_mul_eq_mul_right hp (by omega)
