import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R2

-- Credit: @Cylonyx

/-! The reciprocal-sum threshold gives a strict bound on the product of the
bases, including signatures with a cubic term. Above the threshold, a
cubic signature contains a fifth power or has all exponents at most 41.
Without a cubic term the exceptional signatures are permutations of (5,5,7). -/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H4_R2

private theorem ge_of_prime_ne_five {p : ℕ} (hp : p.Prime) (hle : 5 ≤ p) (hne : p ≠ 5) :
    7 ≤ p := by
  have ho := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  omega

private theorem threshold_of_lower_bounds {a b c : ℕ} (ha : 5 ≤ a) (hb : 7 ≤ b) (hc : 7 ≤ c) :
    2 * (a * b + a * c + b * c) ≤ a * b * c := by
  have h1 := Nat.mul_le_mul_right (b * c) ha
  have h2 := Nat.mul_le_mul_right (a * c) hb
  have h3 := Nat.mul_le_mul_right (a * b) hc
  nlinarith only [h1, h2, h3, Nat.zero_le (a * b * c)]

private theorem prime_le_nine {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (h9 : p ≤ 9)
    (hne : p ≠ 5) : p = 7 := by
  have h7 := ge_of_prime_ne_five hp h5 hne
  have ho := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hne9 : p ≠ 9 := by
    intro h
    rw [h] at hp
    exact (by decide : ¬ Nat.Prime 9) hp
  omega

private theorem exceptional_triples {x y z : ℕ}
    (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
    (hx5 : 5 ≤ x) (hy5 : 5 ≤ y) (hz5 : 5 ≤ z) (hxy : x ≤ y)
    (hdiag : ¬ (x = y ∧ z = x))
    (hbound : x * y * z < 2 * (x * y + x * z + y * z)) :
    (x = 5 ∧ y = 5 ∧ z = 7) ∨ (x = 5 ∧ y = 7 ∧ z = 5) := by
  have hxFive : x = 5 := by
    by_contra h
    have h7 := ge_of_prime_ne_five hx hx5 h
    have hge : 2 * (x * y + x * z + y * z) ≤ x * y * z := by
      simpa only [mul_comm, mul_left_comm, mul_assoc, add_comm, add_left_comm, add_assoc] using
        threshold_of_lower_bounds hz5 h7 (h7.trans hxy)
    exact (not_le_of_gt hbound) hge
  subst x
  by_cases hyFive : y = 5
  · subst y
    have hzNe : z ≠ 5 := fun h => hdiag ⟨rfl, h⟩
    have hz9 : z ≤ 9 := by omega
    exact Or.inl ⟨rfl, rfl, prime_le_nine hz hz5 hz9 hzNe⟩
  · have hzFive : z = 5 := by
      by_contra h
      exact (not_le_of_gt hbound)
        (threshold_of_lower_bounds (by decide : 5 ≤ 5)
          (ge_of_prime_ne_five hy hy5 hyFive) (ge_of_prime_ne_five hz hz5 h))
    subst z
    have hy9 : y ≤ 9 := by omega
    exact Or.inr ⟨rfl, prime_le_nine hy hy5 hy9 hyFive, rfl⟩

private theorem square_product_lt {a b c x y z : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hx : 0 < x) (hy : 0 < y)
    (hbound : 2 * (x * y + x * z + y * z) ≤ x * y * z) (he : a ^ x + b ^ y = c ^ z) :
    (a * b * c) ^ 2 < c ^ z := by
  have haC : a ^ x < c ^ z := by
    have := pow_pos hb y
    omega
  have hbC : b ^ y < c ^ z := by
    have := pow_pos ha x
    omega
  have haP : a ^ (x * y) < c ^ (z * y) := by
    rw [pow_mul, pow_mul]
    exact Nat.pow_lt_pow_left haC hy.ne'
  have hbP : b ^ (x * y) < c ^ (z * x) := by
    rw [Nat.mul_comm x y, pow_mul, pow_mul]
    exact Nat.pow_lt_pow_left hbC hx.ne'
  have hP : (a * b * c) ^ (x * y) < c ^ (z * y + z * x + x * y) := by
    calc
      (a * b * c) ^ (x * y) = a ^ (x * y) * b ^ (x * y) * c ^ (x * y) := by rw [mul_pow, mul_pow]
      _ < c ^ (z * y) * c ^ (z * x) * c ^ (x * y) :=
        Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_lt_of_lt haP hbP) (pow_pos hc _)
      _ = c ^ (z * y + z * x + x * y) := by rw [pow_add, pow_add]
  have hExp : (z * y + z * x + x * y) * 2 ≤ z * (x * y) := by
    nlinarith only [hbound]
  apply (Nat.pow_lt_pow_iff_left (Nat.mul_ne_zero hx.ne' hy.ne')).mp
  calc
    ((a * b * c) ^ 2) ^ (x * y) = ((a * b * c) ^ (x * y)) ^ 2 := pow_right_comm _ _ _
    _ < (c ^ (z * y + z * x + x * y)) ^ 2 := Nat.pow_lt_pow_left hP (by decide)
    _ = c ^ ((z * y + z * x + x * y) * 2) := (pow_mul _ _ _).symm
    _ ≤ c ^ (z * (x * y)) := Nat.pow_le_pow_right hc hExp
    _ = (c ^ z) ^ (x * y) := pow_mul _ _ _

private theorem ge_five {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hp3 : p ≠ 3) : 5 ≤ p := by
  have ho := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  omega

private theorem cubic_threshold {p q : ℕ} (hp : 7 ≤ p) (hq : 43 ≤ q) :
    2 * (3 * p + 3 * q + p * q) ≤ 3 * p * q := by
  have h1 := Nat.mul_le_mul_right q hp
  have h2 := Nat.mul_le_mul_left p hq
  nlinarith only [h1, h2, Nat.zero_le (p * q)]

private theorem small_cubic_bounds {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : 2 < p) (hq2 : 2 < q) (hp3 : p ≠ 3) (hq3 : q ≠ 3)
    (h : 3 * p * q < 2 * (3 * p + 3 * q + p * q)) :
    p = 5 ∨ q = 5 ∨ (p ≤ 41 ∧ q ≤ 41) := by
  by_cases hp5 : p = 5
  · exact Or.inl hp5
  by_cases hq5 : q = 5
  · exact Or.inr (Or.inl hq5)
  have hp7 := ge_of_prime_ne_five hp (ge_five hp hp2 hp3) hp5
  have hq7 := ge_of_prime_ne_five hq (ge_five hq hq2 hq3) hq5
  have hpOdd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hqOdd := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
  have hp41 : p ≤ 41 := by
    by_contra! hp42
    apply (not_le_of_gt h)
    simpa only [mul_comm, mul_left_comm, mul_assoc, add_comm, add_left_comm, add_assoc]
      using cubic_threshold hq7 (by omega : 43 ≤ p)
  have hq41 : q ≤ 41 := by
    by_contra! hq42
    exact (not_le_of_gt h) (cubic_threshold hp7 (by omega))
  exact Or.inr (Or.inr ⟨hp41, hq41⟩)

/-- Cubic signatures above reciprocal sum one half. -/
def H1 : Prop :=
  ∀ {A B C x y z : ℕ}, 0 < A → 0 < B → 0 < C → A.Coprime B →
    (2 < x ∧ x.Prime) → (2 < y ∧ y.Prime) → (2 < z ∧ z.Prime) →
    ¬ (x = y ∧ (z = x ∨ z = 3 ∨ x = 3)) → ¬ (x = z ∧ (y = 3 ∨ x = 3)) →
    ¬ (y = z ∧ (x = 3 ∨ y = 3)) →
    x * y * z < 2 * (x * y + x * z + y * z) → (x = 3 ∨ y = 3 ∨ z = 3) →
    ((x = 5 ∨ y = 5 ∨ z = 5) ∨ (x ≤ 41 ∧ y ≤ 41 ∧ z ≤ 41)) →
    A ^ x + B ^ y ≠ C ^ z

/-- The three ordered placements of the exceptional noncubic signature. -/
def H2 : Prop :=
  ∀ {A B C x y z : ℕ}, 0 < A → 0 < B → 0 < C → A.Coprime B →
    ((x = 5 ∧ y = 5 ∧ z = 7) ∨ (x = 5 ∧ y = 7 ∧ z = 5) ∨
      (x = 7 ∧ y = 5 ∧ z = 5)) → A ^ x + B ^ y ≠ C ^ z

/-- The reciprocal-sum range with the strict product bound. -/
def H3 : Prop :=
  ∀ {A B C x y z : ℕ}, 0 < A → 0 < B → 0 < C → A.Coprime B →
    (2 < x ∧ x.Prime) → (2 < y ∧ y.Prime) → (2 < z ∧ z.Prime) →
    ¬ (x = y ∧ (z = x ∨ z = 3 ∨ x = 3)) → ¬ (x = z ∧ (y = 3 ∨ x = 3)) →
    ¬ (y = z ∧ (x = 3 ∨ y = 3)) →
    2 * (x * y + x * z + y * z) ≤ x * y * z → (A * B * C) ^ 2 < C ^ z →
    A ^ x + B ^ y ≠ C ^ z

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R1_H1_R2.H4 := by
  intro h1 h2 h3 A B C x y z hA hB hC hx hy hz hxy hxz hyz he
  by_contra hnone
  have hab : A.Coprime B := by
    apply Nat.coprime_of_dvd
    intro p hp hpa hpb
    have hpc : p ∣ C ^ z := by
      rw [← he]
      exact dvd_add (dvd_pow hpa (by omega)) (dvd_pow hpb (by omega))
    exact hnone ⟨p, hp, hpa, hpb, hp.dvd_of_dvd_pow hpc⟩
  have ha := Nat.pos_of_ne_zero hA
  have hb := Nat.pos_of_ne_zero hB
  have hc := Nat.pos_of_ne_zero hC
  by_cases hlow : x * y * z < 2 * (x * y + x * z + y * z)
  · by_cases hthree : x = 3 ∨ y = 3 ∨ z = 3
    · apply h1 ha hb hc hab hx hy hz hxy hxz hyz hlow hthree _ he
      rcases hthree with rfl | rfl | rfl
      · rcases small_cubic_bounds hy.2 hz.2 hy.1 hz.1 (by omega) (by omega) hlow
          with h | h | ⟨hY, hZ⟩
        · exact Or.inl (Or.inr (Or.inl h))
        · exact Or.inl (Or.inr (Or.inr h))
        · exact Or.inr ⟨by decide, hY, hZ⟩
      · have hl : 3 * x * z < 2 * (3 * x + 3 * z + x * z) := by
          simpa only [mul_comm, mul_left_comm, mul_assoc, add_comm, add_left_comm, add_assoc] using hlow
        rcases small_cubic_bounds hx.2 hz.2 hx.1 hz.1 (by omega) (by omega) hl
          with h | h | ⟨hX, hZ⟩
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (Or.inr h))
        · exact Or.inr ⟨hX, by decide, hZ⟩
      · have hl : 3 * x * y < 2 * (3 * x + 3 * y + x * y) := by
          simpa only [mul_comm, mul_left_comm, mul_assoc, add_comm, add_left_comm, add_assoc] using hlow
        rcases small_cubic_bounds hx.2 hy.2 hx.1 hy.1 (by omega) (by omega) hl
          with h | h | ⟨hX, hY⟩
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (Or.inl h))
        · exact Or.inr ⟨hX, hY, by decide⟩
    · have hx5 := ge_five hx.2 hx.1 (by omega)
      have hy5 := ge_five hy.2 hy.1 (by omega)
      have hz5 := ge_five hz.2 hz.1 (by omega)
      apply h2 ha hb hc hab _ he
      by_cases horder : x ≤ y
      · rcases exceptional_triples hx.2 hy.2 hz.2 hx5 hy5 hz5 horder (by omega) hlow with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · have hl : y * x * z < 2 * (y * x + y * z + x * z) := by
          simpa only [mul_comm, mul_left_comm, mul_assoc, add_comm, add_left_comm, add_assoc] using hlow
        rcases exceptional_triples hy.2 hx.2 hz.2 hy5 hx5 hz5 (by omega) (by omega) hl
          with ⟨hY, hX, hZ⟩ | ⟨hY, hX, hZ⟩
        · exact Or.inl ⟨hX, hY, hZ⟩
        · exact Or.inr (Or.inr ⟨hX, hY, hZ⟩)
  · exact h3 ha hb hc hab hx hy hz hxy hxz hyz (by omega)
      (square_product_lt ha hb hc (by omega) (by omega) (by omega) he) he

end OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H4_R2
