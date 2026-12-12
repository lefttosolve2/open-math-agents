import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1

-- Credit: @Cylonyx

/-!
The odd-prime branch separates exponents equal to three. Above reciprocal
sum one half the remaining exponents give only the signature (5,5,7) and
its allowed permutation. In the other range the square of the product of
the bases is less than the powered output.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1_H4_R2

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


/-- Cases with a cubic term. -/
def H1 : Prop :=
  ∀ {a b c x y z : ℕ}, 0 < a → 0 < b → 0 < c → a.Coprime b →
    2 < x → 2 < y → 2 < z → x.Prime → y.Prime → z.Prime → x ≤ y →
    (x ≠ 5 ∨ y ≤ 109 ∨ z ≠ 3 ∨ b % 2 ≠ 1 ∨ ¬b.Coprime 15 ∨ 3 ∣ c) →
    ¬ (x = y ∧ (z = x ∨ z = 3)) → ¬ (y = z ∧ x = 3) →
    (x = 3 ∨ y = 3 ∨ z = 3) → a ^ x + b ^ y ≠ c ^ z

/-- The exceptional signatures in the allowed exponent order. -/
def H2 : Prop :=
  ∀ {a b c x y z : ℕ}, 0 < a → 0 < b → 0 < c → a.Coprime b →
    2 < x → 2 < y → 2 < z → x.Prime → y.Prime → z.Prime → x ≤ y →
    (x ≠ 5 ∨ y ≤ 109 ∨ z ≠ 3 ∨ b % 2 ≠ 1 ∨ ¬b.Coprime 15 ∨ 3 ∣ c) →
    ¬ (x = y ∧ (z = x ∨ z = 3)) → ¬ (y = z ∧ x = 3) →
    ((x = 5 ∧ y = 5 ∧ z = 7) ∨ (x = 5 ∧ y = 7 ∧ z = 5)) →
    a ^ x + b ^ y ≠ c ^ z

/-- The complementary range with the strict square product bound. -/
def H3 : Prop :=
  ∀ {a b c x y z : ℕ}, 0 < a → 0 < b → 0 < c → a.Coprime b →
    2 < x → 2 < y → 2 < z → x.Prime → y.Prime → z.Prime → x ≤ y →
    (x ≠ 5 ∨ y ≤ 109 ∨ z ≠ 3 ∨ b % 2 ≠ 1 ∨ ¬b.Coprime 15 ∨ 3 ∣ c) →
    ¬ (x = y ∧ (z = x ∨ z = 3)) → ¬ (y = z ∧ x = 3) →
    5 ≤ x → 5 ≤ y → 5 ≤ z → 2 * (x * y + x * z + y * z) ≤ x * y * z →
    (a * b * c) ^ 2 < c ^ z → a ^ x + b ^ y ≠ c ^ z

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1.H4 := by
  intro h1 h2 h3 a b c x y z ha hb hc hab hx2 hy2 hz2 hx hy hz hxy hJ hnot1 hnot2 he
  by_cases hCubic : x = 3 ∨ y = 3 ∨ z = 3
  · exact h1 ha hb hc hab hx2 hy2 hz2 hx hy hz hxy hJ hnot1 hnot2 hCubic he
  have prime_ge_five {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hp3 : p ≠ 3) : 5 ≤ p := by
    have ho := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    omega
  have hx5 := prime_ge_five hx hx2 (fun h => hCubic (Or.inl h))
  have hy5 := prime_ge_five hy hy2 (fun h => hCubic (Or.inr (Or.inl h)))
  have hz5 := prime_ge_five hz hz2 (fun h => hCubic (Or.inr (Or.inr h)))
  by_cases hbound : x * y * z < 2 * (x * y + x * z + y * z)
  · have hdiag : ¬ (x = y ∧ z = x) := fun h => hnot1 ⟨h.1, Or.inl h.2⟩
    have hcases := exceptional_triples hx hy hz hx5 hy5 hz5 hxy hdiag hbound
    exact h2 ha hb hc hab hx2 hy2 hz2 hx hy hz hxy hJ hnot1 hnot2 hcases he
  · have hle := Nat.le_of_not_gt hbound
    have hprod := square_product_lt ha hb hc (by omega) (by omega) hle he
    exact h3 ha hb hc hab hx2 hy2 hz2 hx hy hz hxy hJ hnot1 hnot2 hx5 hy5 hz5 hle hprod he

end OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1_H4_R2
