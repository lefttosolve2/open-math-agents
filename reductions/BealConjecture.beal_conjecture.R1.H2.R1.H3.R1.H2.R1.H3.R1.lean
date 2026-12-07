import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H3_R1_H2_R1

-- Credit: @Cylonyx

/-!
At reciprocal sum greater than one half, distinct prime exponents leave
five unordered pairs. In the remaining range, the square of the product
of the bases is less than the powered output. In both ranges, keeping
the next parity-dependent residues gives constraints modulo 16 or 32.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H3_R1_H2_R1_H3_R1

private theorem product_lower {p q d e : ℕ} (hp : 4 ≤ p) (hq : 4 ≤ q)
    (hd : d ≤ p - 4) (he : e ≤ q - 4) (hde : 16 ≤ d * e) :
    4 * (p + q) ≤ p * q := by
  have hle : 16 ≤ (p - 4) * (q - 4) := hde.trans (Nat.mul_le_mul hd he)
  calc
    4 * (p + q) = 4 * ((p - 4) + (q - 4)) + 32 := by omega
    _ ≤ (p - 4) * (q - 4) + 4 * ((p - 4) + (q - 4)) + 16 := by omega
    _ = ((p - 4) + 4) * ((q - 4) + 4) := by ring
    _ = p * q := by rw [Nat.sub_add_cancel hp, Nat.sub_add_cancel hq]

private theorem small_pairs {p q : ℕ} (hp : 5 ≤ p) (hq : 5 ≤ q)
    (h : p * q < 4 * (p + q)) : p ≤ 19 ∧ q ≤ 19 ∧ (p ≤ 7 ∨ q ≤ 7) := by
  have hnp : p ≤ 19 := by
    by_contra! hp'
    exact (not_le_of_gt h) (product_lower (d := 16) (e := 1)
      (by omega) (by omega) (by omega) (by omega) (by decide))
  have hnq : q ≤ 19 := by
    by_contra! hq'
    exact (not_le_of_gt h) (product_lower (d := 1) (e := 16)
      (by omega) (by omega) (by omega) (by omega) (by decide))
  refine ⟨hnp, hnq, ?_⟩
  by_contra! hc
  exact (not_le_of_gt h) (product_lower (d := 4) (e := 4)
    (by omega) (by omega) (by omega) (by omega) (by decide))

-- Specialization of the product and radical estimates in BealLean.AbcQuality.
private theorem square_product_lt {A B C p q : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hp : 0 < p)
    (hlarge : 4 * (p + q) ≤ p * q) (heq : A ^ 4 + B ^ p = C ^ q) :
    (A * B * C) ^ 2 < C ^ q := by
  have htopA : A ^ 4 < C ^ q := by
    have := pow_pos hB p
    omega
  have htopB : B ^ p < C ^ q := by
    have := pow_pos hA 4
    omega
  have hpowA : A ^ (4 * p) < C ^ (q * p) := by
    rw [pow_mul, pow_mul]
    exact Nat.pow_lt_pow_left htopA hp.ne'
  have hpowB : B ^ (4 * p) < C ^ (q * 4) := by
    rw [Nat.mul_comm 4 p, pow_mul, pow_mul]
    exact Nat.pow_lt_pow_left htopB (by decide)
  have hpow : (A * B * C) ^ (4 * p) < C ^ (q * p + q * 4 + 4 * p) := by
    calc
      (A * B * C) ^ (4 * p) = A ^ (4 * p) * B ^ (4 * p) * C ^ (4 * p) := by
        rw [mul_pow, mul_pow]
      _ < C ^ (q * p) * C ^ (q * 4) * C ^ (4 * p) := by
        exact Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt hpowA hpowB)
          le_rfl (pow_pos hC _)
      _ = C ^ (q * p + q * 4 + 4 * p) := by rw [← pow_add, ← pow_add]
  have hexp : (q * p + q * 4 + 4 * p) * 2 ≤ q * (4 * p) := by
    nlinarith only [hlarge]
  by_contra! hle
  have hbad : C ^ (q * (4 * p)) < C ^ (q * (4 * p)) := by
    calc
      C ^ (q * (4 * p)) = (C ^ q) ^ (4 * p) := by rw [pow_mul]
      _ ≤ ((A * B * C) ^ 2) ^ (4 * p) := Nat.pow_le_pow_left hle _
      _ = ((A * B * C) ^ (4 * p)) ^ 2 := pow_right_comm _ _ _
      _ < (C ^ (q * p + q * 4 + 4 * p)) ^ 2 := Nat.pow_lt_pow_left hpow (by decide)
      _ = C ^ ((q * p + q * 4 + 4 * p) * 2) := by rw [pow_mul]
      _ ≤ C ^ (q * (4 * p)) := Nat.pow_le_pow_right hC hexp
  exact (lt_irrefl _) hbad

private theorem even_pow_zero {a n m : ℕ} (ha : Even a) (hn : m ≤ n) :
    a ^ n ≡ 0 [MOD 2 ^ m] := by
  have hd : 2 ∣ a := even_iff_two_dvd.mp ha
  exact Nat.modEq_zero_iff_dvd.mpr
    ((pow_dvd_pow_of_dvd hd m).trans (pow_dvd_pow a hn))

private theorem odd_pow_mod32 {x n : ℕ} (hn : Odd n) (hx : x % 16 = 1 ∨ x % 16 = 15) :
    x ^ n ≡ x [MOD 32] := by
  have htable : ∀ z : ZMod 32, z.val % 16 = 1 ∨ z.val % 16 = 15 → z ^ 2 = 1 := by decide
  have hz : (x : ZMod 32).val % 16 = 1 ∨ (x : ZMod 32).val % 16 = 15 := by
    simpa only [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 32)] using hx
  obtain ⟨j, hj⟩ := hn
  have hcast : (x : ZMod 32) ^ n = (x : ZMod 32) := by
    rw [show n = 2 * j + 1 by omega, pow_succ, pow_mul, htable _ hz, one_pow, one_mul]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa only [Nat.cast_pow] using hcast)

private theorem small_prime_table :
    ∀ a b : Fin 20, 5 ≤ a.val → 5 ≤ b.val → a.val.Prime → b.val.Prime →
      a.val ≠ b.val → a.val * b.val < 4 * (a.val + b.val) →
      (min a.val b.val, max a.val b.val) ∈
        ([(5, 7), (5, 11), (5, 13), (5, 17), (5, 19)] : List (ℕ × ℕ)) := by decide


/-- The five unordered prime pairs above reciprocal sum one half. -/
def H1 : Prop :=
  ∀ A B C p q : ℕ, A ≠ 0 → B ≠ 0 → C ≠ 0 →
    5 ≤ p → p.Prime → 5 ≤ q → q.Prime → p ≠ q →
    Nat.gcd A B = 1 → (A.Coprime C ∧ B.Coprime C) →
    (2 ≤ C ∧ 2 ≤ max A B) →
    ((Even A ∧ Odd B ∧ Odd C) ∨ (Odd A ∧ Even B ∧ Odd C) ∨ (Odd A ∧ Odd B ∧ Even C)) →
    (Even A → B % 8 = C % 8) → (Even B → C % 16 = 1) → (Even C → B % 16 = 15) →
    (Even A → B ^ p % 16 = C ^ q % 16) →
    (Even B → C % 32 = A ^ 4 % 32) → (Even C → (A ^ 4 + B) % 32 = 0) →
    (min p q, max p q) ∈ ([(5, 7), (5, 11), (5, 13), (5, 17), (5, 19)] : List (ℕ × ℕ)) →
    A ^ 4 + B ^ p ≠ C ^ q

/-- The complementary range with the strict square product bound. -/
def H2 : Prop :=
  ∀ A B C p q : ℕ, A ≠ 0 → B ≠ 0 → C ≠ 0 →
    5 ≤ p → p.Prime → 5 ≤ q → q.Prime → p ≠ q →
    Nat.gcd A B = 1 → (A.Coprime C ∧ B.Coprime C) →
    (2 ≤ C ∧ 2 ≤ max A B) →
    ((Even A ∧ Odd B ∧ Odd C) ∨ (Odd A ∧ Even B ∧ Odd C) ∨ (Odd A ∧ Odd B ∧ Even C)) →
    (Even A → B % 8 = C % 8) → (Even B → C % 16 = 1) → (Even C → B % 16 = 15) →
    (Even A → B ^ p % 16 = C ^ q % 16) →
    (Even B → C % 32 = A ^ 4 % 32) → (Even C → (A ^ 4 + B) % 32 = 0) →
    4 * (p + q) ≤ p * q → (A * B * C) ^ 2 < C ^ q →
    A ^ 4 + B ^ p ≠ C ^ q

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro hsmall hlarge A B C p q hA hB hC hp hpp hq hqp hpq hab hcop hsize hpar hEvenA hEvenB hEvenC he
  have hpOdd := hpp.odd_of_ne_two (by omega)
  have hqOdd := hqp.odd_of_ne_two (by omega)
  have hA16 (ha : Even A) : B ^ p % 16 = C ^ q % 16 := by
    have hzero := even_pow_zero (n := 4) (m := 4) ha (by decide)
    have hh := hzero.add (Nat.ModEq.refl (B ^ p))
    rw [he, zero_add] at hh
    exact hh.symm
  have hB32 (hb : Even B) : C % 32 = A ^ 4 % 32 := by
    have hzero := even_pow_zero (n := p) (m := 5) hb hp
    have hh := (Nat.ModEq.refl (A ^ 4)).add hzero
    rw [he, add_zero] at hh
    exact (odd_pow_mod32 hqOdd (Or.inl (hEvenB hb))).symm.trans hh
  have hC32 (hc : Even C) : (A ^ 4 + B) % 32 = 0 := by
    have hzero := even_pow_zero (n := q) (m := 5) hc hq
    have hh := (Nat.ModEq.refl (A ^ 4)).add (odd_pow_mod32 hpOdd (Or.inr (hEvenC hc)))
    rw [he] at hh
    exact hh.symm.trans hzero
  by_cases hexp : p * q < 4 * (p + q)
  · obtain ⟨hp19, hq19, _⟩ := small_pairs hp hq hexp
    have hpair := small_prime_table ⟨p, by omega⟩ ⟨q, by omega⟩ hp hq hpp hqp hpq hexp
    exact hsmall A B C p q hA hB hC hp hpp hq hqp hpq hab hcop hsize hpar
      hEvenA hEvenB hEvenC hA16 hB32 hC32 hpair he
  · have hle := Nat.le_of_not_gt hexp
    have hprod := square_product_lt (Nat.pos_of_ne_zero hA) (Nat.pos_of_ne_zero hB)
      (Nat.pos_of_ne_zero hC) (by omega : 0 < p) hle he
    exact hlarge A B C p q hA hB hC hp hpp hq hqp hpq hab hcop hsize hpar
      hEvenA hEvenB hEvenC hA16 hB32 hC32 hle hprod he

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H3_R1_H2_R1_H3_R1
