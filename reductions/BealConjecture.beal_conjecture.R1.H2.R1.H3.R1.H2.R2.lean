import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H3_R1

-- Credit: @Cylonyx

/-!
# The quartic branch at reciprocal sum one half

The branch with exponent 3 is separate. For prime exponents p, q at least
five, reciprocal sum greater than one half forces both to be at most 19.
In the remaining range, the radical estimate forces
rad(A * B * C)^2 < C^q for any hypothetical solution.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H3_R1_H2_R2

open UniqueFactorizationMonoid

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
private theorem square_radical_lt {A B C p q : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hp : 0 < p)
    (hlarge : 4 * (p + q) ≤ p * q) (heq : A ^ 4 + B ^ p = C ^ q) :
    radical (A * B * C) ^ 2 < C ^ q := by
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
  have hrad_le : radical (A * B * C) ≤ A * B * C :=
    Nat.le_of_dvd (by positivity) (radical_dvd_self)
  have hrad : radical (A * B * C) ^ (4 * p) < C ^ (q * p + q * 4 + 4 * p) := by
    calc
      radical (A * B * C) ^ (4 * p) ≤ (A * B * C) ^ (4 * p) :=
        Nat.pow_le_pow_left hrad_le _
      _ = A ^ (4 * p) * B ^ (4 * p) * C ^ (4 * p) := by rw [mul_pow, mul_pow]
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
      _ ≤ (radical (A * B * C) ^ 2) ^ (4 * p) := Nat.pow_le_pow_left hle _
      _ = (radical (A * B * C) ^ (4 * p)) ^ 2 := pow_right_comm _ _ _
      _ < (C ^ (q * p + q * 4 + 4 * p)) ^ 2 := Nat.pow_lt_pow_left hrad (by decide)
      _ = C ^ ((q * p + q * 4 + 4 * p) * 2) := by rw [pow_mul]
      _ ≤ C ^ (q * (4 * p)) := Nat.pow_le_pow_right hC hexp
  exact (lt_irrefl _) hbad

/-- The branch with a cubic summand or cubic output. -/
def H1 : Prop :=
  ∀ {A B C p q : ℕ}, A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < p → p.Prime →
    2 < q → q.Prime → Nat.gcd A B = 1 → (p = 3 ∨ q = 3) → A ^ 4 + B ^ p ≠ C ^ q

/-- Reciprocal sum above one half with both prime exponents at least five. -/
def H2 : Prop :=
  ∀ {A B C p q : ℕ}, A ≠ 0 → B ≠ 0 → C ≠ 0 → 5 ≤ p → p.Prime →
    5 ≤ q → q.Prime → p ≤ 19 → q ≤ 19 → (p ≤ 7 ∨ q ≤ 7) →
    p * q < 4 * (p + q) → Nat.gcd A B = 1 → A ^ 4 + B ^ p ≠ C ^ q

/-- At reciprocal sum at most one half, only square-radical violations remain. -/
def H3 : Prop :=
  ∀ {A B C p q : ℕ}, A ≠ 0 → B ≠ 0 → C ≠ 0 → 5 ≤ p → p.Prime →
    5 ≤ q → q.Prime → 4 * (p + q) ≤ p * q → Nat.gcd A B = 1 →
    radical (A * B * C) ^ 2 < C ^ q → A ^ 4 + B ^ p ≠ C ^ q

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H3_R1.H2 := by
  intro hcubic hsmall hlarge A B C p q hA hB hC hp hpp hq hqp hab heq
  by_cases h3 : p = 3 ∨ q = 3
  · exact hcubic hA hB hC hp hpp hq hqp hab h3 heq
  have at_least_five {n : ℕ} (hn : 2 < n) (hnp : n.Prime) (hne : n ≠ 3) : 5 ≤ n := by
    by_contra! h
    have hn4 : n = 4 := by omega
    subst n
    exact (by decide : ¬ Nat.Prime 4) hnp
  have hp5 := at_least_five hp hpp (fun h => h3 (Or.inl h))
  have hq5 := at_least_five hq hqp (fun h => h3 (Or.inr h))
  by_cases hbound : p * q < 4 * (p + q)
  · obtain ⟨hp19, hq19, hmin⟩ := small_pairs hp5 hq5 hbound
    exact hsmall hA hB hC hp5 hpp hq5 hqp hp19 hq19 hmin hbound hab heq
  · have hle := Nat.le_of_not_gt hbound
    have hrad := square_radical_lt (Nat.pos_of_ne_zero hA) (Nat.pos_of_ne_zero hB)
      (Nat.pos_of_ne_zero hC) (by omega : 0 < p) hle heq
    exact hlarge hA hB hC hp5 hpp hq5 hqp hle hab hrad heq

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H3_R1_H2_R2
