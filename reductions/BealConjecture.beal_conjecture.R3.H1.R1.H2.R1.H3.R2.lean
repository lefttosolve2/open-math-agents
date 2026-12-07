import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1
import Mathlib

-- Credit: @Cylonyx

/-!
Separate unit summands from the case of three nonunit bases. Pairwise
coprimality forces at least three distinct base primes in the nonunit case.
The nonunit case also carries the strict product bounds.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H3_R2

private theorem no_coprime_triple_two_prime_support {A B C p q : ℕ}
    (hA : 2 ≤ A) (hB : 2 ≤ B) (hC : 2 ≤ C)
    (hAB : Nat.Coprime A B) (hAC : Nat.Coprime A C) (hBC : Nat.Coprime B C)
    (hsupp : ∀ r : ℕ, r.Prime → r ∣ A * B * C → r = p ∨ r = q) : False := by
  obtain ⟨pa, hpa, hdA⟩ := Nat.exists_prime_and_dvd (by omega : A ≠ 1)
  obtain ⟨pb, hpb, hdB⟩ := Nat.exists_prime_and_dvd (by omega : B ≠ 1)
  obtain ⟨pc, hpc, hdC⟩ := Nat.exists_prime_and_dvd (by omega : C ≠ 1)
  have ca : pa = p ∨ pa = q :=
    hsupp pa hpa (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdA B) C)
  have cb : pb = p ∨ pb = q :=
    hsupp pb hpb (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdB A) C)
  have cc : pc = p ∨ pc = q :=
    hsupp pc hpc (dvd_mul_of_dvd_right hdC (A * B))
  have clash : ∀ {X Y r : ℕ}, Nat.Coprime X Y → r.Prime → r ∣ X → r ∣ Y → False := by
    intro X Y r hco hr h1 h2
    have : r ∣ 1 := by
      rw [← hco]
      exact Nat.dvd_gcd h1 h2
    exact hr.ne_one (Nat.dvd_one.mp this)
  rcases ca with ha | ha <;> rcases cb with hb | hb <;> rcases cc with hc | hc
  · exact clash hAB hpa hdA (by rwa [ha, ← hb])
  · exact clash hAB hpa hdA (by rwa [ha, ← hb])
  · exact clash hAC hpa hdA (by rwa [ha, ← hc])
  · exact clash hBC hpb hdB (by rwa [hb, ← hc])
  · exact clash hBC hpb hdB (by rwa [hb, ← hc])
  · exact clash hAC hpa hdA (by rwa [ha, ← hc])
  · exact clash hAB hpa hdA (by rwa [ha, ← hb])
  · exact clash hAB hpa hdA (by rwa [ha, ← hb])

private theorem lt_top {A B C x y z : ℕ} (hB : 0 < B) (heq : A ^ x + B ^ y = C ^ z) :
    A ^ x < C ^ z := by
  have : 0 < B ^ y := pow_pos hB _
  omega

private theorem base_prod_bound {A B C x y z : ℕ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hx : 0 < x) (hy : 0 < y) (heq : A ^ x + B ^ y = C ^ z) :
    (A * B * C) ^ (x * y) < C ^ (z * y + z * x + x * y) := by
  have hAx : A ^ x < C ^ z := lt_top hB heq
  have hBy : B ^ y < C ^ z := by
    have : 0 < A ^ x := pow_pos hA _
    omega
  have h1 : A ^ (x * y) < C ^ (z * y) := by
    rw [pow_mul, pow_mul]
    exact Nat.pow_lt_pow_left hAx hy.ne'
  have h2 : B ^ (x * y) < C ^ (z * x) := by
    rw [Nat.mul_comm x y, pow_mul, pow_mul]
    exact Nat.pow_lt_pow_left hBy hx.ne'
  calc (A * B * C) ^ (x * y)
      = A ^ (x * y) * B ^ (x * y) * C ^ (x * y) := by rw [mul_pow, mul_pow]
    _ < C ^ (z * y) * C ^ (z * x) * C ^ (x * y) := by
        have hCpos : 0 < C ^ (x * y) := pow_pos hC _
        exact Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt h1 h2) le_rfl hCpos
    _ = C ^ (z * y + z * x + x * y) := by rw [← pow_add, ← pow_add]

private theorem square_product_lt {a b c x y z : ℕ}
    (hc : 0 < c) (hx : 0 < x) (hy : 0 < y)
    (hP : (a * b * c) ^ (x * y) < c ^ (z * y + z * x + x * y))
    (hbound : 2 * (x * y + x * z + y * z) ≤ x * y * z) :
    (a * b * c) ^ 2 < c ^ z := by
  have hExp : (z * y + z * x + x * y) * 2 ≤ z * (x * y) := by
    nlinarith only [hbound]
  apply (Nat.pow_lt_pow_iff_left (Nat.mul_ne_zero hx.ne' hy.ne')).mp
  calc
    ((a * b * c) ^ 2) ^ (x * y) = ((a * b * c) ^ (x * y)) ^ 2 := pow_right_comm _ _ _
    _ < (c ^ (z * y + z * x + x * y)) ^ 2 := Nat.pow_lt_pow_left hP (by decide)
    _ = c ^ ((z * y + z * x + x * y) * 2) := (pow_mul _ _ _).symm
    _ ≤ c ^ (z * (x * y)) := Nat.pow_le_pow_right hc hExp
    _ = (c ^ z) ^ (x * y) := pow_mul _ _ _

/-- Unit summands reduce to the consecutive-powers case of Mihăilescu's theorem. -/
def H1 : Prop :=
  ∀ b c y z : ℕ, 2 ≤ b → 2 ≤ c → (y.Prime ∧ Odd y) → (z.Prime ∧ Odd z) →
    b.Coprime c → (Even c → 8 ∣ 1 + b) → 1 + b ^ y ≠ c ^ z

/-- The nonunit branch needs at least three distinct prime divisors. -/
def H2 : Prop :=
  ∀ a b c i j r : ℕ, 2 ≤ a → 2 ≤ b → 2 ≤ c → a.Coprime b →
    (i.Prime ∧ Odd i) → (j.Prime ∧ Odd j) → (r.Prime ∧ Odd r) → i < j →
    (a.Coprime c ∧ b.Coprime c) →
    ((Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨ (Odd a ∧ Odd b ∧ Even c)) →
    (Even c → 8 ∣ a + b) →
    (¬ ∃ p q : ℕ, ∀ l : ℕ, l.Prime → l ∣ a * b * c → l = p ∨ l = q) →
    (a * b * c) ^ (i * j) < c ^ (r * j + r * i + i * j) →
    (2 * (i * j + i * r + j * r) ≤ i * j * r → (a * b * c) ^ 2 < c ^ r) →
    a ^ i + b ^ j ≠ c ^ r

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1.H3 := by
  intro h1 h2 a b c i j r ha hb hcpos hab hi hj hr hij hcop ⟨hc, hmax⟩ hpar hres heq
  by_cases hua : a = 1
  · have hb2 : 2 ≤ b := by simpa [hua, max_eq_right (show 1 ≤ b by omega)] using hmax
    exact h1 b c j r hb2 hc hj hr hcop.2 (by simpa [hua] using hres)
      (by simpa [hua] using heq)
  by_cases hub : b = 1
  · have ha2 : 2 ≤ a := by simpa [hub, max_eq_left (show 1 ≤ a by omega)] using hmax
    exact h1 a c i r ha2 hc hi hr hcop.1 (by simpa [hub, Nat.add_comm] using hres)
      (by simpa [hub, Nat.add_comm] using heq)
  have ha2 : 2 ≤ a := by omega
  have hb2 : 2 ≤ b := by omega
  have hsupport : ¬ ∃ p q : ℕ, ∀ l : ℕ, l.Prime → l ∣ a * b * c → l = p ∨ l = q := by
    rintro ⟨p, q, hpq⟩
    exact no_coprime_triple_two_prime_support ha2 hb2 hc hab hcop.1 hcop.2 hpq
  have hprod := base_prod_bound ha hb hcpos hi.1.pos hj.1.pos heq
  exact h2 a b c i j r ha2 hb2 hc hab hi hj hr hij hcop hpar hres hsupport
    hprod (square_product_lt hcpos hi.1.pos hj.1.pos hprod) heq

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H3_R2
