import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H1_R1

-- Credit: @Cylonyx

/-!
# Restrict the prime support of the odd bases

For smooth summands, use the specialization of von Känel–Matschke's
S-unit database D1 to two proper powers with a power-of-two sum.
Theorem B of arXiv:1605.06079 gives completeness of D1. The filter to
this specialization leaves the single row (169, 343, 512).
The argument here excludes that row because 13 divides 169 but 13³ does not.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H1_R1_H2_R2

/-- The 53-smooth database classification for this power-of-two slice. -/
def H1 : Prop :=
  ∀ u v k : ℕ, 8 ≤ u → u ≤ v → 3 < k → u.Coprime v → u + v = 2 ^ k →
    (∀ r : ℕ, r.Prime → r ∣ u * v → r ≤ 53) →
    (∃ m e : ℕ, 2 ≤ m ∧ 2 ≤ e ∧ u = m ^ e) →
    (∃ m e : ℕ, 2 ≤ m ∧ 2 ≤ e ∧ v = m ^ e) →
    u = 169 ∧ v = 343 ∧ 2 ^ k = 512

/-- A hypothetical solution outside the 53-smooth slice. -/
def H2 : Prop :=
  ∀ {a b p q k : ℕ}, 1 < a → 1 < b → a % 2 = 1 → b % 2 = 1 →
    Nat.gcd a b = 1 → a % 8 + b % 8 = 8 →
    2 < p → p < q → Nat.Prime p → Nat.Prime q → 3 < k → (p ≠ 3 ∨ q ≠ 5) →
    (p ≠ 3 ∨ q ≠ 7) → (∃ r : ℕ, r.Prime ∧ r ∣ a * b ∧ 53 < r) →
    a ^ p + b ^ q ≠ 2 ^ k

private theorem pow_at_least_eight {a n : ℕ} (ha : 2 ≤ a) (hn : 3 ≤ n) :
    8 ≤ a ^ n := by
  calc
    8 = (2 : ℕ) ^ 3 := by decide
    _ ≤ a ^ 3 := Nat.pow_le_pow_left ha 3
    _ ≤ a ^ n := Nat.pow_le_pow_right (by omega) hn

private theorem pow_ne_169 {a n : ℕ} (hn : 3 ≤ n) : a ^ n ≠ 169 := by
  intro heq
  have hp : Nat.Prime 13 := by norm_num
  have hd : 13 ∣ a ^ n := by
    rw [heq]
    norm_num
  have hcube : 13 ^ 3 ∣ a ^ n :=
    (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hd) 3).trans (pow_dvd_pow a hn)
  rw [heq] at hcube
  have hle : (13 : ℕ) ^ 3 ≤ 169 := Nat.le_of_dvd (by decide) hcube
  change (2197 : ℕ) ≤ 169 at hle
  omega

private theorem smooth_powers {a b p q : ℕ}
    (hs : ¬ ∃ r : ℕ, r.Prime ∧ r ∣ a * b ∧ 53 < r) :
    ∀ r : ℕ, r.Prime → r ∣ a ^ p * b ^ q → r ≤ 53 := by
  intro r hr hd
  by_contra! hlarge
  apply hs
  refine ⟨r, hr, ?_, hlarge⟩
  rcases hr.dvd_mul.mp hd with ha | hb
  · exact dvd_mul_of_dvd_left (hr.dvd_of_dvd_pow ha) b
  · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hb) a

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H1_R1.H2 := by
  intro htable hlarge a b p q k ha hb hoa hob hco hres hp hpq hpp hqp hk h35 h37 heq
  by_cases hs : ∃ r : ℕ, r.Prime ∧ r ∣ a * b ∧ 53 < r
  · exact hlarge ha hb hoa hob hco hres hp hpq hpp hqp hk h35 h37 hs heq
  have hbases : a.Coprime b := hco
  have hpa : ∃ m e : ℕ, 2 ≤ m ∧ 2 ≤ e ∧ a ^ p = m ^ e :=
    ⟨a, p, ha, by omega, rfl⟩
  have hqb : ∃ m e : ℕ, 2 ≤ m ∧ 2 ≤ e ∧ b ^ q = m ^ e :=
    ⟨b, q, hb, by omega, rfl⟩
  have hsmooth : ∀ r : ℕ, r.Prime → r ∣ a ^ p * b ^ q → r ≤ 53 := smooth_powers hs
  rcases le_total (a ^ p) (b ^ q) with hab | hba
  · have hrow := htable (a ^ p) (b ^ q) k (pow_at_least_eight ha hp) hab hk
      (hbases.pow p q) heq hsmooth hpa hqb
    exact pow_ne_169 hp hrow.1
  · have heq' : b ^ q + a ^ p = 2 ^ k := (Nat.add_comm _ _).trans heq
    have hsmooth' : ∀ r : ℕ, r.Prime → r ∣ b ^ q * a ^ p → r ≤ 53 := by
      intro r hr hd
      exact hsmooth r hr (by simpa only [Nat.mul_comm] using hd)
    have hrow := htable (b ^ q) (a ^ p) k (pow_at_least_eight hb (by omega)) hba hk
      ((hbases.pow p q).symm) heq' hsmooth' hqb hpa
    exact pow_ne_169 (by omega : 3 ≤ q) hrow.1

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H1_R1_H2_R2
