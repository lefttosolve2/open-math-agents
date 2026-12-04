import OMAReductions.R_oeis_a034878_R2_H1_R1
import Mathlib

-- Reduction oeis-a034878.R2.H1.R1.H1.R1 of step oeis-a034878.R2.H1.R1.H1
-- Credit: @joe-salamy-2

/-!
Split `H1` of `R2.H1.R1` by the 2-adic size of `n = k*(k-1)`. When `16` does not
divide `n`, only `2!` and `3!` can occur in a factorial product and the 2-adic
valuation of `n` is at most three, whence `n = k*(k-1) <= 216` and `k <= 15`.
That kills the whole complementary region, so only `16 | k*(k-1)` (i.e. `k = 1`
mod 16, since `k` is odd) remains hard.
-/

namespace OMA.R_oeis_a034878_R2_H1_R1_H1_R1

open OMA.S_oeis_a034878

/-- The 2-adically large case of the odd pronic problem: `16` divides `k*(k-1)`. -/
def H1 : Prop :=
  ∀ k : ℕ, 10^12 < k → Odd k → ¬ k.Prime → ¬ (k-1).Prime →
    120 ∣ k*(k-1) → 16 ∣ k*(k-1) → ¬ IsJordanPolya (k*(k-1))

/-- Without a factor of sixteen, a pronic product of factorials is tiny. -/
def H2 : Prop :=
  ∀ k : ℕ, ¬ 16 ∣ k*(k-1) → IsJordanPolya (k*(k-1)) → k ≤ 15

private theorem factorial_product_pos (l : List ℕ) :
    0 < (l.map Nat.factorial).prod := by
  induction l with
  | nil => decide
  | cons a l ih => exact Nat.mul_pos (Nat.factorial_pos a) ih

/-- A factorial product with 2-adic valuation at most three is bounded by the
corresponding power of six: only the factors with index at most five occur. -/
private theorem factorial_product_le_of_not_sixteen_dvd (l : List ℕ)
    (h : ¬ 16 ∣ (l.map Nat.factorial).prod) :
    (l.map Nat.factorial).prod ≤ 6 ^ ((l.map Nat.factorial).prod.factorization 2) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons] at h ⊢
    have ht : ¬ 16 ∣ (l.map Nat.factorial).prod := fun ht =>
      h (dvd_mul_of_dvd_right ht _)
    have ha : a < 6 := by
      by_contra! hag
      have hdiv : 16 ∣ a.factorial :=
        (show 16 ∣ (6 : ℕ).factorial by decide).trans (Nat.factorial_dvd_factorial hag)
      exact h (dvd_mul_of_dvd_left hdiv _)
    have hb : a.factorial ≤ 6 ^ (a.factorial.factorization 2) := by
      have hsmall (m e : ℕ) (hd : 2 ^ e ∣ m.factorial)
          (hle : m.factorial ≤ 6 ^ e) : m.factorial ≤ 6 ^ (m.factorial.factorization 2) :=
        hle.trans (Nat.pow_le_pow_right (by decide)
          ((Nat.prime_two.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mp hd))
      interval_cases a
      · exact hsmall 0 0 (by decide) (by decide)
      · exact hsmall 1 0 (by decide) (by decide)
      · exact hsmall 2 1 (by decide) (by decide)
      · exact hsmall 3 1 (by decide) (by decide)
      · exact hsmall 4 3 (by decide) (by decide)
      · exact hsmall 5 3 (by decide) (by decide)
    rw [Nat.factorization_mul (Nat.factorial_ne_zero _) (factorial_product_pos l).ne',
      Finsupp.add_apply, pow_add]
    exact Nat.mul_le_mul hb (ih ht)

/-- A pronic product of factorials without a factor of sixteen is at most 216. -/
theorem le_of_not_sixteen_dvd {k : ℕ}
    (h : IsJordanPolya (k*(k-1))) (h16 : ¬ 16 ∣ k*(k-1)) : k ≤ 15 := by
  obtain ⟨l, hl⟩ := h
  have hpow : k*(k-1) ≤ 6 ^ ((k*(k-1)).factorization 2) := by
    have hcert := factorial_product_le_of_not_sixteen_dvd l (by rwa [hl])
    simpa only [hl] using hcert
  have hv : (k*(k-1)).factorization 2 ≤ 3 := by
    by_contra! hv
    exact h16 ((Nat.pow_dvd_pow 2 (show 4 ≤ _ from hv)).trans (Nat.ordProj_dvd _ 2))
  have hbound : k*(k-1) ≤ 216 :=
    hpow.trans (Nat.pow_le_pow_right (by decide) hv)
  by_contra! hkbig
  have hh := Nat.mul_le_mul (show 16 ≤ k by omega) (show 15 ≤ k-1 by omega)
  omega

theorem h2_proof : H2 := by
  intro k h16 hjp
  exact le_of_not_sixteen_dvd hjp h16

theorem main : H1 → H2 → OMA.R_oeis_a034878_R2_H1_R1.H1 := by
  intro h1 h2 k hk hodd hnp hnp' h120 hf hp hjp
  by_cases h16 : 16 ∣ k*(k-1)
  · exact h1 k hk hodd hnp hnp' h120 h16 hjp
  · have hsmall := h2 k h16 hjp
    omega

end OMA.R_oeis_a034878_R2_H1_R1_H1_R1
