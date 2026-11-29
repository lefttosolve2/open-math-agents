import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R18_H2_R1_H2_R1_H3_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H2_R1_H2_R1_H3_R2_H1_R1

open Polynomial

/-- Uniform lower bound from the normalized cyclotomic divisor product. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → 2 ^ n.totient < 4 * ((cyclotomic n ℤ).eval 2).natAbs

/-- The totient exponential dominates four times the even index outside three exceptions. -/
def H2 : Prop :=
  ∀ n : ℕ, Even n → 10 ≤ n → n ≠ 10 → n ≠ 12 → n ≠ 18 →
    4 * n ≤ 2 ^ n.totient

lemma product_at_two (n : ℕ) (hn : 0 < n) :
    ∏ d ∈ n.divisors, (cyclotomic d ℤ).eval 2 = 2 ^ n - 1 := by
  simpa only [eval_prod, eval_sub, eval_X, eval_pow, eval_one] using
    congrArg (eval (2 : ℤ)) (prod_cyclotomic_eq_X_pow_sub_one hn ℤ)

lemma value_1 : (cyclotomic 1 ℤ).eval 2 = 1 := by
  have h := product_at_two 1 (by decide)
  rw [show (1 : ℕ).divisors = {1} by decide] at h
  norm_num [Finset.prod_insert] at h ⊢ <;> omega

lemma value_2 : (cyclotomic 2 ℤ).eval 2 = 3 := by
  have h := product_at_two 2 (by decide)
  rw [show (2 : ℕ).divisors = {1, 2} by decide] at h
  norm_num [Finset.prod_insert, value_1] at h ⊢ <;> omega

lemma value_3 : (cyclotomic 3 ℤ).eval 2 = 7 := by
  have h := product_at_two 3 (by decide)
  rw [show (3 : ℕ).divisors = {1, 3} by decide] at h
  norm_num [Finset.prod_insert, value_1] at h ⊢ <;> omega

lemma value_4 : (cyclotomic 4 ℤ).eval 2 = 5 := by
  have h := product_at_two 4 (by decide)
  rw [show (4 : ℕ).divisors = {1, 2, 4} by decide] at h
  norm_num [Finset.prod_insert, value_1, value_2] at h ⊢ <;> omega

lemma value_5 : (cyclotomic 5 ℤ).eval 2 = 31 := by
  have h := product_at_two 5 (by decide)
  rw [show (5 : ℕ).divisors = {1, 5} by decide] at h
  norm_num [Finset.prod_insert, value_1] at h ⊢ <;> omega

lemma value_6 : (cyclotomic 6 ℤ).eval 2 = 3 := by
  have h := product_at_two 6 (by decide)
  rw [show (6 : ℕ).divisors = {1, 2, 3, 6} by decide] at h
  norm_num [Finset.prod_insert, value_1, value_2, value_3] at h ⊢ <;> omega

lemma value_9 : (cyclotomic 9 ℤ).eval 2 = 73 := by
  have h := product_at_two 9 (by decide)
  rw [show (9 : ℕ).divisors = {1, 3, 9} by decide] at h
  norm_num [Finset.prod_insert, value_1, value_3] at h ⊢ <;> omega

lemma value_10 : (cyclotomic 10 ℤ).eval 2 = 11 := by
  have h := product_at_two 10 (by decide)
  rw [show (10 : ℕ).divisors = {1, 2, 5, 10} by decide] at h
  norm_num [Finset.prod_insert, value_1, value_2, value_5] at h ⊢ <;> omega

lemma value_12 : (cyclotomic 12 ℤ).eval 2 = 13 := by
  have h := product_at_two 12 (by decide)
  rw [show (12 : ℕ).divisors = {1, 2, 3, 4, 6, 12} by decide] at h
  norm_num [Finset.prod_insert, value_1, value_2, value_3, value_4, value_6] at h ⊢ <;> omega

lemma value_18 : (cyclotomic 18 ℤ).eval 2 = 57 := by
  have h := product_at_two 18 (by decide)
  rw [show (18 : ℕ).divisors = {1, 2, 3, 6, 9, 18} by decide] at h
  norm_num [Finset.prod_insert, value_1, value_2, value_3, value_6, value_9] at h ⊢ <;> omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H2_R1_H2_R1_H3_R2.H1 := by
  intro bound growth a ha
  by_cases h₁ : 2*a = 10
  · norm_num [h₁, value_10]
  by_cases h₂ : 2*a = 12
  · norm_num [h₂, value_12]
  by_cases h₃ : 2*a = 18
  · norm_num [h₃, value_18]
  have hb := bound (2*a) (by omega)
  have hg := growth (2*a) ⟨a, by omega⟩ (by omega) h₁ h₂ h₃
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H2_R1_H2_R1_H3_R2_H1_R1
