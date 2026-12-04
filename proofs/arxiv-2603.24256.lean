import OMAStatements.S_arxiv_2603_24256
import Mathlib

namespace OMA.S_arxiv_2603_24256

open Complex
open scoped BigOperators Real

lemma r_negpow (N : ℤ) : (-1 : ℂ) ^ N = 1 ∨ (-1 : ℂ) ^ N = -1 := by
  rcases Int.even_or_odd N with h | h
  · left; exact h.neg_one_zpow
  · right; exact h.neg_one_zpow

lemma r_sin_shift (x : ℂ) (N : ℤ) : sin (x + N * π) = (-1 : ℂ) ^ N * sin x := by
  have := Complex.sin_antiperiodic.add_int_mul_eq N (x := x)
  rw [this]
  congr 1
  rcases Int.even_or_odd N with h | h
  · rw [Int.negOnePow_even _ h, h.neg_one_zpow]; simp
  · rw [Int.negOnePow_odd _ h, h.neg_one_zpow]; simp

lemma r_sin_sign (y : ℂ) (p : ℤ) : sin ((-1 : ℂ) ^ p * y) = (-1 : ℂ) ^ p * sin y := by
  rcases r_negpow p with h | h <;> rw [h] <;> simp [sin_neg]

lemma r_G1 (z : ℂ) (hz : z ≠ 0) :
    Gamma z * Gamma (-z) = - (π / (z * sin (π * z))) := by
  have h1 := Complex.Gamma_mul_Gamma_one_sub z
  have h2 : Gamma (1 - z) = (-z) * Gamma (-z) := by
    rw [show 1 - z = -z + 1 by ring]; exact Complex.Gamma_add_one _ (neg_ne_zero.2 hz)
  rw [h2] at h1
  have h3 : Gamma z * Gamma (-z) = (π / sin (π * z)) / (-z) := by
    rw [← h1]; field_simp
  rw [h3, div_neg, neg_inj, div_div, mul_comm (sin _)]

lemma r_G2 (z : ℂ) (hz : z ≠ 0) :
    Gamma (z + 1) * Gamma (-z + 1) = π * z / sin (π * z) := by
  rw [Complex.Gamma_add_one _ hz, show -z + 1 = 1 - z by ring]
  have h1 := Complex.Gamma_mul_Gamma_one_sub z
  rw [mul_assoc, h1]; ring

lemma r_fac (k : ℕ) (e a b c d : ℂ) (p q f g : ℤ) (he : e ≠ 0)
    (hconf : (a = (-1 : ℂ) ^ p * c + (f : ℂ) * e ∧ b = (-1 : ℂ) ^ q * d + (g : ℂ) * e) ∨
     (a = (-1 : ℂ) ^ p * d + (f : ℂ) * e ∧ b = (-1 : ℂ) ^ q * c + (g : ℂ) * e))
    (hsin : ∀ x, x ∈ ({a, b, c, d} : Set ℂ) → sin (π * ((k : ℂ) / e * x)) ≠ 0) :
    ((k : ℂ) / e) ^ 4 * ((Gamma ((k : ℂ) / e * c) * Gamma (-((k : ℂ) / e * c))) *
        (Gamma ((k : ℂ) / e * d) * Gamma (-((k : ℂ) / e * d)))) /
      ((Gamma ((k : ℂ) / e * a + 1) * Gamma (-((k : ℂ) / e * a) + 1)) *
        (Gamma ((k : ℂ) / e * b + 1) * Gamma (-((k : ℂ) / e * b) + 1))) =
      (-1 : ℂ) ^ (p + q + (f + g) * (k : ℤ)) / (a * b * c * d) := by
  set t : ℂ := (k : ℂ) / e with ht
  have hSa := hsin a (by simp)
  have hSb := hsin b (by simp)
  have hSc := hsin c (by simp)
  have hSd := hsin d (by simp)
  have nz : ∀ x : ℂ, sin (π * (t * x)) ≠ 0 → t * x ≠ 0 := by
    intro x hx h0; rw [h0, mul_zero, sin_zero] at hx; exact hx rfl
  have ha := nz a hSa
  have hb := nz b hSb
  have hc := nz c hSc
  have hd := nz d hSd
  have hte : t * e = k := by rw [ht]; field_simp
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [r_G1 _ hc, r_G1 _ hd, r_G2 _ ha, r_G2 _ hb]
  have hsign : (-1 : ℂ) ^ (p + q + (f + g) * (k : ℤ)) =
      ((-1 : ℂ) ^ (f * (k : ℤ)) * (-1 : ℂ) ^ p) * ((-1 : ℂ) ^ (g * (k : ℤ)) * (-1 : ℂ) ^ q) := by
    rw [show p + q + (f + g) * (k : ℤ) = f * k + p + (g * k + q) by ring,
      zpow_add₀ (by norm_num), zpow_add₀ (by norm_num), zpow_add₀ (by norm_num)]
  have shift : ∀ (x y : ℂ) (r m : ℤ), x = (-1 : ℂ) ^ r * y + (m : ℂ) * e →
      sin (π * (t * x)) = ((-1 : ℂ) ^ (m * (k : ℤ)) * (-1 : ℂ) ^ r) * sin (π * (t * y)) := by
    intro x y r m hx
    have : π * (t * x) = (-1 : ℂ) ^ r * (π * (t * y)) + ((m * (k : ℤ) : ℤ) : ℂ) * π := by
      rw [hx]; push_cast; rw [← hte]; ring
    rw [this, r_sin_shift, r_sin_sign]; ring
  have ht0 : t ≠ 0 := left_ne_zero_of_mul ha
  have ha0 : a ≠ 0 := right_ne_zero_of_mul ha
  have hb0 : b ≠ 0 := right_ne_zero_of_mul hb
  have hc0 : c ≠ 0 := right_ne_zero_of_mul hc
  have hd0 : d ≠ 0 := right_ne_zero_of_mul hd
  have hSc' : sin (t * π * c) ≠ 0 := by rwa [show t * π * c = π * (t * c) by ring]
  have hSd' : sin (t * π * d) ≠ 0 := by rwa [show t * π * d = π * (t * d) by ring]
  rcases hconf with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [shift a c p f h1, shift b d q g h2, hsign]
    field_simp
  · rw [shift a d p f h1, shift b c q g h2, hsign]
    field_simp

lemma r_prod_sign_s {ι : Type*} (s : Finset ι) (m : ι → ℤ) :
    ∏ i ∈ s, (-1 : ℂ) ^ (m i) = (-1 : ℂ) ^ (∑ i ∈ s, m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, zpow_add₀ (by norm_num)]

lemma r_prod_sign {n : ℕ} (m : Fin n → ℤ) : ∏ i, (-1 : ℂ) ^ (m i) = (-1 : ℂ) ^ (∑ i, m i) :=
  r_prod_sign_s _ m

theorem r_main : ∀ {n : ℕ} (parts : Fin n → ℕ) (e a b c d : ℂ)
    (p q f g : ℤ),
    (∀ i, 0 < parts i) → e ≠ 0 →
    ((a = (-1 : ℂ) ^ p * c + (f : ℂ) * e ∧ b = (-1 : ℂ) ^ q * d + (g : ℂ) * e) ∨
     (a = (-1 : ℂ) ^ p * d + (f : ℂ) * e ∧ b = (-1 : ℂ) ^ q * c + (g : ℂ) * e)) →
    (∀ i x, x ∈ ({a, b, c, d} : Set ℂ) →
      sin (π * ((parts i : ℂ) / e * x)) ≠ 0) →
    edgeFactor parts e a b c d =
      (-1 : ℂ) ^ ((p + q) * (n : ℤ) + (f + g) * (∑ i, (parts i : ℤ))) *
        (a * b * c * d) ^ (-(n : ℤ)) / ∏ i, (parts i : ℂ) := by
  intro n parts e a b c d p q f g hpos he hconf hsin
  dsimp only [edgeFactor]
  rw [Finset.prod_congr rfl (fun i _ => r_fac (parts i) e a b c d p q f g he hconf (hsin i)),
    Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    r_prod_sign]
  have hs : ∑ i, (p + q + (f + g) * ((parts i : ℕ) : ℤ)) =
      (p + q) * (n : ℤ) + (f + g) * (∑ i, (parts i : ℤ)) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum]
    simp [mul_comm]
  rw [hs, zpow_neg, zpow_natCast]
  ring

end OMA.S_arxiv_2603_24256

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_24256.main := by
  exact OMA.S_arxiv_2603_24256.r_main
