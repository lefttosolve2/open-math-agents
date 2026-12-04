import OMAStatements.S_arxiv_2603_24256
import Mathlib
open Complex
open scoped BigOperators Real

namespace OMA.X_arxiv_2603_24256

theorem sinA (x : ℂ) (n : ℤ) : Complex.sin (x + n * π) = (-1 : ℂ)^n * Complex.sin x :=
  n.cast_negOnePow ℂ ▸ Complex.sin_antiperiodic.add_int_mul_eq n

theorem sinS (x : ℂ) (p : ℤ) : Complex.sin ((-1 : ℂ)^p * x) = (-1 : ℂ)^p * Complex.sin x := by
  rcases Int.even_or_odd p with h | h
  · simp [h.neg_one_zpow]
  · simp [h.neg_one_zpow, Complex.sin_neg]

theorem G1 (z : ℂ) (hz : Complex.sin (π * z) ≠ 0) :
    Gamma z * Gamma (-z) = -π / (z * Complex.sin (π * z)) := by
  have z0 : z ≠ 0 := by rintro rfl; simp at hz
  have h1 := Complex.Gamma_mul_Gamma_one_sub z
  have h2 : Gamma (1 - z) = (-z) * Gamma (-z) := by
    rw [show 1 - z = -z + 1 by ring, Complex.Gamma_add_one _ (neg_ne_zero.mpr z0)]
  rw [h2] at h1
  rw [eq_div_iff hz] at h1
  rw [eq_div_iff (mul_ne_zero z0 hz)]
  linear_combination -h1

theorem G2 (z : ℂ) (hz : Complex.sin (π * z) ≠ 0) :
    Gamma (z + 1) * Gamma (-z + 1) = π * z / Complex.sin (π * z) := by
  have z0 : z ≠ 0 := by rintro rfl; simp at hz
  have h1 := Complex.Gamma_mul_Gamma_one_sub z
  rw [Complex.Gamma_add_one _ z0, show -z + 1 = 1 - z by ring, mul_assoc, h1]
  ring

theorem sinrel (t x y e : ℂ) (p f : ℤ) (m : ℕ) (hte : t * e = m)
    (hx : x = (-1 : ℂ)^p * y + (f : ℂ) * e) :
    Complex.sin (π * (t * x)) = (-1 : ℂ)^(p + f * (m:ℤ)) * Complex.sin (π * (t * y)) := by
  have : π * (t * x) = (-1 : ℂ)^p * (π * (t * y)) + ((f * (m:ℤ) : ℤ) : ℂ) * π := by
    rw [hx]; push_cast; rw [← hte]; ring
  rw [this, sinA, sinS, zpow_add₀ (by norm_num : (-1:ℂ) ≠ 0)]
  ring


theorem factor (pi : ℕ) (t e a b c d : ℂ) (p q f g : ℤ) (hte : t * e = (pi : ℂ)) (t0 : t ≠ 0)
    (hcase : (a = (-1 : ℂ) ^ p * c + (f : ℂ) * e ∧ b = (-1 : ℂ) ^ q * d + (g : ℂ) * e) ∨
     (a = (-1 : ℂ) ^ p * d + (f : ℂ) * e ∧ b = (-1 : ℂ) ^ q * c + (g : ℂ) * e))
    (hs : ∀ x, x ∈ ({a, b, c, d} : Set ℂ) → Complex.sin (π * (t * x)) ≠ 0) :
      t ^ 4 * ((Gamma (t * c) * Gamma (-(t * c))) * (Gamma (t * d) * Gamma (-(t * d)))) /
        ((Gamma (t * a + 1) * Gamma (-(t * a) + 1)) *
         (Gamma (t * b + 1) * Gamma (-(t * b) + 1))) =
      (-1 : ℂ) ^ ((p + q) + (f + g) * (pi : ℤ)) * (a * b * c * d)⁻¹ := by
  have sa := hs a (by simp)
  have sb := hs b (by simp)
  have sc := hs c (by simp)
  have sd := hs d (by simp)
  have a0 : a ≠ 0 := by rintro rfl; simp at sa
  have b0 : b ≠ 0 := by rintro rfl; simp at sb
  have c0 : c ≠ 0 := by rintro rfl; simp at sc
  have d0 : d ≠ 0 := by rintro rfl; simp at sd
  rw [G1 _ sc, G1 _ sd, G2 _ sa, G2 _ sb]
  have hrel : Complex.sin (π * (t * a)) * Complex.sin (π * (t * b)) =
      (-1 : ℂ) ^ ((p + q) + (f + g) * (pi : ℤ)) *
        (Complex.sin (π * (t * c)) * Complex.sin (π * (t * d))) := by
    have hpow : (-1 : ℂ) ^ ((p + q) + (f + g) * (pi : ℤ)) =
        (-1 : ℂ) ^ (p + f * (pi:ℤ)) * (-1 : ℂ) ^ (q + g * (pi:ℤ)) := by
      rw [← zpow_add₀ (by norm_num : (-1:ℂ) ≠ 0)]; congr 1; ring
    rw [hpow]
    rcases hcase with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [sinrel t a c e p f pi hte ha, sinrel t b d e q g pi hte hb]; ring
    · rw [sinrel t a d e p f pi hte ha, sinrel t b c e q g pi hte hb]; ring
  generalize Complex.sin (π * (t * a)) = sA at sa hrel ⊢
  generalize Complex.sin (π * (t * b)) = sB at sb hrel ⊢
  generalize Complex.sin (π * (t * c)) = sC at sc hrel ⊢
  generalize Complex.sin (π * (t * d)) = sD at sd hrel ⊢
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have e1 : t ^ 4 * ((-↑π / (t * c * sC)) * (-↑π / (t * d * sD))) /
      ((↑π * (t * a) / sA) * (↑π * (t * b) / sB)) = sA * sB / (a * b * c * d * (sC * sD)) := by
    field_simp
  rw [e1, hrel]
  field_simp

theorem prodneg {ι : Type*} (s : Finset ι) (x : ι → ℤ) :
    ∏ i ∈ s, (-1 : ℂ) ^ (x i) = (-1 : ℂ) ^ (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, zpow_add₀ (by norm_num : (-1:ℂ) ≠ 0)]

end OMA.X_arxiv_2603_24256

open Complex
open scoped BigOperators Real

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_24256.main := by
  intro n parts e a b c d p q f g hpos he hcase hs
  unfold OMA.S_arxiv_2603_24256.edgeFactor
  rw [Finset.prod_congr rfl (fun i _ => OMA.X_arxiv_2603_24256.factor (parts i) ((parts i : ℂ) / e)
    e a b c d p q f g (by field_simp) (div_ne_zero (by exact_mod_cast (hpos i).ne') he) hcase (hs i))]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsum : (∏ i, (-1 : ℂ) ^ ((p + q) + (f + g) * ((parts i : ℕ) : ℤ))) =
      (-1 : ℂ) ^ ((p + q) * (n : ℤ) + (f + g) * (∑ i, (parts i : ℤ))) := by
    rw [OMA.X_arxiv_2603_24256.prodneg]
    congr 1
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Finset.mul_sum]
    simp [mul_comm]
  rw [hsum, zpow_neg, zpow_natCast, inv_pow]
  ring
