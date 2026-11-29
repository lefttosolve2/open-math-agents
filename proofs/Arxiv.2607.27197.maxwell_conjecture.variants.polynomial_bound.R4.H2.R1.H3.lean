import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R4_H2_R1
import Mathlib

/-! Cover a finite sample by two relatively prime products of coordinate factors. -/

open scoped BigOperators
open MvPolynomial

namespace MaxwellCoprimeSample

abbrev P := MvPolynomial (Fin 3) ℝ
abbrev E := EuclideanSpace ℝ (Fin 3)

lemma affine_irreducible (i : Fin 3) (a : ℝ) :
    Irreducible (X i - C a : P) := by
  have h := MvPolynomial.irreducible_mul_X_add (1 : P) (-C a) i
    (by simp) (by simp) (by simp) (by exact isRelPrime_one_left)
  simpa only [one_mul, sub_eq_add_neg] using h

lemma affine_coprime (a b : ℝ) : IsRelPrime (X 0 - C a : P) (X 1 - C b) := by
  apply (affine_irreducible 0 a).isRelPrime_iff_not_dvd.mpr
  intro h
  let f : P →+* P := MvPolynomial.eval₂Hom MvPolynomial.C
    (fun i => if i = 0 then C a else X i)
  have hf : f (X 0 - C a) = 0 := by simp [f]
  have hg : f (X 1 - C b) = (X 1 - C b : P) := by simp [f]
  have hh := map_dvd f h
  rw [hf, hg] at hh
  exact (affine_irreducible 1 b).ne_zero (zero_dvd_iff.mp hh)

lemma product_degree (T : Finset E) (i : Fin 3) :
    (∏ x ∈ T, (X i - C (x i) : P)).totalDegree ≤ T.card := by
  calc
    _ ≤ ∑ x ∈ T, (X i - C (x i) : P).totalDegree := totalDegree_finsetProd T _
    _ ≤ ∑ _x ∈ T, 1 := by
      apply Finset.sum_le_sum
      intro x hx
      exact (totalDegree_sub_C_le _ _).trans (by simp)
    _ = _ := by simp

theorem exists_coprime_vanishing (T : Finset E) :
    ∃ P Q : MvPolynomial (Fin 3) ℝ, P ≠ 0 ∧ Q ≠ 0 ∧ IsRelPrime P Q ∧
      P.totalDegree ≤ T.card ∧ Q.totalDegree ≤ T.card ∧
      ∀ x ∈ T, MvPolynomial.eval (fun j => x j) P = 0 ∧
        MvPolynomial.eval (fun j => x j) Q = 0 := by
  classical
  let P : MaxwellCoprimeSample.P := ∏ x ∈ T, (X 0 - C (x 0) : MaxwellCoprimeSample.P)
  let Q : MaxwellCoprimeSample.P := ∏ x ∈ T, (X 1 - C (x 1) : MaxwellCoprimeSample.P)
  refine ⟨P, Q, ?_, ?_, ?_, product_degree T 0, product_degree T 1, ?_⟩
  · apply Finset.prod_ne_zero_iff.mpr
    intro x hx
    exact (affine_irreducible 0 (x 0)).ne_zero
  · apply Finset.prod_ne_zero_iff.mpr
    intro x hx
    exact (affine_irreducible 1 (x 1)).ne_zero
  · apply IsRelPrime.prod_left
    intro x hx
    apply IsRelPrime.prod_right
    intro y hy
    exact affine_coprime (x 0) (y 1)
  · intro x hx
    constructor <;> simp only [P, Q, MvPolynomial.eval_prod, MvPolynomial.eval_sub,
      MvPolynomial.eval_X, MvPolynomial.eval_C]
    · exact Finset.prod_eq_zero hx (sub_self _)
    · exact Finset.prod_eq_zero hx (sub_self _)


end MaxwellCoprimeSample

theorem OMA.solution : OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R4_H2_R1.H3 :=
  MaxwellCoprimeSample.exists_coprime_vanishing
