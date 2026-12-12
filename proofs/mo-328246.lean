import OMAStatements.S_mo_328246
import Mathlib

-- Problem: mo-328246
-- Upstream: https://mathoverflow.net/questions/328246
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_328246
open OMA.S_mo_328246
variable {n : ℕ}

lemma innerOne (A B : Tensor12 n) :
    (tensorInner 1 1 A B).re =
    ∑ i, ∑ p, ∑ k, (A i p k * starRingEnd ℂ (B i p k)).re := by
  simp [tensorInner, Matrix.one_apply, ite_mul, mul_ite, Finset.sum_ite_irrel]

lemma ricOne (μ : Fin n → ℝ) (A : Tensor12 n) :
    ricciTerms 1 1 (-1 + Matrix.diagonal (fun i => (μ i : ℂ))) A =
    ∑ i, ∑ p, ∑ k, (-1 + μ i + μ p - μ k) *
      (A i p k * starRingEnd ℂ (A i p k)).re := by
  have hd : (-1 + Matrix.diagonal (fun i => (μ i : ℂ)) : Matrix (Fin n) (Fin n) ℂ) =
      Matrix.diagonal (fun i => ((-1 + μ i : ℝ) : ℂ)) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [hd]
  simp [ricciTerms, raiseRicci, Matrix.one_apply, Matrix.diagonal_apply, ite_mul, mul_ite,
    Finset.sum_ite_irrel]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  repeat' refine Finset.sum_congr rfl fun _ _ => ?_
  ring

lemma nn (z : ℂ) : 0 ≤ (z * starRingEnd ℂ z).re := by
  simp
  nlinarith [sq_nonneg z.re, sq_nonneg z.im]

lemma posS (A : Tensor12 n) : 0 ≤ calabiS 1 1 A := by
  rw [calabiS, innerOne]
  repeat' apply Finset.sum_nonneg; intro _ _
  exact nn _

lemma cross (A B : Tensor12 n) :
    0 ≤ 2 * (tensorInner 1 1 A B).re + calabiS 1 1 A + calabiS 1 1 B := by
  simp only [calabiS, innerOne, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun k _ => ?_
  simp
  nlinarith [sq_nonneg ((A i p k).re + (B i p k).re),
    sq_nonneg ((A i p k).im + (B i p k).im)]

end OMA.Aux_mo_328246
open OMA.S_mo_328246 OMA.Aux_mo_328246

theorem OMA.solution : type_of% @OMA.S_mo_328246.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n g G R H A a b symmR
    have e : ∀ i p k, lapPsiFromCurv G R H i p k =
        -nablaRicEndo G R i p k + ∑ x, ∑ y, G y x * H x i y p k := by
      intro i p k
      simp only [lapPsiFromCurv, nablaRicEndo, mul_add, mul_neg,
        Finset.sum_add_distrib, Finset.sum_neg_distrib]
      simp_rw [fun x y p k => symmR x i y p k]
    refine ⟨e, ?_⟩
    intro hr hh
    have z : ∀ i p k, lapPsiFromCurv G R H i p k = 0 := by
      simp [e, hr, hh]
    exact ⟨z, by simp [calabiLaplacianS, tensorInner, z, ricciTerms, raiseRicci]⟩
  · intro r s l d u a b x c t hs ha hb hc _ hl hu hd hx
    have young (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (h : x^2 ≤ A*B) :
        0 ≤ A + B + 2*x := by
      by_contra! h'
      nlinarith [sq_nonneg (A-B), mul_neg_of_neg_of_pos h' (show 0 < A+B-2*x by linarith)]
    have y := young (r^2*(a+b)) (8*c*t⁻¹^2*s) (by positivity) (by positivity) (by
      linarith only [hx, mul_le_mul_of_nonneg_right hu
        (show 0 ≤ 8*r^2*s*(a+b) by positivity)])
    linarith only [y, mul_le_mul_of_nonneg_left hl (sq_nonneg r),
      mul_le_mul_of_nonneg_left hd hs]
  · intro n g G h A hg _
    have e : raiseRicci G (-g + h) = -G + G * h * G := by
      simp [raiseRicci, mul_add, add_mul, hg]
    refine ⟨e, ?_⟩
    simp only [ricciTerms, e, Matrix.add_apply, Matrix.neg_apply, calabiS, tensorInner,
      add_mul, mul_add, neg_mul, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      Complex.add_re, Complex.sub_re, Complex.neg_re]
    ring
  · intro n μ L A B a b hm hL
    dsimp only
    refine ⟨posS A, posS B, ?_⟩
    have bound : -(1 + L) * calabiS 1 1 A ≤
        ricciTerms 1 1 (-1 + Matrix.diagonal (fun i => (μ i : ℂ))) A := by
      rw [ricOne, calabiS, innerOne]
      simp only [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun p _ =>
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (nn _)
      linarith [hm i, hm p, hL k]
    refine ⟨bound, ?_⟩
    unfold calabiLaplacianS
    linarith only [bound, cross B A]
  · intro n hn C
    let x : Fin n := ⟨0, by omega⟩
    let y : Fin n := ⟨1, by omega⟩
    have hxy : x ≠ y := by simp [x, y]
    refine ⟨fun i => if i = x then 1 else |C| + 2,
      fun i p k => if i = x then if p = x then if k = y then 1 else 0 else 0 else 0, ?_, ?_⟩
    · intro i
      dsimp only
      split <;> positivity
    · dsimp only
      rw [ricOne, calabiS, innerOne]
      simp [apply_ite, Finset.sum_ite_irrel, Ne.symm hxy]
      linarith [le_abs_self C]
