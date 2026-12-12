import OMAStatements.S_mo_435953
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.Notation

open OMA.S_mo_435953 Matrix
namespace OMA.CrossSymbol

private lemma polar (G : FourDimGaugeComplex) (x : G.Omega2) :
    G.inner2 (projPlus G x) (projPlus G x) -
    G.inner2 (projMinus G x) (projMinus G x) = G.inner2 x (G.star2 x) := by
  have add (a b c) : G.inner2 a (G.add2 b c) = G.inner2 a b + G.inner2 a c := by
    rw [G.inner2_comm, G.inner2_add_left, G.inner2_comm b, G.inner2_comm c]
  have neg (a b) : G.inner2 a (G.neg2 b) = -G.inner2 a b := by
    rw [G.inner2_comm, G.inner2_neg_left, G.inner2_comm]
  have sm (r a b) : G.inner2 a (G.smul2 r b) = r * G.inner2 a b := by
    rw [G.inner2_comm, G.inner2_smul_left, G.inner2_comm]
  simp only [projPlus, projMinus, G.inner2_smul_left, sm, G.inner2_add_left, add,
    G.inner2_neg_left, neg, G.inner2_comm (G.star2 x) x]
  ring

private def P (x : Fin 4 → ℝ) : Matrix (Fin 3) (Fin 4) ℝ :=
  !![-x 1, x 0, -x 3, x 2; -x 2, x 3, x 0, -x 1; -x 3, -x 2, x 1, x 0]

private def A (x : Fin 4 → ℝ) : Matrix (Fin 3) (Fin 4) ℝ :=
  !![-x 1, x 0, x 3, -x 2; -x 2, -x 3, x 0, x 1; -x 3, x 2, -x 1, x 0]

set_option maxHeartbeats 2400000 in
private lemma basis :
    hodgeStar2Mat * sdBasisMat = sdBasisMat ∧
    hodgeStar2Mat * asdBasisMat = -asdBasisMat ∧
    sdBasisMat.transpose * sdBasisMat = (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
    asdBasisMat.transpose * asdBasisMat = (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
    sdBasisMat.transpose * asdBasisMat = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [hodgeStar2Mat, sdBasisMat, asdBasisMat, Matrix.mul_apply,
        Matrix.one_apply, Fin.sum_univ_succ]

set_option maxHeartbeats 2200000 in
private lemma frames (x : Fin 4 → ℝ) :
    sdBasisMat.transpose * extSymbolMat x = P x ∧
    asdBasisMat.transpose * extSymbolMat x = A x := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [P, A, sdBasisMat, asdBasisMat, extSymbolMat, Matrix.mul_apply, Fin.sum_univ_succ]

set_option maxHeartbeats 1800000 in
private lemma gram (x : Fin 4 → ℝ) :
    P x * (P x)ᵀ = normSq4 x • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
    A x * (A x)ᵀ = normSq4 x • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
    (P x)ᵀ * P x = (A x)ᵀ * A x := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [P, A, normSq4, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ] <;> ring

private lemma fact (x : Fin 4 → ℝ) :
    sigmaPlusMinus x = (1 / 2 : ℝ) • (P x * (A x)ᵀ) ∧
    sigmaMinusMinus x = (1 / 2 : ℝ) • (A x * (A x)ᵀ) := by
  obtain ⟨hp, ha⟩ := frames x
  simp only [sigmaPlusMinus, sigmaMinusMinus, ← hp, ← ha,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, and_self]

private lemma mixed (B C : Matrix (Fin 3) (Fin 4) ℝ) (r : ℝ)
    (h : Bᵀ * B = Cᵀ * C) (hc : C * Cᵀ = r • (1 : Matrix (Fin 3) (Fin 3) ℝ)) :
    ((1 / 2 : ℝ) • (B * Cᵀ))ᵀ * ((1 / 2 : ℝ) • (B * Cᵀ)) =
      ((1 / 4 : ℝ) * r ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, ← Matrix.mul_assoc Bᵀ, h,
    Matrix.mul_assoc Cᵀ, hc, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, hc]
  simp only [smul_smul]
  congr 1
  ring

end OMA.CrossSymbol

open OMA.CrossSymbol

theorem OMA.solution : type_of% @OMA.S_mo_435953.main := by
  refine ⟨?_, basis, ?_, ?_⟩
  · intro G Ψ h
    have e : dStar3 G (G.d2 Ψ) = G.neg2 (G.star2 (G.d1 (dStar2 G Ψ))) := by
      simp only [dStar2, dStar3, h, G.d2_neg, G.star3_neg, G.neg1_neg1]
    rw [e]
    refine ⟨rfl, rfl, by rw [G.neg2_neg2]; rfl, ?_⟩
    rw [polar, G.inner2_comm _ (G.neg2 _), G.inner2_neg_left, neg_neg, G.inner2_comm]
  · intro x
    obtain ⟨hp, ha, he⟩ := gram x
    rw [(fact x).1, (fact x).2]
    refine ⟨by rw [ha, smul_smul], mixed _ _ _ he ha, ?_⟩
    simpa only [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose] using
      mixed (A x) (P x) _ he.symm hp
  · rintro ⟨L, h⟩
    have entry (x : Fin 4 → ℝ) := congrFun (congrFun ((fact x).1.symm.trans (h x)) 0) 0
    have coeff (x : Fin 4 → ℝ) :
        (1 / 2 : ℝ) * (x 1 * x 1 + (x 0 * x 0 + (-x 3 * x 3 + x 2 * -x 2))) =
          normSq4 x * L 0 0 := by
      have e := entry x
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at e
      convert e using 1
      simp [P, A]
    have u := coeff (fun i => if i = 0 then 1 else 0)
    have v := coeff (fun i => if i = 2 then 1 else 0)
    norm_num [normSq4, show (3 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide,
      show (0 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 2 by decide,
      show (3 : Fin 4) ≠ 2 by decide] at u v
    linarith
