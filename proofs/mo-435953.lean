import OMAStatements.S_mo_435953
import Mathlib.Tactic

open OMA.S_mo_435953

namespace OMA.P_mo_435953

lemma star_identity (G : FourDimGaugeComplex) (ψ : G.Omega2)
    (h : G.star2 ψ = G.neg2 ψ) :
    dStar3 G (G.d2 ψ) = G.neg2 (G.star2 (G.d1 (dStar2 G ψ))) := by
  simp only [dStar2, dStar3, h, G.d2_neg, G.star3_neg, G.neg1_neg1]

lemma energy (G : FourDimGaugeComplex) (x : G.Omega2) :
    G.inner2 (projPlus G x) (projPlus G x) -
      G.inner2 (projMinus G x) (projMinus G x) =
    -G.inner2 x (G.neg2 (G.star2 x)) := by
  have add_right (a b c : G.Omega2) :
      G.inner2 a (G.add2 b c) = G.inner2 a b + G.inner2 a c := by
    rw [G.inner2_comm a, G.inner2_add_left, G.inner2_comm b a, G.inner2_comm c a]
  have neg_right (a b : G.Omega2) : G.inner2 a (G.neg2 b) = -G.inner2 a b := by
    rw [G.inner2_comm a, G.inner2_neg_left, G.inner2_comm b a]
  have smul_right (a b : G.Omega2) (r : ℝ) :
      G.inner2 a (G.smul2 r b) = r * G.inner2 a b := by
    rw [G.inner2_comm a, G.inner2_smul_left, G.inner2_comm b a]
  simp only [projPlus, projMinus, G.inner2_smul_left, smul_right, G.inner2_add_left,
    add_right, G.inner2_neg_left, neg_right, G.inner2_star2, G.inner2_comm (G.star2 x) x]
  ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 2048 in
lemma bases :
    hodgeStar2Mat * sdBasisMat = sdBasisMat ∧
    hodgeStar2Mat * asdBasisMat = -asdBasisMat ∧
    sdBasisMat.transpose * sdBasisMat = (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
    asdBasisMat.transpose * asdBasisMat = (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
    sdBasisMat.transpose * asdBasisMat = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext i j
     fin_cases i <;> fin_cases j <;>
       norm_num [Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_four, Fin.sum_univ_six, Matrix.one_apply,
         hodgeStar2Mat, sdBasisMat, asdBasisMat] <;>
       (try simp (disch := decide) only [if_pos, if_neg]) <;> norm_num)

noncomputable def crossEntries (ξ : Fin 4 → ℝ) (i j : Fin 3) : ℝ :=
  let a := ξ 0
  let b := ξ 1
  let c := ξ 2
  let d := ξ 3
  match i.val, j.val with
  | 0, 0 => (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) / 2
  | 0, 1 => b * c - a * d
  | 0, 2 => b * d + a * c
  | 1, 0 => b * c + a * d
  | 1, 1 => (a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2) / 2
  | 1, 2 => c * d - a * b
  | 2, 0 => b * d - a * c
  | 2, 1 => c * d + a * b
  | 2, _ => (a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2) / 2
  | _, _ => 0

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 2048 in
lemma cross_apply (ξ : Fin 4 → ℝ) (i j : Fin 3) :
    sigmaPlusMinus ξ i j = crossEntries ξ i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [sigmaPlusMinus, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_four, Fin.sum_univ_six,
      sdBasisMat, asdBasisMat, extSymbolMat, crossEntries] <;> ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 2048 in
lemma scalar_symbol (ξ : Fin 4 → ℝ) :
    sigmaMinusMinus ξ = ((1 / 2 : ℝ) * normSq4 ξ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [sigmaMinusMinus, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_four, Fin.sum_univ_six,
      asdBasisMat, extSymbolMat, Matrix.one_apply, normSq4] <;>
    (try simp (disch := decide) only [if_pos, if_neg]) <;> ring

set_option maxRecDepth 2048 in
lemma cross_symbols (ξ : Fin 4 → ℝ) :
    (sigmaPlusMinus ξ).transpose * sigmaPlusMinus ξ =
      ((1 / 4 : ℝ) * (normSq4 ξ) ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
    sigmaPlusMinus ξ * (sigmaPlusMinus ξ).transpose =
      ((1 / 4 : ℝ) * (normSq4 ξ) ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  constructor <;>
    (ext i j
     fin_cases i <;> fin_cases j <;>
       norm_num [Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_four, Fin.sum_univ_six, cross_apply, crossEntries,
         Matrix.one_apply, normSq4] <;>
    (try simp (disch := decide) only [if_pos, if_neg]) <;> ring)

lemma no_fixed_symbol :
    ¬ ∃ L : Matrix (Fin 3) (Fin 3) ℝ, ∀ ξ : Fin 4 → ℝ,
      sigmaPlusMinus ξ = normSq4 ξ • L := by
  rintro ⟨L, h⟩
  have h₀ := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 0) (h (fun i => if i = 0 then 1 else 0))
  have h₂ := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 0) (h (fun i => if i = 2 then 1 else 0))
  norm_num [cross_apply, crossEntries, normSq4] at h₀ h₂
  simp (disch := decide) only [if_pos, if_neg] at h₀ h₂
  norm_num at h₀ h₂
  linarith

end OMA.P_mo_435953

open OMA.P_mo_435953

theorem OMA.solution : type_of% @OMA.S_mo_435953.main := by
  refine ⟨?_, bases, fun ξ => ⟨scalar_symbol ξ, cross_symbols ξ⟩, no_fixed_symbol⟩
  intro G ψ h
  refine ⟨star_identity G ψ h, ?_, ?_, ?_⟩
  · rw [star_identity G ψ h]
    rfl
  · rw [star_identity G ψ h, G.neg2_neg2]
    rfl
  · rw [star_identity G ψ h]
    exact energy G _
