import OMAStatements.S_mo_435953
import Mathlib
-- Credit: @pankajarm

namespace OMA.X175w4A

open OMA.S_mo_435953

theorem inner2_add_right (G : FourDimGaugeComplex) (α β γ : G.Omega2) :
    G.inner2 γ (G.add2 α β) = G.inner2 γ α + G.inner2 γ β := by
  rw [G.inner2_comm, G.inner2_add_left, G.inner2_comm α, G.inner2_comm β]

theorem inner2_smul_right (G : FourDimGaugeComplex) (c : ℝ) (α β : G.Omega2) :
    G.inner2 β (G.smul2 c α) = c * G.inner2 β α := by
  rw [G.inner2_comm, G.inner2_smul_left, G.inner2_comm]

theorem inner2_neg_right (G : FourDimGaugeComplex) (α β : G.Omega2) :
    G.inner2 β (G.neg2 α) = -G.inner2 β α := by
  rw [G.inner2_comm, G.inner2_neg_left, G.inner2_comm]

theorem part1 (G : FourDimGaugeComplex) (Ψ : G.Omega2) (h : G.star2 Ψ = G.neg2 Ψ) :
      dStar3 G (G.d2 Ψ) = G.neg2 (G.star2 (G.d1 (dStar2 G Ψ))) ∧
      projMinus G (G.d1 (dStar2 G Ψ)) =
        G.smul2 (1 / 2 : ℝ) (G.add2 (G.d1 (dStar2 G Ψ)) (dStar3 G (G.d2 Ψ))) ∧
      projPlus G (G.d1 (dStar2 G Ψ)) =
        G.smul2 (1 / 2 : ℝ) (G.add2 (G.d1 (dStar2 G Ψ)) (G.neg2 (dStar3 G (G.d2 Ψ)))) ∧
      G.inner2 (projPlus G (G.d1 (dStar2 G Ψ))) (projPlus G (G.d1 (dStar2 G Ψ))) -
        G.inner2 (projMinus G (G.d1 (dStar2 G Ψ))) (projMinus G (G.d1 (dStar2 G Ψ))) =
        -G.inner2 (G.d1 (dStar2 G Ψ)) (dStar3 G (G.d2 Ψ)) := by
  have hd : dStar2 G Ψ = G.star3 (G.d2 Ψ) := by
    unfold dStar2
    rw [h, G.d2_neg, G.star3_neg, G.neg1_neg1]
  have h1 : dStar3 G (G.d2 Ψ) = G.neg2 (G.star2 (G.d1 (dStar2 G Ψ))) := by
    unfold dStar3; rw [hd]
  refine ⟨h1, ?_, ?_, ?_⟩
  · rw [h1]; rfl
  · rw [h1, G.neg2_neg2]; rfl
  · rw [h1]
    generalize G.d1 (dStar2 G Ψ) = X
    unfold projPlus projMinus
    simp only [G.inner2_smul_left, inner2_smul_right, G.inner2_add_left, inner2_add_right,
      G.inner2_neg_left, inner2_neg_right, G.inner2_star2]
    rw [G.inner2_comm (G.star2 X) X]
    ring

theorem E_eq (ξ : Fin 4 → ℝ) : extSymbolMat ξ = !![(-ξ 1), (ξ 0), 0, 0; (-ξ 2), 0, (ξ 0), 0; (-ξ 3), 0, 0, (ξ 0); 0, (-ξ 2), (ξ 1), 0; 0, (-ξ 3), 0, (ξ 1); 0, 0, (-ξ 3), (ξ 2)] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem A_eq : asdBasisMat = !![(1), 0, 0; 0, (1), 0; 0, 0, (1); 0, 0, (-1); 0, (1), 0; (-1), 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem B_eq : sdBasisMat = !![(1), 0, 0; 0, (1), 0; 0, 0, (1); 0, 0, (1); 0, (-1), 0; (1), 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem H_eq : hodgeStar2Mat = (!![0, 0, 0, 0, 0, 1; 0, 0, 0, 0, -1, 0; 0, 0, 0, 1, 0, 0; 0, 0, 1, 0, 0, 0; 0, -1, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0] : Matrix (Fin 6) (Fin 6) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

set_option maxHeartbeats 2000000 in
theorem part2 :
    hodgeStar2Mat * sdBasisMat = sdBasisMat ∧
      hodgeStar2Mat * asdBasisMat = -asdBasisMat ∧
      sdBasisMat.transpose * sdBasisMat = (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
      asdBasisMat.transpose * asdBasisMat = (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
      sdBasisMat.transpose * asdBasisMat = 0 := by
  rw [H_eq, A_eq, B_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num

set_option maxHeartbeats 2000000 in
theorem G_eq (ξ : Fin 4 → ℝ) : extSymbolMat ξ * (extSymbolMat ξ).transpose = !![(ξ 0^2 + ξ 1^2), (ξ 1*ξ 2), (ξ 1*ξ 3), (-ξ 0*ξ 2), (-ξ 0*ξ 3), 0; (ξ 1*ξ 2), (ξ 0^2 + ξ 2^2), (ξ 2*ξ 3), (ξ 0*ξ 1), 0, (-ξ 0*ξ 3); (ξ 1*ξ 3), (ξ 2*ξ 3), (ξ 0^2 + ξ 3^2), 0, (ξ 0*ξ 1), (ξ 0*ξ 2); (-ξ 0*ξ 2), (ξ 0*ξ 1), 0, (ξ 1^2 + ξ 2^2), (ξ 2*ξ 3), (-ξ 1*ξ 3); (-ξ 0*ξ 3), 0, (ξ 0*ξ 1), (ξ 2*ξ 3), (ξ 1^2 + ξ 3^2), (ξ 1*ξ 2); 0, (-ξ 0*ξ 3), (ξ 0*ξ 2), (-ξ 1*ξ 3), (ξ 1*ξ 2), (ξ 2^2 + ξ 3^2)] := by
  rw [E_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 2000000 in
theorem AtG_eq (ξ : Fin 4 → ℝ) : asdBasisMat.transpose * (extSymbolMat ξ * (extSymbolMat ξ).transpose) = !![(ξ 0^2 + ξ 1^2), (ξ 0*ξ 3 + ξ 1*ξ 2), (-ξ 0*ξ 2 + ξ 1*ξ 3), (-ξ 0*ξ 2 + ξ 1*ξ 3), (-ξ 0*ξ 3 - ξ 1*ξ 2), (-ξ 2^2 - ξ 3^2); (-ξ 0*ξ 3 + ξ 1*ξ 2), (ξ 0^2 + ξ 2^2), (ξ 0*ξ 1 + ξ 2*ξ 3), (ξ 0*ξ 1 + ξ 2*ξ 3), (ξ 1^2 + ξ 3^2), (-ξ 0*ξ 3 + ξ 1*ξ 2); (ξ 0*ξ 2 + ξ 1*ξ 3), (-ξ 0*ξ 1 + ξ 2*ξ 3), (ξ 0^2 + ξ 3^2), (-ξ 1^2 - ξ 2^2), (ξ 0*ξ 1 - ξ 2*ξ 3), (ξ 0*ξ 2 + ξ 1*ξ 3)] := by
  rw [G_eq, A_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 2000000 in
theorem BtG_eq (ξ : Fin 4 → ℝ) : sdBasisMat.transpose * (extSymbolMat ξ * (extSymbolMat ξ).transpose) = !![(ξ 0^2 + ξ 1^2), (-ξ 0*ξ 3 + ξ 1*ξ 2), (ξ 0*ξ 2 + ξ 1*ξ 3), (-ξ 0*ξ 2 - ξ 1*ξ 3), (-ξ 0*ξ 3 + ξ 1*ξ 2), (ξ 2^2 + ξ 3^2); (ξ 0*ξ 3 + ξ 1*ξ 2), (ξ 0^2 + ξ 2^2), (-ξ 0*ξ 1 + ξ 2*ξ 3), (ξ 0*ξ 1 - ξ 2*ξ 3), (-ξ 1^2 - ξ 3^2), (-ξ 0*ξ 3 - ξ 1*ξ 2); (-ξ 0*ξ 2 + ξ 1*ξ 3), (ξ 0*ξ 1 + ξ 2*ξ 3), (ξ 0^2 + ξ 3^2), (ξ 1^2 + ξ 2^2), (ξ 0*ξ 1 + ξ 2*ξ 3), (ξ 0*ξ 2 - ξ 1*ξ 3)] := by
  rw [G_eq, B_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 2000000 in
theorem AtGA_eq (ξ : Fin 4 → ℝ) : asdBasisMat.transpose * (extSymbolMat ξ * (extSymbolMat ξ).transpose) * asdBasisMat = !![(ξ 0^2 + ξ 1^2 + ξ 2^2 + ξ 3^2), 0, 0; 0, (ξ 0^2 + ξ 1^2 + ξ 2^2 + ξ 3^2), 0; 0, 0, (ξ 0^2 + ξ 1^2 + ξ 2^2 + ξ 3^2)] := by
  rw [AtG_eq, A_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 2000000 in
theorem BtGA_eq (ξ : Fin 4 → ℝ) : sdBasisMat.transpose * (extSymbolMat ξ * (extSymbolMat ξ).transpose) * asdBasisMat = !![(ξ 0^2 + ξ 1^2 - ξ 2^2 - ξ 3^2), (-2*ξ 0*ξ 3 + 2*ξ 1*ξ 2), (2*ξ 0*ξ 2 + 2*ξ 1*ξ 3); (2*ξ 0*ξ 3 + 2*ξ 1*ξ 2), (ξ 0^2 - ξ 1^2 + ξ 2^2 - ξ 3^2), (-2*ξ 0*ξ 1 + 2*ξ 2*ξ 3); (-2*ξ 0*ξ 2 + 2*ξ 1*ξ 3), (2*ξ 0*ξ 1 + 2*ξ 2*ξ 3), (ξ 0^2 - ξ 1^2 - ξ 2^2 + ξ 3^2)] := by
  rw [BtG_eq, A_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 2000000 in
theorem part3 (ξ : Fin 4 → ℝ) :
      sigmaMinusMinus ξ = ((1 / 2 : ℝ) * normSq4 ξ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
      (sigmaPlusMinus ξ).transpose * sigmaPlusMinus ξ =
        ((1 / 4 : ℝ) * (normSq4 ξ) ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
      sigmaPlusMinus ξ * (sigmaPlusMinus ξ).transpose =
        ((1 / 4 : ℝ) * (normSq4 ξ) ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  unfold sigmaMinusMinus sigmaPlusMinus
  rw [AtGA_eq, BtGA_eq]
  refine ⟨?_, ?_, ?_⟩ <;>
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ, normSq4] <;> ring

theorem part4 : ¬ ∃ L : Matrix (Fin 3) (Fin 3) ℝ, ∀ ξ : Fin 4 → ℝ,
      sigmaPlusMinus ξ = normSq4 ξ • L := by
  rintro ⟨L, hL⟩
  have h0 := congrFun (congrFun (hL ![1, 0, 0, 0]) 1) 1
  have h1 := congrFun (congrFun (hL ![0, 1, 0, 0]) 1) 1
  unfold sigmaPlusMinus at h0 h1
  rw [BtGA_eq] at h0 h1
  simp [normSq4] at h0 h1
  linarith

end OMA.X175w4A

theorem OMA.solution : type_of% @OMA.S_mo_435953.main :=
  ⟨OMA.X175w4A.part1, OMA.X175w4A.part2, OMA.X175w4A.part3, OMA.X175w4A.part4⟩
