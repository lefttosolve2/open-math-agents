import OMAStatements.S_mo_303848
import Mathlib

namespace OMA.P_mo_303848
open Matrix OMA.S_mo_303848

theorem mirror_sq {K : Type} [Field K] {n : ℕ} (a : Matrix (Fin n) (Fin n) K) (h : IsMirror a) :
    a * a = 1 := by
  obtain ⟨v, hv, rfl⟩ := h
  rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, smul_mul_smul_comm,
    vecMulVec_mul_vecMulVec, hv, one_smul]
  have : (2 : K) • vecMulVec v v + (2 : K) • vecMulVec v v = ((2 : K) * 2) • vecMulVec v v := by
    rw [← add_smul]; norm_num
  rw [← this]; abel

theorem mirror_T {K : Type} [Field K] {n : ℕ} (a : Matrix (Fin n) (Fin n) K) (h : IsMirror a) :
    aᵀ = a := by
  obtain ⟨v, hv, rfl⟩ := h
  rw [transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec]

theorem mirror_det (a : Matrix (Fin 2) (Fin 2) ℝ) (h : IsMirror a) : a.det = -1 := by
  obtain ⟨v, hv, rfl⟩ := h
  simp only [dotProduct, Fin.sum_univ_two] at hv
  rw [det_fin_two]
  simp [vecMulVec_apply]
  nlinarith [hv]

end OMA.P_mo_303848

open Matrix OMA.S_mo_303848 OMA.P_mo_303848 in
theorem OMA.solution : type_of% @OMA.S_mo_303848.main := by
  refine ⟨fun a b c ha hb hc => ?_, fun p _ n => ?_⟩
  · set M := a * b * c with hM
    have hT : Mᵀ * M = 1 := by
      rw [hM, transpose_mul, transpose_mul, mirror_T a ha, mirror_T b hb, mirror_T c hc]
      calc c * (b * a) * (a * b * c) = c * (b * (a * a) * b) * c := by noncomm_ring
        _ = 1 := by rw [mirror_sq a ha, mul_one, mirror_sq b hb, mul_one, mirror_sq c hc]
    have hd : M.det = -1 := by
      rw [hM, det_mul, det_mul, mirror_det a ha, mirror_det b hb, mirror_det c hc]; norm_num
    have e00 := congrFun (congrFun hT 0) 0
    have e01 := congrFun (congrFun hT 0) 1
    have e11 := congrFun (congrFun hT 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e11
    rw [det_fin_two] at hd
    have hsum : (M 0 0 + M 1 1) ^ 2 + (M 0 1 - M 1 0) ^ 2 = 0 := by nlinarith
    have h1 : M 0 0 + M 1 1 = 0 := by nlinarith [sq_nonneg (M 0 0 + M 1 1), sq_nonneg (M 0 1 - M 1 0)]
    have h2 : M 0 1 - M 1 0 = 0 := by nlinarith [sq_nonneg (M 0 0 + M 1 1), sq_nonneg (M 0 1 - M 1 0)]
    have hMM : M * M = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith
    calc a * b * c * a * b * c = M * M := by rw [hM]; noncomm_ring
      _ = 1 := hMM
  · refine ⟨Fintype.card (Matrix (Fin n) (Fin n) (ZMod p))ˣ, Fintype.card_pos, fun a b ha hb => ?_⟩
    have haa := mirror_sq a ha
    have hbb := mirror_sq b hb
    let ua : (Matrix (Fin n) (Fin n) (ZMod p))ˣ := ⟨a, a, haa, haa⟩
    let ub : (Matrix (Fin n) (Fin n) (ZMod p))ˣ := ⟨b, b, hbb, hbb⟩
    have := pow_card_eq_one (G := (Matrix (Fin n) (Fin n) (ZMod p))ˣ) (x := ua * ub)
    have h2 : ((ua * ub) ^ Fintype.card (Matrix (Fin n) (Fin n) (ZMod p))ˣ).val = 1 := by
      rw [this]; rfl
    rw [Units.val_pow_eq_pow_val, Units.val_mul] at h2
    exact h2
