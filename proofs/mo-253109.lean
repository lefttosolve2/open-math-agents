import OMAStatements.S_mo_253109
import Mathlib

-- Problem: mo-253109
-- Upstream: https://mathoverflow.net/questions/253109
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_253109
open OMA.S_mo_253109 Matrix

variable {r : ℕ} (P : Matrix (Fin r) (Fin r) ℤ) (y x : Fin r → ℤ)

lemma pair : matPairing P y x = y ⬝ᵥ P *ᵥ x := by
  simp [matPairing, dotProduct, mulVec, Finset.mul_sum, mul_assoc]

lemma perfect : IsPerfectPairing P ↔ P.det = 1 ∨ P.det = -1 := by
  let e := dotProductEquiv ℤ (Fin r)
  have he : IsPerfectPairing P ↔ Function.Bijective (e ∘ Pᵀ.mulVec) := by
    unfold IsPerfectPairing
    apply iff_of_eq
    congr 1
    funext v
    apply LinearMap.ext
    intro w
    change matPairing P v w = (Pᵀ *ᵥ v) ⬝ᵥ w
    rw [pair, mulVec_transpose, dotProduct_mulVec]
  rw [he, ← Int.isUnit_iff, ← det_transpose P, ← isUnit_iff_isUnit_det]
  constructor
  · intro h
    apply mulVec_surjective_iff_isUnit.mp
    intro v
    obtain ⟨w, hw⟩ := h.surjective (e v)
    exact ⟨w, e.injective hw⟩
  · intro h
    exact e.bijective.comp ⟨mulVec_injective_of_isUnit h, mulVec_surjective_iff_isUnit.mpr h⟩

lemma tailA (n : ℕ) :
    (cartanAn (n+1)).submatrix Fin.succ (Fin.succAbove 0) = cartanAn n := by
  ext i j
  simp [cartanAn]

lemma minorA (n : ℕ) :
    ((cartanAn (n+2)).submatrix Fin.succ (Fin.succAbove (Fin.succ 0))).det =
      -(cartanAn n).det := by
  let B := (cartanAn (n+2)).submatrix Fin.succ (Fin.succAbove (Fin.succ 0))
  have hb : B.submatrix (Fin.succAbove 0) Fin.succ = cartanAn n := by
    ext i j
    simp [B, cartanAn]
  have hz (i : Fin n) : B i.succ 0 = 0 := by
    simp [B, cartanAn]
  change B.det = _
  rw [det_succ_column_zero, Fin.sum_univ_succ, hb]
  have h : B 0 0 = -1 := by simp [B, cartanAn]
  simp [h, hz]

lemma detA (n : ℕ) : (cartanAn n).det = (n : ℤ) + 1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => norm_num [det_unique, cartanAn]
  | more n h k =>
    have hz (i : Fin n) : cartanAn (n+2) 0 i.succ.succ = 0 := by
      simp [cartanAn]
    rw [det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ, tailA, minorA, h, k]
    have h0 : cartanAn (n+2) 0 0 = 2 := by simp [cartanAn]
    have h1 : cartanAn (n+2) 0 (Fin.succ 0) = -1 := by simp [cartanAn]
    rw [h1]
    simp [hz, h0]
    ring

lemma d4 : cartanD4.det = 4 := by
  norm_num [cartanD4, det_succ_row_zero (n := 3), Fin.sum_univ_succ, det_fin_three, Fin.succAbove]
  decide

lemma f4 : cartanF4.det = 1 := by
  norm_num [cartanF4, det_succ_row_zero (n := 3), Fin.sum_univ_succ, det_fin_three, Fin.succAbove]
  decide

lemma leftSub (z : Fin r → ℤ) (c : ℤ) :
    matPairing P (y - c • z) x = matPairing P y x - c * matPairing P z x := by
  simp only [pair, sub_dotProduct, smul_dotProduct, smul_eq_mul]

lemma rightSub (z : Fin r → ℤ) (c : ℤ) :
    matPairing P y (x - c • z) = matPairing P y x - c * matPairing P y z := by
  simp only [pair, dotProduct_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]

end OMA.Aux_mo_253109

open OMA.S_mo_253109 OMA.Aux_mo_253109 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_253109.main := by
  refine ⟨fun _ P => perfect P, ?_, ?_, ?_, ?_⟩
  · intro r A
    have hp : IsPerfectPairing (1 : Matrix (Fin r) (Fin r) ℤ) :=
      (perfect _).mpr (.inl det_one)
    refine ⟨⟨1, hp, OMA.S_mo_253109.stdBasis, fun j i => A i j, ?_⟩,
      ⟨1, hp, fun i j => A i j, OMA.S_mo_253109.stdBasis, ?_⟩, rfl, rfl, rfl, rfl, ?_⟩
    · intro i j
      simp [pair, OMA.S_mo_253109.stdBasis, dotProduct]
    · intro i j
      simp [pair, OMA.S_mo_253109.stdBasis, dotProduct]
    · intro y x
      simp only [pair, one_mulVec, mulVec_transpose, ← dotProduct_mulVec, and_self]
  · intro r A ha D i y x
    refine ⟨?_, ?_, ?_⟩
    · simp only [simpleReflX, rightSub, D.cartan_eq, ha, mul_two,
        sub_add_cancel_left, neg_smul, sub_neg_eq_add, sub_add_cancel]
    · simp only [simpleReflY, leftSub, D.cartan_eq, ha, mul_two,
        sub_add_cancel_left, neg_smul, sub_neg_eq_add, sub_add_cancel]
    · rw [simpleReflY, simpleReflX, leftSub, rightSub, mul_comm]
  · intro n hn
    rw [perfect, detA]
    omega
  · have b : cartanB2.det = 2 := by norm_num [cartanB2, det_fin_two]
    have g : cartanG2.det = 1 := by norm_num [cartanG2, det_fin_two]
    norm_num [perfect, b, d4, g, f4]
