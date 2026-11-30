import OMAStatements.S_mo_456224
import Mathlib

open OMA.S_mo_456224 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_456224.main := by
  intro m n A b v hA
  let G := A * A.transpose
  have hG : G.det ≠ 0 := fun hd => by
    obtain ⟨w, hw0, hw⟩ := exists_mulVec_eq_zero_iff.2 hd
    have hrk : G.rank = m := by dsimp [G]; rw [rank_self_mul_transpose, hA]
    have h1 := LinearMap.finrank_range_add_finrank_ker G.mulVecLin
    have h2 : Module.finrank ℚ (LinearMap.ker G.mulVecLin) ≠ 0 := fun h0 =>
      hw0 ((Submodule.mem_bot ℚ).1 (Submodule.finrank_eq_zero.1 h0 ▸ hw))
    unfold Matrix.rank at hrk; rw [hrk, Module.finrank_fin_fun] at h1; omega
  let z := A.transpose.mulVec (G⁻¹.mulVec (b - A.mulVec v))
  have hc : corrected A b v = v + z := rfl
  have h1 : A.mulVec (corrected A b v) = b := by
    rw [hc, mulVec_add, mulVec_mulVec, mulVec_mulVec, show A * A.transpose = G from rfl,
      mul_nonsing_inv G (isUnit_iff_ne_zero.2 hG), one_mulVec]; abel
  refine ⟨h1, fun y hy => ?_⟩
  have ho : dotProduct (y - corrected A b v) z = 0 := by
    rw [dotProduct_mulVec, vecMul_transpose, mulVec_sub, hy, h1, sub_self, zero_dotProduct]
  unfold sqdist
  rw [show y - v = (y - corrected A b v) + z by rw [hc]; abel, show corrected A b v - v = z by rw [hc]; abel,
    add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm z (y - corrected A b v), ho]
  linarith [show 0 ≤ dotProduct (y - corrected A b v) (y - corrected A b v) from Finset.sum_nonneg fun _ _ => mul_self_nonneg _]
