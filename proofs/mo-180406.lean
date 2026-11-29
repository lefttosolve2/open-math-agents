import OMAStatements.S_mo_180406
import Mathlib

open OMA.S_mo_180406
open Matrix
open scoped Matrix.Norms.Frobenius

theorem OMA.solution : type_of% @OMA.S_mo_180406.main := by
  intro n k S hn _ hrank _ R
  have hM_rank : (S * S.transpose).rank = n := by
    rw [Matrix.rank_self_mul_transpose, hrank]
  have hrange : LinearMap.range (S * S.transpose).mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    simpa [Matrix.rank, Module.finrank_fin_fun] using hM_rank
  have hsurj : Function.Surjective (S * S.transpose).mulVecLin :=
    LinearMap.range_eq_top.mp hrange
  have hinj : Function.Injective (S * S.transpose).mulVecLin :=
    LinearMap.injective_iff_surjective.mpr hsurj
  let e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    LinearEquiv.ofBijective (S * S.transpose).mulVecLin ⟨hinj, hsurj⟩
  let B : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j => e.symm (fun t => if t = j then 1 else 0) i
  have hright : (S * S.transpose) * B = 1 := by
    ext i j
    have he :
        ((S * S.transpose) *ᵥ e.symm (fun t => if t = j then 1 else 0)) i =
          if i = j then 1 else 0 := by
      change (e (e.symm (fun t => if t = j then 1 else 0))) i = _
      rw [e.apply_symm_apply]
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, B, Matrix.one_apply] using he
  have hdet : IsUnit (S * S.transpose).det :=
    Matrix.isUnit_det_of_right_inverse hright
  have hSR : S * R = 1 := by
    dsimp [R]
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet]
  have hR_ne : R ≠ 0 := by
    intro hR0
    have h10 : (1 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
      simpa [hR0] using hSR.symm
    have hEntry := congr_fun (congr_fun h10 ⟨0, hn⟩) ⟨0, hn⟩
    simp at hEntry
  have hR_pos : 0 < ‖R‖ := norm_pos_iff.mpr hR_ne
  refine ⟨inv_pos.mpr hR_pos, fun m A _ _ => ⟨?_, ?_⟩⟩
  · have hmul : ‖A‖ ≤ ‖A * S‖ * ‖R‖ := by
      calc
        ‖A‖ = ‖A * (S * R)‖ := by rw [hSR, Matrix.mul_one]
        _ = ‖(A * S) * R‖ := by rw [Matrix.mul_assoc]
        _ ≤ ‖A * S‖ * ‖R‖ := Matrix.frobenius_norm_mul (A * S) R
    rw [inv_mul_le_iff₀ hR_pos, mul_comm]
    exact hmul
  · exact (Matrix.frobenius_norm_mul A S).trans_eq (mul_comm _ _)
