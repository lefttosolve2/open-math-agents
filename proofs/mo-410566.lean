import OMAStatements.S_mo_410566
import Mathlib
open OMA.S_mo_410566
namespace OMAAux_S_mo_410566

theorem main_aux :
    ∀ (m : ℕ) (A11 : Matrix (Fin m) (Fin m) ℝ) (a12 a21 : Fin m → ℝ) (α : ℝ),
      A11.det ≠ 0 → (blockA A11 a12 a21 α).det = 0 →
        ∀ v1 : Fin m → ℝ,
          (blockA A11 a12 a21 α).mulVec (Sum.elim v1 (fun _ => 1)) = 0 ↔
            A11.mulVec v1 + a12 = 0  := by
  intro m A11 a12 a21 α h11 hdet v1
  have expand : (OMA.S_mo_410566.blockA A11 a12 a21 α).mulVec (Sum.elim v1 (fun _ => 1)) =
      Sum.elim (A11.mulVec v1 + a12) (fun _ => dotProduct a21 v1 + α) := by
    unfold OMA.S_mo_410566.blockA
    rw [Matrix.fromBlocks_mulVec]
    congr 1
    · funext i
      simp [Matrix.mulVec, dotProduct, Matrix.replicateCol_apply]
    · funext i
      simp [Matrix.mulVec, dotProduct, Matrix.replicateRow_apply]
  rw [expand]
  constructor
  · intro h
    funext i
    exact congrFun h (Sum.inl i)
  · intro h
    obtain ⟨w, w0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hw' := hw
    unfold OMA.S_mo_410566.blockA at hw'
    rw [Matrix.fromBlocks_mulVec] at hw'
    set x := w ∘ Sum.inl with hx
    set t := w (Sum.inr ()) with ht
    have top : A11.mulVec x + t • a12 = 0 := by
      funext i
      have := congrFun hw' (Sum.inl i)
      simpa [Matrix.mulVec, dotProduct, Matrix.replicateCol_apply, ← ht, mul_comm] using this
    have bot : dotProduct a21 x + α * t = 0 := by
      have := congrFun hw' (Sum.inr ())
      simpa [Matrix.mulVec, dotProduct, Matrix.replicateRow_apply, ← ht] using this
    have inj : Function.Injective A11.mulVec :=
      Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det A11).mpr (isUnit_iff_ne_zero.mpr h11))
    have xv : x = t • v1 := by
      apply inj
      rw [Matrix.mulVec_smul]
      have h1 : A11.mulVec v1 = -a12 := eq_neg_of_add_eq_zero_left h
      rw [h1, smul_neg]
      exact eq_neg_of_add_eq_zero_left top
    have t0 : t ≠ 0 := by
      intro t0
      apply w0
      funext i
      rcases i with i | i
      · have := congrFun xv i
        rw [t0, zero_smul] at this
        exact this
      · exact t0
    have key : t * (dotProduct a21 v1 + α) = 0 := by
      rw [xv, dotProduct_smul, smul_eq_mul] at bot
      linear_combination bot
    have z := (mul_eq_zero.mp key).resolve_left t0
    rw [h, z]
    funext i
    rcases i with i | i <;> rfl
end OMAAux_S_mo_410566

theorem OMA.solution : type_of% @OMA.S_mo_410566.main := by exact @OMAAux_S_mo_410566.main_aux
