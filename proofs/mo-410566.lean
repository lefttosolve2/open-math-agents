import OMAStatements.S_mo_410566
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_410566.main := by
  intro m A11 a12 a21 α hA hdet v1
  let _ : Invertible A11 := Matrix.invertibleOfIsUnitDet A11 (isUnit_iff_ne_zero.mpr hA)
  have hmv : (OMA.S_mo_410566.blockA A11 a12 a21 α).mulVec (Sum.elim v1 (fun _ => 1)) =
      Sum.elim (A11.mulVec v1 + a12) (fun _ => a21 ⬝ᵥ v1 + α) := by
    funext k
    rcases k with k | k
    · simp [OMA.S_mo_410566.blockA, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Matrix.fromBlocks]
    · simp [OMA.S_mo_410566.blockA, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Matrix.fromBlocks]
  rw [hmv]
  constructor
  · intro h
    funext k
    have := congrFun h (Sum.inl k)
    simpa using this
  · intro h
    funext k
    rcases k with k | k
    · simpa using congrFun h k
    · simp only [Sum.elim_inr, Pi.zero_apply]
      have hv : v1 = -(Matrix.mulVec (⅟A11) a12) := by
        have : A11.mulVec v1 = -a12 := eq_neg_of_add_eq_zero_left h
        have e : v1 = Matrix.mulVec (⅟A11) (A11.mulVec v1) := by
          rw [Matrix.mulVec_mulVec, invOf_mul_self, Matrix.one_mulVec]
        rw [e, this, Matrix.mulVec_neg]
      unfold OMA.S_mo_410566.blockA at hdet
      rw [Matrix.det_fromBlocks₁₁, Matrix.det_unique (n := Unit)] at hdet
      have h2 := (mul_eq_zero.mp hdet).resolve_left hA
      rw [hv]
      rw [← h2]
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul,
        mul_assoc]
      rw [Finset.sum_comm]
      ring
