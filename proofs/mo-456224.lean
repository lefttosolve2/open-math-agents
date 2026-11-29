import OMAStatements.S_mo_456224
import Mathlib

open OMA.S_mo_456224

theorem OMA.solution : type_of% @OMA.S_mo_456224.main := by
  intro m n A b v hA
  let G := A * A.transpose
  have hr : G.rank = m := (Matrix.rank_self_mul_transpose A).trans hA
  have htop : LinearMap.range G.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    simpa [Matrix.rank, Module.finrank_pi_fintype] using hr
  have hdet := (Matrix.isUnit_iff_isUnit_det G).mp
    (Matrix.mulVec_surjective_iff_isUnit.mp (LinearMap.range_eq_top.mp htop))
  let u := G⁻¹.mulVec (b - A.mulVec v)
  let d := A.transpose.mulVec u
  have hd : A.mulVec d = b - A.mulVec v := by
    change A.mulVec (A.transpose.mulVec (G⁻¹.mulVec (b - A.mulVec v))) = _
    rw [Matrix.mulVec_mulVec]
    change G.mulVec (G⁻¹.mulVec _) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G hdet, Matrix.one_mulVec]
  have hx : A.mulVec (v + d) = b := by rw [Matrix.mulVec_add, hd]; abel
  refine ⟨hx, ?_⟩
  intro y hy
  let e := y - (v + d)
  have he : A.mulVec e = 0 := by simp [e, Matrix.mulVec_sub, hy, hx]
  have hed : dotProduct e d = 0 := by
    change dotProduct e (A.transpose.mulVec u) = 0
    rw [Matrix.dotProduct_transpose_mulVec, he, dotProduct_zero]
  have hde : dotProduct d e = 0 := (dotProduct_comm d e).trans hed
  have hpos : 0 ≤ dotProduct e e :=
    Finset.sum_nonneg (fun i _ => mul_self_nonneg (e i))
  have heq : y - v = e + d := by dsimp [e]; abel
  change dotProduct ((v + d) - v) ((v + d) - v) ≤ dotProduct (y - v) (y - v)
  simp only [add_sub_cancel_left, heq, add_dotProduct, dotProduct_add, hed, hde,
    add_zero, zero_add]
  linarith
