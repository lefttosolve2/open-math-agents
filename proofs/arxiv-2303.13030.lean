import OMAStatements.S_arxiv_2303_13030
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_13030.main := by
  intro m n G H _ _ f q q' x Y Λ Λ' R hq hinj hx hY hf
  ext i j
  have e := congrArg f (hx i j)
  rw [map_mul, map_mul, map_mul, map_zpow, hq, hf i, hf j] at e
  have e2 := hY (fun k => R k i) (fun k => R k j)
  have e3 : q' ^ (dotProduct (fun k => R k i) (Matrix.mulVec Λ' (fun k => R k j)))
      = q' ^ (Λ i j) := mul_right_cancel (e2.symm.trans e)
  have e4 : dotProduct (fun k => R k i) (Matrix.mulVec Λ' (fun k => R k j)) = Λ i j :=
    hinj e3
  refine Eq.trans ?_ e4
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring
