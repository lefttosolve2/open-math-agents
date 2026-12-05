import OMAStatements.S_arxiv_2303_13030
import Mathlib

/-!
Apply `f` to the commutation relation of `x i` and `x j`. The images are `Y` of the columns of
`R`, which commute up to `q'` to the power given by `Λ'`. Cancelling the common factor and using
that `a ↦ q' ^ a` is injective gives `Λ i j = (column i of R) ⬝ᵥ Λ' *ᵥ (column j of R)`, which is
the `(i, j)` entry of `Rᵀ * Λ' * R`.
-/

open Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_2303_13030.main := by
  intro m n G H _ _ f q q' x Y Λ Λ' R hq hinj hx hY hf
  ext i j
  have h1 := congrArg f (hx i j)
  rw [map_mul, map_mul, map_zpow, map_mul, hq, hf i, hf j,
    hY (fun k => R k i) (fun k => R k j)] at h1
  have h2 := mul_right_cancel h1
  have h3 : (fun k => R k i) ⬝ᵥ (Λ' *ᵥ fun k => R k j) = Λ i j := hinj h2
  rw [← h3]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring
