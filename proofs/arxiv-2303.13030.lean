import OMAStatements.S_arxiv_2303_13030
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_13030.main := by
  intro m n G H _ _ f q q' x Y Λ Λ' R hq hqinj hx hY hfx
  ext i j
  have h1 : f (x i * x j) = f (q ^ (Λ i j) * (x j * x i)) := congrArg f (hx i j)
  rw [map_mul, map_mul, map_zpow, map_mul, hq, hfx i, hfx j] at h1
  have h2 := hY (fun k => R k i) (fun k => R k j)
  have h3 : q' ^ ((fun k => R k i) ⬝ᵥ (Λ' *ᵥ fun k => R k j)) *
      (Y (fun k => R k j) * Y (fun k => R k i)) =
      q' ^ (Λ i j) * (Y (fun k => R k j) * Y (fun k => R k i)) :=
    h2.symm.trans h1
  have h4 : q' ^ ((fun k => R k i) ⬝ᵥ (Λ' *ᵥ fun k => R k j)) = q' ^ (Λ i j) :=
    mul_right_cancel h3
  have h5 : (fun k => R k i) ⬝ᵥ (Λ' *ᵥ fun k => R k j) = Λ i j := hqinj h4
  have hmat : (Rᵀ * Λ' * R) i j = (fun k => R k i) ⬝ᵥ (Λ' *ᵥ fun k => R k j) := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp only [Matrix.transpose_apply, dotProduct, Matrix.mulVec]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_apply]
  rw [hmat, h5]
