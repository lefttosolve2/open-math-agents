import OMAStatements.S_mo_58275
import Mathlib

open OMA.S_mo_58275

-- Two states, P = [[1/2,1/2],[1/4,3/4]], f = (2,-1), lam = 1/4: from state 0 the variance drops from 9/4 at t=1 to 135/64 at t=2.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_58275.main) := fun h => by
  have p : ∀ i j, 0 < (!![(2:ℝ)⁻¹, 2⁻¹; 4⁻¹, 3/4] ^ 1) i j := by norm_num [Fin.forall_fin_two]
  have := h 2 _ (by norm_num [rowStochastic, Fin.forall_fin_two]) (fun i j => ⟨1, one_pos, p i j⟩)
    (fun i d hd => Nat.dvd_one.1 (hd 1 one_pos (p i i))) ![2, -1] 4⁻¹ (ne_of_apply_ne (· 0) (by simp))
    (by norm_num [Fin.forall_fin_two]) 0 one_le_two
  norm_num [variance, sq, Matrix.mul_apply] at this
