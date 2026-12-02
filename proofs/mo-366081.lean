import OMAStatements.S_mo_366081
import Mathlib

open OMA.S_mo_366081 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_366081.main := by
  intro m n hnm
  have hdeg : (legendre n).natDegree ≤ n := by
    unfold legendre
    refine natDegree_comp_le.trans ?_
    have h1 : ((shiftedLegendre n).map (Int.castRingHom ℝ)).natDegree ≤ n := by
      refine natDegree_map_le.trans ?_
      rw [natDegree_shiftedLegendre]
    have h2 : ((1 - X) * C (1 / 2) : ℝ[X]).natDegree ≤ 1 := by
      refine (natDegree_mul_C_le _ _).trans ?_
      refine (natDegree_sub_le _ _).trans ?_
      simp
    calc ((shiftedLegendre n).map (Int.castRingHom ℝ)).natDegree
          * ((1 - X) * C (1 / 2) : ℝ[X]).natDegree ≤ n * 1 := Nat.mul_le_mul h1 h2
      _ = n := mul_one n
  have hzero : (derivative^[m]) (legendre n) = 0 :=
    iterate_derivative_eq_zero (lt_of_le_of_lt hdeg hnm)
  have hf : ∀ x : ℝ, ferrers m n x = 0 := by
    intro x
    unfold ferrers
    rw [hzero]
    simp
  simp [hf]
