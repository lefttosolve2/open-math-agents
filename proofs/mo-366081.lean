import OMAStatements.S_mo_366081
import Mathlib

-- Credit: @Oceanswave
/-! Direct proof of `mo-366081`: `legendre n` has degree at most `n` (being the composition of the
degree-`n` shifted Legendre polynomial with a linear polynomial), so its `m`-th derivative vanishes
whenever `n < m`; hence `ferrers m n` is identically zero and its integral vanishes. -/

open OMA.S_mo_366081 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_366081.main := by
  intro m n hnm
  have hlin : ((1 - (X : ℝ[X])) * C (1 / 2 : ℝ)).natDegree ≤ 1 := by
    calc ((1 - (X : ℝ[X])) * C (1 / 2 : ℝ)).natDegree
        ≤ (1 - (X : ℝ[X])).natDegree + (C (1 / 2 : ℝ)).natDegree := natDegree_mul_le
      _ ≤ max (1 : ℝ[X]).natDegree (X : ℝ[X]).natDegree + (C (1 / 2 : ℝ)).natDegree :=
        Nat.add_le_add_right (natDegree_sub_le 1 X) _
      _ = 1 := by rw [natDegree_one, natDegree_X, natDegree_C]; norm_num
  have hdeg : (legendre n).natDegree ≤ n := by
    unfold legendre
    calc (((shiftedLegendre n).map (Int.castRingHom ℝ)).comp ((1 - X) * C (1 / 2))).natDegree
        ≤ ((shiftedLegendre n).map (Int.castRingHom ℝ)).natDegree *
            ((1 - (X : ℝ[X])) * C (1 / 2 : ℝ)).natDegree := natDegree_comp_le
      _ ≤ (shiftedLegendre n).natDegree * 1 :=
        Nat.mul_le_mul natDegree_map_le hlin
      _ = n := by rw [natDegree_shiftedLegendre, mul_one]
  have hderiv : (derivative^[m]) (legendre n) = 0 :=
    iterate_derivative_eq_zero (lt_of_le_of_lt hdeg hnm)
  have hferr : ∀ x : ℝ, ferrers m n x = 0 := fun x => by
    rw [ferrers, hderiv, eval_zero, mul_zero]
  have hsq : ∀ θ : ℝ, (ferrers m n (Real.cos θ)) ^ 2 = 0 := fun θ => by
    rw [hferr, zero_pow (by norm_num)]
  simp_rw [hsq]
  exact intervalIntegral.integral_zero
