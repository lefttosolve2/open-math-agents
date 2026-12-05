import OMAStatements.S_mo_492609
import Mathlib.Tactic.LinearCombination

open PowerSeries OMA.S_mo_492609

private noncomputable def s (i : ℕ) : ℚ⟦X⟧ := mk fun k => (row i k : ℚ)
private noncomputable def cr (i : ℕ) : ℚ⟦X⟧ := mk fun k => (carry (row i) k : ℚ)

private lemma fp (i : ℕ) :
    (1 - 2 * X) * (X * s (i + 1) + (row i 0 : ℚ⟦X⟧)) = (1 - X) * derivative ℚ (X * s i) := by
  have hA : cr i = derivative ℚ (X * s i) + X * cr i + X * cr i := by
    ext n; rcases n with _ | m
    · rw [map_add, map_add, coeff_derivative, coeff_succ_X_mul, coeff_zero_X_mul]; simp [cr, s, carry]
    · rw [map_add, map_add, coeff_derivative]; simp only [coeff_succ_X_mul, cr, s, coeff_mk, carry]; push_cast; ring
  have hB : X * s (i + 1) = derivative ℚ (X * s i) - C (row i 0 : ℚ) + X * cr i := by
    ext n; rcases n with _ | m
    · rw [map_add, map_sub, coeff_derivative, coeff_succ_X_mul, coeff_zero_X_mul, coeff_zero_X_mul, coeff_C]
      simp [s]
    · rw [map_add, map_sub, coeff_derivative, coeff_C, if_neg (by omega)]
      simp only [coeff_succ_X_mul, s, cr, coeff_mk, row]; push_cast; ring
  rw [map_natCast] at hB
  linear_combination (1 - 2 * X) * hB + X * hA

theorem OMA.solution : type_of% @OMA.S_mo_492609.main := fun A hA0 hode => by
  have hA : HasSubst A := HasSubst.of_constantCoeff_zero' hA0
  have hne : (1 - 2 * A : ℚ⟦X⟧) ≠ 0 := fun h => by have := congrArg constantCoeff h; simp [hA0] at this
  have key : ∀ i, derivative ℚ ((X * s i).subst A : ℚ⟦X⟧) = ((X * s (i + 1)).subst A : ℚ⟦X⟧) + (row i 0 : ℚ⟦X⟧) := by
    intro i; have hP := fp i
    generalize hg : X * s (i + 1) = g at hP; generalize hh : derivative ℚ (X * s i) = h at hP
    have hP2 := congrArg (substAlgHom (R := ℚ) hA) hP
    simp only [map_mul, map_sub, map_add, map_one, map_natCast, map_ofNat, substAlgHom_X, coe_substAlgHom] at hP2
    apply mul_left_cancel₀ hne; rw [derivative_subst hA, hh]; linear_combination (h.subst A : ℚ⟦X⟧) * hode - hP2
  have hD : ∀ i, derivative ℚ ((X * s i).subst A : ℚ⟦X⟧) = (derivative ℚ)^[i + 1] A := fun i => by
    induction i with
    | zero => rw [show s 0 = 1 by ext k; simp [s, row, coeff_one], mul_one, subst_X hA]; rfl
    | succ k ih =>
      have e : ((X * s (k + 1)).subst A : ℚ⟦X⟧) = derivative ℚ ((X * s k).subst A : ℚ⟦X⟧) - (row k 0 : ℚ⟦X⟧) := by
        rw [key k]; ring
      rw [e, map_sub, Derivation.map_natCast, sub_zero, ih, ← Function.iterate_succ_apply' (derivative ℚ)]
  intro i
  have h0 : constantCoeff ((X * s (i + 1)).subst A : ℚ⟦X⟧) = 0 := constantCoeff_subst_eq_zero hA0 _ (by simp)
  have h1 := congrArg constantCoeff (key i)
  rw [map_add, h0, map_natCast, zero_add, hD i, constantCoeff_iterate_derivative] at h1
  rw [← h1]
