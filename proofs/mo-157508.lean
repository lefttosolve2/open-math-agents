import OMAStatements.S_mo_157508
import Mathlib

/-!
Product rule for `exp (-eig * s) * x s i / v i`, then an algebraic identity using
`∑ j, A i j * v j = eig * v i`. The sign claims follow since every off-diagonal mixing
rate is nonnegative and the diagonal term vanishes.
-/

open OMA.S_mo_157508 in
theorem OMA.solution : type_of% @OMA.S_mo_157508.main := by
  intro n A eig v hA _heig hv hAv x t hx
  have hAv' : ∀ i, ∑ j, A i j * v j = eig * v i := by
    intro i
    have := congrFun hAv i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    exact this
  have h1 : ∀ i, HasDerivAt (fun s => scaledProfile eig v x s i)
      (∑ j, mixingRate A v i j * (scaledProfile eig v x t j - scaledProfile eig v x t i)) t := by
    intro i
    have hE : HasDerivAt (fun s => Real.exp (-eig * s)) (Real.exp (-eig * t) * (-eig * 1)) t :=
      ((hasDerivAt_id' t).const_mul (-eig)).exp
    have h := (hE.mul (hx i)).div_const (v i)
    unfold scaledProfile mixingRate
    refine h.congr_deriv ?_
    symm
    simp only [Matrix.mulVec, dotProduct]
    set E := Real.exp (-eig * t)
    have hvi : v i ≠ 0 := (hv i).ne'
    have key : ∀ j, A i j * v j / v i * (E * x t j / v j - E * x t i / v i)
        = E / v i * (A i j * x t j) - E * x t i / v i ^ 2 * (A i j * v j) := by
      intro j
      have hvj : v j ≠ 0 := (hv j).ne'
      linear_combination (E / v i * A i j * x t j) * mul_inv_cancel₀ hvj
    rw [Finset.sum_congr rfl (fun j _ => key j), Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hAv' i]
    linear_combination (-(E * eig * x t i / v i)) * mul_inv_cancel₀ hvi
  refine ⟨h1, ?_, ?_⟩
  · intro i h
    rw [(h1 i).deriv]
    apply Finset.sum_nonpos
    intro j _
    by_cases hij : i = j
    · subst hij
      rw [sub_self, mul_zero]
    · exact mul_nonpos_of_nonneg_of_nonpos
        (div_nonneg (mul_nonneg (hA i j hij) (hv j).le) (hv i).le) (sub_nonpos.mpr (h j))
  · intro i h
    rw [(h1 i).deriv]
    apply Finset.sum_nonneg
    intro j _
    by_cases hij : i = j
    · subst hij
      rw [sub_self, mul_zero]
    · exact mul_nonneg
        (div_nonneg (mul_nonneg (hA i j hij) (hv j).le) (hv i).le) (sub_nonneg.mpr (h j))
