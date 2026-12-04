import OMAStatements.S_mo_157508

open OMA.S_mo_157508
open scoped Matrix BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_157508.main := by
  intro n A eig v hA _ hv heigen x t hx
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-eig * s))
      (Real.exp (-eig * t) * -eig) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (-eig)).exp
  have hprofile (i : Fin n) : HasDerivAt (fun s => scaledProfile eig v x s i)
      (∑ j, mixingRate A v i j *
        (scaledProfile eig v x t j - scaledProfile eig v x t i)) t := by
    have hrow : (∑ j, A i j * v j) = eig * v i := by
      simpa only [Matrix.mulVec_apply_eq_sum, Pi.smul_apply, smul_eq_mul] using
        congrFun heigen i
    have hterm (j : Fin n) :
        mixingRate A v i j * (scaledProfile eig v x t j - scaledProfile eig v x t i) =
          (Real.exp (-eig * t) / v i) * (A i j * x t j) -
            (scaledProfile eig v x t i / v i) * (A i j * v j) := by
      unfold mixingRate scaledProfile
      field_simp [ne_of_gt (hv i), ne_of_gt (hv j)]
    have hsum : (∑ j, mixingRate A v i j *
          (scaledProfile eig v x t j - scaledProfile eig v x t i)) =
        (Real.exp (-eig * t) * -eig * x t i + Real.exp (-eig * t) * (A *ᵥ x t) i) /
          v i := by
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hrow,
        ← Matrix.mulVec_apply_eq_sum]
      unfold scaledProfile
      field_simp [ne_of_gt (hv i)]
      ring
    rw [hsum]
    exact (hexp.mul (hx i)).div_const (v i)
  have hrate (i j : Fin n) (hij : i ≠ j) : 0 ≤ mixingRate A v i j :=
    div_nonneg (mul_nonneg (hA i j hij) (hv j).le) (hv i).le
  refine ⟨hprofile, ?_, ?_⟩
  · intro i hi
    rw [(hprofile i).deriv]
    apply Finset.sum_nonpos
    intro j _
    by_cases hij : i = j
    · subst j
      simp
    · exact mul_nonpos_of_nonneg_of_nonpos (hrate i j hij) (sub_nonpos.mpr (hi j))
  · intro i hi
    rw [(hprofile i).deriv]
    apply Finset.sum_nonneg
    intro j _
    by_cases hij : i = j
    · subst j
      simp
    · exact mul_nonneg (hrate i j hij) (sub_nonneg.mpr (hi j))
