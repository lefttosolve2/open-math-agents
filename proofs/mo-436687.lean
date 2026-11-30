import OMAStatements.S_mo_436687

open OMA.S_mo_436687 MvPolynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_436687.main) := by
  intro h
  let c : Matrix (Fin 3) (Fin 1) (MvPolynomial (Fin 1) ℚ) :=
    fun i _ => if i = 0 then 1 else X 0 ^ 2
  have hdeg : ∀ i j, degreeOf j (c i 0) < 3 := by
    intro i j
    have htot : (c i 0).totalDegree ≤ 2 := by
      dsimp [c]
      split <;> simp [totalDegree_X_pow]
    exact (degreeOf_le_totalDegree _ _).trans_lt (by omega)
  obtain ⟨r, hr, a, b, hab, ha⟩ := h ℚ 3 1 (by decide) c hdeg
  have hrow := congrFun (congrFun hab 0) 0
  have hr' : r = 0 ∨ r = 1 := by omega
  rcases hr' with rfl | rfl
  · simpa [Matrix.mul_apply, c] using hrow
  · have hunit : IsUnit (b 0 0) := by
      have hone : a 0 0 * b 0 0 = 1 := by simpa [Matrix.mul_apply, c] using hrow
      exact isUnit_iff_dvd_one.mpr ⟨a 0 0, by simpa [mul_comm] using hone.symm⟩
    have hb := (isUnit_iff_totalDegree_of_isReduced.mp hunit).2
    have hsecond : a 1 0 * b 0 0 = X 0 ^ 2 := by
      simpa [Matrix.mul_apply, c] using congrFun (congrFun hab 1) 0
    have hbound := totalDegree_mul (a 1 0) (b 0 0)
    rw [hsecond, totalDegree_X_pow, hb] at hbound
    have := ha 1 0
    omega
