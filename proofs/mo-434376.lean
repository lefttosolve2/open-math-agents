import OMAStatements.S_mo_434376

open MvPowerSeries

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_434376.main) := by
  intro H
  let i : Fin 2 := 0
  let x : MvPowerSeries (Fin 2) ℚ := X i
  let δ : Derivation ℚ (MvPowerSeries (Fin 2) ℚ) (MvPowerSeries (Fin 2) ℚ) :=
    x • pderiv ℚ i
  have hx : x ≠ 0 := by
    intro e
    have h := congrArg (coeff (Finsupp.single i 1)) e
    simp [x] at h
  have hδ : δ ≠ 0 := by
    intro e
    have h := DFunLike.congr_fun e x
    exact hx (by simpa [δ, x, Derivation.smul_apply, smul_eq_mul, pderiv_X_self] using h)
  obtain ⟨g, h, hgh, hzero, hn⟩ := H ℚ δ hδ
  have hd : pderiv ℚ i h = 0 := by
    change (x • pderiv ℚ i) h = 0 at hzero
    rw [Derivation.smul_apply, smul_eq_mul] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left hx
  apply hn
  ext d
  by_cases hd' : Finsupp.single i 1 ≤ d
  · have hcoeff := congrArg (coeff (d - Finsupp.single i 1)) hd
    rw [coeff_pderiv, tsub_add_cancel_of_le hd'] at hcoeff
    have hz : coeff (d - Finsupp.single i 1) (0 : MvPowerSeries (Fin 2) ℚ) = 0 := map_zero _
    rw [hz] at hcoeff
    exact (mul_eq_zero.mp hcoeff).resolve_right (by positivity)
  · rw [← hgh, show δ g = x * pderiv ℚ i g from
      Derivation.smul_apply _ _ _]
    change coeff d (X i * pderiv ℚ i g) = _
    rw [X_def, coeff_monomial_mul, if_neg hd', coeff_zero]
