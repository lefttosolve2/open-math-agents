import OMAStatements.S_mo_16332

open OMA.S_mo_16332

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_16332.main) := by
  classical
  intro h
  let d : Fin 1 →₀ ℕ := Finsupp.single 0 1
  have hd : d ≠ 0 := by simp [d]
  let D : CY3Data 1 :=
    { gw := fun _ _ => 1
      dt := fun n e => if n = 0 ∧ e = 0 then 1 else 0
      dt_boundedBelow := by
        intro e
        refine ⟨0, fun n hn => ?_⟩
        simp [ne_of_lt hn]
      dt_zero_neg := by
        intro n hn
        simp [ne_of_lt hn]
      dt_zero_zero := by simp }
  obtain ⟨r, P, Q, _, _, hQ, hdt, hgw⟩ := h 1 D d hd
  have hdt0 : dtSeries D d = 0 := by
    ext n
    simp [dtSeries, D, hd]
  have hPq : qPolySeries P = 0 := by
    have hs : HahnSeries.single r (1 : ℚ) ≠ 0 := by simp
    rw [dtReducedSeries, hdt0, zero_div, zero_mul] at hdt
    exact (mul_eq_zero.mp hdt.symm).resolve_left hs
  have hP : P = 0 := by
    ext n
    have hn := congrArg (fun s : HahnSeries ℤ ℚ => s.coeff (n : ℤ)) hPq
    change (if 0 ≤ (n : ℤ) then P.coeff (n : ℤ).toNat else 0) = 0 at hn
    simpa using hn
  have hdegree : d.sum (fun _ e => e) = 1 := by
    exact Finsupp.sum_single_index rfl
  have hgw0 : (gwSeriesComplex D d).coeff 0 = 1 := by
    unfold gwSeriesComplex gwPartitionSeries
    rw [hdegree, Finset.sum_range_succ, Finset.sum_range_one]
    have hc : MvPowerSeries.coeff d (gwPotential D) = gwConnectedSeries D d := by
      change (if d = 0 then 0 else gwConnectedSeries D d) = _
      exact if_neg hd
    simp [MvPowerSeries.coeff_one, hd, hc]
    change ((gwCoeff D d 0 : ℚ) : ℂ) = 1
    norm_num [gwCoeff, D]
  have hgwne : gwSeriesComplex D d ≠ 0 := by
    intro hz
    simp [hz] at hgw0
  have hz : substPoly 0 = 0 := map_zero (Polynomial.aeval negExpSeries)
  rw [hP, hz, mul_zero] at hgw
  exact (mul_ne_zero hgwne hQ) hgw
