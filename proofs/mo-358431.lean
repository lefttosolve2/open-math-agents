import OMAStatements.S_mo_358431

namespace OMA.P_mo_358431

open OMA.S_mo_358431

theorem solution : type_of% @OMA.S_mo_358431.main := by
  intro ell₀ ell tau hell₀ hell htau
  dsimp only
  set k := (1 + Real.cosh (ell₀ / 2)) / 2
  have hk_pos : 0 < k := by
    have : 1 ≤ Real.cosh (ell₀ / 2) := Real.one_le_cosh _
    change 0 < (1 + Real.cosh (ell₀ / 2)) / 2
    linarith
  have hsh_ell : 0 < Real.sinh (ell / 2) := Real.sinh_pos_iff.mpr (by linarith)
  have hsh_tau : 0 < Real.sinh (tau / 2) := Real.sinh_pos_iff.mpr (by linarith)
  have hch_ell : 1 < Real.cosh (ell / 2) := by
    have h1 := Real.cosh_sq (ell / 2)
    have h2 : 0 < Real.cosh (ell / 2) := Real.cosh_pos _
    nlinarith [sq_pos_of_pos hsh_ell]
  have hch_tau : 1 < Real.cosh (tau / 2) := by
    have h1 := Real.cosh_sq (tau / 2)
    have h2 : 0 < Real.cosh (tau / 2) := Real.cosh_pos _
    nlinarith [sq_pos_of_pos hsh_tau]
  set s := Real.sinh (ell / 2) ^ 2 + k
  have hs_pos : 0 < s := by positivity
  set a := lengthArgument k ell tau
  have ha_def : a = Real.cosh (tau / 2) * Real.sqrt s / Real.sinh (ell / 2) := rfl
  have ha_gt_one : 1 < a := by
    rw [ha_def, one_lt_div hsh_ell]
    have hsq : Real.sinh (ell / 2) < Real.sqrt s := by
      rw [← Real.sqrt_sq hsh_ell.le]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    nlinarith
  have ha2_sub_pos : 0 < a ^ 2 - 1 := by nlinarith
  have ha2_k_pos : 0 < a ^ 2 - 1 + k := by linarith
  set ts := twistScale k a
  have hts_def : ts = Real.sqrt (a ^ 2 - 1) / Real.sqrt (a ^ 2 - 1 + k) := rfl
  set b := Real.cosh (ell / 2) * ts
  have hb2_sub_eq : b ^ 2 - 1 = Real.sinh (tau / 2) ^ 2 * s / (a ^ 2 - 1 + k) := by
    have hsqrt1 : Real.sqrt (a ^ 2 - 1) ^ 2 = a ^ 2 - 1 := Real.sq_sqrt ha2_sub_pos.le
    have hsqrt2 : Real.sqrt (a ^ 2 - 1 + k) ^ 2 = a ^ 2 - 1 + k := Real.sq_sqrt ha2_k_pos.le
    have hsqrts : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs_pos.le
    have ha2 : Real.sinh (ell / 2) ^ 2 * a ^ 2 = Real.cosh (tau / 2) ^ 2 * s := by
      rw [ha_def, div_pow, mul_pow, hsqrts]
      field_simp [hsh_ell.ne']
    have hch2_ell : Real.cosh (ell / 2) ^ 2 = Real.sinh (ell / 2) ^ 2 + 1 := by
      linarith [Real.cosh_sq_sub_sinh_sq (ell / 2)]
    have hch2_tau : Real.cosh (tau / 2) ^ 2 = Real.sinh (tau / 2) ^ 2 + 1 := by
      linarith [Real.cosh_sq_sub_sinh_sq (tau / 2)]
    have hb2 : b ^ 2 = Real.cosh (ell / 2) ^ 2 * (a ^ 2 - 1) / (a ^ 2 - 1 + k) := by
      rw [show b = Real.cosh (ell / 2) * (Real.sqrt (a ^ 2 - 1) / Real.sqrt (a ^ 2 - 1 + k)) from rfl,
        mul_pow, div_pow, hsqrt1, hsqrt2, mul_div_assoc]
    rw [hb2]
    field_simp [ha2_k_pos.ne']
    nlinarith [ha2, hch2_ell, hch2_tau]
  have hb2_sub_pos : 0 < b ^ 2 - 1 := by
    rw [hb2_sub_eq]
    positivity
  have hb_pos : 0 < b := by
    have : 0 < ts := div_pos (Real.sqrt_pos.mpr ha2_sub_pos) (Real.sqrt_pos.mpr ha2_k_pos)
    positivity
  have hb_gt_one : 1 < b := by nlinarith
  have hsqrt_b2 : Real.sqrt (b ^ 2 - 1) =
      Real.sinh (tau / 2) * Real.sqrt s / Real.sqrt (a ^ 2 - 1 + k) := by
    rw [hb2_sub_eq, Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hsh_tau.le]
  -- HasDerivAt for `y ↦ lengthArgument k ell y` at `tau`
  have hda_tau : HasDerivAt (fun y => lengthArgument k ell y)
      (Real.sinh (tau / 2) * (1 / 2) * Real.sqrt s / Real.sinh (ell / 2)) tau := by
    have h1 : HasDerivAt (fun y => y / 2) (1 / 2) tau := by
      simpa using (hasDerivAt_id tau).div_const 2
    have h2 : HasDerivAt (fun y => Real.cosh (y / 2)) (Real.sinh (tau / 2) * (1 / 2)) tau := by
      simpa [Function.comp_def] using (Real.hasDerivAt_cosh (tau / 2)).comp tau h1
    exact (h2.mul_const (Real.sqrt s)).div_const (Real.sinh (ell / 2))
  -- DifferentiableAt for `x ↦ lengthArgument k x tau` at `ell`
  have hda_ell_diff : DifferentiableAt ℝ (fun x => lengthArgument k x tau) ell := by
    have hshx : DifferentiableAt ℝ (fun x => Real.sinh (x / 2)) ell := by fun_prop
    have hsqx : DifferentiableAt ℝ (fun x => Real.sqrt (Real.sinh (x / 2) ^ 2 + k)) ell := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_sqrt hs_pos.ne').differentiableAt.comp ell
          ((hshx.pow 2).add (differentiableAt_const k))
    exact ((differentiableAt_const _).mul hsqx).div hshx hsh_ell.ne'
  set da_ell := deriv (fun x => lengthArgument k x tau) ell
  have hda_ell : HasDerivAt (fun x => lengthArgument k x tau) da_ell ell :=
    hda_ell_diff.hasDerivAt
  -- DifferentiableAt for `u ↦ twistScale k u` at `a`
  have hdts_diff : DifferentiableAt ℝ (fun u => twistScale k u) a := by
    have hsq : DifferentiableAt ℝ (fun u : ℝ => u ^ 2 - 1) a := by fun_prop
    have hnum : DifferentiableAt ℝ (fun u => Real.sqrt (u ^ 2 - 1)) a := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_sqrt ha2_sub_pos.ne').differentiableAt.comp a hsq
    have hden : DifferentiableAt ℝ (fun u => Real.sqrt (u ^ 2 - 1 + k)) a := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_sqrt ha2_k_pos.ne').differentiableAt.comp a
          (hsq.add (differentiableAt_const k))
    exact hnum.div hden (Real.sqrt_ne_zero'.mpr ha2_k_pos)
  set dts := deriv (fun u => twistScale k u) a
  have hdts : HasDerivAt (fun u => twistScale k u) dts a := hdts_diff.hasDerivAt
  -- HasDerivAt for newLength in ell and tau
  have hdarcosh_a : HasDerivAt Real.arcosh (Real.sqrt (a ^ 2 - 1))⁻¹ a :=
    Real.hasDerivAt_arcosh ha_gt_one
  have hdL_ell : HasDerivAt (fun x => newLength k x tau)
      (2 * ((Real.sqrt (a ^ 2 - 1))⁻¹ * da_ell)) ell := by
    simpa [newLength, Function.comp_def] using (hdarcosh_a.comp ell hda_ell).const_mul 2
  have hdL_tau : HasDerivAt (fun y => newLength k ell y)
      (2 * ((Real.sqrt (a ^ 2 - 1))⁻¹ *
        (Real.sinh (tau / 2) * (1 / 2) * Real.sqrt s / Real.sinh (ell / 2)))) tau := by
    simpa [newLength, Function.comp_def] using (hdarcosh_a.comp tau hda_tau).const_mul 2
  -- HasDerivAt for b in ell and tau
  have hdb_tau : HasDerivAt (fun y => Real.cosh (ell / 2) * twistScale k (lengthArgument k ell y))
      (Real.cosh (ell / 2) * (dts *
        (Real.sinh (tau / 2) * (1 / 2) * Real.sqrt s / Real.sinh (ell / 2)))) tau := by
    simpa [Function.comp_def] using (hdts.comp tau hda_tau).const_mul (Real.cosh (ell / 2))
  have hdb_ell : HasDerivAt (fun x => Real.cosh (x / 2) * twistScale k (lengthArgument k x tau))
      ((Real.sinh (ell / 2) * (1 / 2)) * ts + Real.cosh (ell / 2) * (dts * da_ell)) ell := by
    have hchd : HasDerivAt (fun x => Real.cosh (x / 2)) (Real.sinh (ell / 2) * (1 / 2)) ell := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_cosh (ell / 2)).comp ell (by simpa using (hasDerivAt_id ell).div_const 2)
    have htsd : HasDerivAt (fun x => twistScale k (lengthArgument k x tau)) (dts * da_ell) ell := by
      simpa [Function.comp_def] using hdts.comp ell hda_ell
    exact hchd.mul htsd
  -- HasDerivAt for newTwist in ell and tau
  have hdarcosh_b : HasDerivAt Real.arcosh (Real.sqrt (b ^ 2 - 1))⁻¹ b :=
    Real.hasDerivAt_arcosh hb_gt_one
  have hdT_tau : HasDerivAt (fun y => newTwist k ell y)
      (-2 * ((Real.sqrt (b ^ 2 - 1))⁻¹ *
        (Real.cosh (ell / 2) * (dts *
          (Real.sinh (tau / 2) * (1 / 2) * Real.sqrt s / Real.sinh (ell / 2)))))) tau := by
    simpa [newTwist, Function.comp_def] using (hdarcosh_b.comp tau hdb_tau).const_mul (-2)
  have hdT_ell : HasDerivAt (fun x => newTwist k x tau)
      (-2 * ((Real.sqrt (b ^ 2 - 1))⁻¹ *
        ((Real.sinh (ell / 2) * (1 / 2)) * ts + Real.cosh (ell / 2) * (dts * da_ell)))) ell := by
    simpa [newTwist, Function.comp_def] using (hdarcosh_b.comp ell hdb_ell).const_mul (-2)
  rw [hdL_ell.deriv, hdT_tau.deriv, hdL_tau.deriv, hdT_ell.deriv, hts_def, hsqrt_b2]
  have hsq1_ne : Real.sqrt (a ^ 2 - 1) ≠ 0 := Real.sqrt_ne_zero'.mpr ha2_sub_pos
  have hsq2_ne : Real.sqrt (a ^ 2 - 1 + k) ≠ 0 := Real.sqrt_ne_zero'.mpr ha2_k_pos
  have hsqs_ne : Real.sqrt s ≠ 0 := Real.sqrt_ne_zero'.mpr hs_pos
  field_simp [hsh_ell.ne', hsh_tau.ne', hsq1_ne, hsq2_ne, hsqs_ne]
  ring

end OMA.P_mo_358431

theorem OMA.solution : type_of% @OMA.S_mo_358431.main :=
  OMA.P_mo_358431.solution
