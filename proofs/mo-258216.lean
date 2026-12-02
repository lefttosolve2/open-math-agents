import OMAStatements.S_mo_258216

/-!
The reduced recurrence in [LuHell's MathOverflow answer](https://mathoverflow.net/q/258216)
becomes $d^2 M_s - (d-u) M_{s+1} = d u^{s+1} C_s$ after rescaling, with $C_s$
the Catalan number. Multiplying the Meixner law by its quadratic denominator
gives the same recurrence. The signed difference has negative mass on a compact
set disjoint from the origin.
-/

open Real MeasureTheory Set Finset
open OMA.S_mo_258216
open OMA.S_mo_258216.MeixnerMeasure OMA.S_mo_258216.MeixnerLaw
open OMA.S_mo_258216.MeixnerSign OMA.S_mo_258216.MeixnerChange
open OMA.S_mo_258216.CatalanInverse

namespace OMA.MomentInversion

private theorem angular_den (d u t : ℝ) :
    d^2 - 4*u*(d-u)*cos t^2 = (d-2*u)^2 + 4*u*(d-u)*sin t^2 := by
  rw [sin_sq]
  ring

private theorem den_pos {d u : ℝ} (hu : 0 < u) (hud : u < d) (hne : d ≠ 2*u) (t : ℝ) :
    0 < d^2 - 4*u*(d-u)*cos t^2 := by
  rw [angular_den]
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
    (mul_nonneg (by positivity) (sq_nonneg _))

private theorem weight_cont {d u : ℝ} (hu : 0 < u) (hud : u < d) :
    Continuous (angleWeight d u) := by
  change Continuous (fun t => angleWeight d u t)
  by_cases h : d = 2*u
  · simpa only [angleWeight, if_pos h] using
      (continuous_const : Continuous fun _ : ℝ => (1/π : ℝ))
  · simp only [angleWeight, if_neg h]
    exact (by fun_prop : Continuous fun t : ℝ => (2*d*u/π)*sin t^2).div
      (by fun_prop) fun t => (den_pos hu hud h t).ne'

private theorem weight_nonneg {d u : ℝ} (hu : 0 < u) (hud : u < d) (t : ℝ) :
    0 ≤ angleWeight d u t := by
  have hd : 0 < d := hu.trans hud
  unfold angleWeight
  split_ifs with h
  · positivity
  · exact div_nonneg (by positivity) (den_pos hu hud h t).le

private theorem atom_nonneg {d u : ℝ} (hud : u < d) : 0 ≤ atomMass d u := by
  unfold atomMass
  split_ifs with h
  · exact div_nonneg (sub_nonneg.mpr h.le) (by positivity)
  · rfl

private theorem radius_sq {u : ℝ} (hu : 0 ≤ u) : (2*sqrt u)^2 = 4*u := by
  rw [mul_pow, sq_sqrt hu]
  ring

private theorem angle_sq {u : ℝ} (hu : 0 ≤ u) (t : ℝ) :
    (angleX u t)^2 = 4*u*cos t^2 := by
  rw [angleX, mul_pow, radius_sq hu]

private theorem x_cont (u : ℝ) : Continuous (angleX u) := by
  unfold angleX
  fun_prop

-- The angle of the ellipse parametrized by `(A * cos t, d * sin t)` has derivative
-- `A * d / (A^2 * cos t^2 + d^2 * sin t^2)`.
private theorem inv_trig_integral {A d : ℝ} (hA : 0 < A) (hd : 0 < d) :
    (∫ t in 0..π, 1 / (A^2*cos t^2+d^2*sin t^2)) = π/(A*d) := by
  let B (t : ℝ) := A*cos t^2+d*sin t^2
  let N (t : ℝ) := (d-A)*sin t*cos t
  let D (t : ℝ) := A^2*cos t^2+d^2*sin t^2
  have pos_form {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
      0 < a*cos t^2+b*sin t^2 := by
    have H := sin_sq_add_cos_sq t
    by_cases h : cos t ^ 2 = 0
    · have h' : sin t ^ 2 = 1 := by linarith
      rw [h, h', mul_zero, zero_add, mul_one]
      exact hb
    · exact add_pos_of_pos_of_nonneg (mul_pos ha (lt_of_le_of_ne (sq_nonneg _) (Ne.symm h)))
        (mul_nonneg hb.le (sq_nonneg _))
  have hB (t : ℝ) : 0 < B t := pos_form hA hd t
  have hD (t : ℝ) : 0 < D t := pos_form (sq_pos_of_pos hA) (sq_pos_of_pos hd) t
  have hderiv (t : ℝ) :
      HasDerivAt (fun t => (t + arctan (N t / B t)) / (A*d)) (1 / D t) t := by
    have hbval : A*((2:ℝ)*cos t^1*(-sin t)) + d*((2:ℝ)*sin t^1*cos t) = 2*N t := by
      simp only [N, pow_one]
      ring
    have hb' : HasDerivAt B (2*N t) t := by
      rw [← hbval]
      simpa only [B, Nat.cast_ofNat, Nat.reduceSub, Pi.add_apply] using!
        (((hasDerivAt_cos t).pow 2).const_mul A).add
          (((hasDerivAt_sin t).pow 2).const_mul d)
    have hnval : (d-A)*cos t*cos t + (d-A)*sin t*(-sin t) =
        (d-A)*(cos t^2-sin t^2) := by ring
    have hn' : HasDerivAt N ((d-A)*(cos t^2-sin t^2)) t := by
      rw [← hnval]
      simpa only [N, Pi.mul_apply] using!
        (((hasDerivAt_sin t).const_mul (d-A)).mul (hasDerivAt_cos t))
    have h := ((hasDerivAt_id t).add
      ((hasDerivAt_arctan (N t/B t)).comp t (hn'.div hb' (hB t).ne'))).div_const (A*d)
    convert! h using 1
    have hunit : cos t^2+sin t^2 = 1 := by linarith [sin_sq_add_cos_sq t]
    have hsum : B t ^ 2 + N t ^ 2 = D t := by
      calc
        _ = D t * (cos t^2+sin t^2) := by dsimp [B,N,D]; ring
        _ = _ := by rw [hunit, mul_one]
    have hnum : B t ^ 2 - N t ^ 2 + (d-A)*(cos t^2-sin t^2)*B t = A*d := by
      calc
        _ = A*d*(cos t^2+sin t^2)^2 := by dsimp [B,N]; ring
        _ = _ := by rw [hunit]; ring
    have haux : 1 + (N t / B t)^2 = D t / B t ^ 2 := by
      rw [← hsum]
      field_simp [(hB t).ne']
    have hsub : (d-A)*(cos t^2-sin t^2)*B t - N t*(2*N t) = A*d-D t := by
      linear_combination hnum - hsum
    rw [haux, hsub]
    field_simp [hd.ne', hA.ne', (hB t).ne', (hD t).ne']
    ring
  have hc : Continuous (fun t => 1 / D t) :=
    continuous_const.div (by dsimp [D]; fun_prop) (fun t => (hD t).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
    (hc.intervalIntegrable _ _)]
  simp [N]

private theorem angular_mass {d u : ℝ} (hu : 0 < u) (hud : u < d) :
    (∫ t in 0..π, angleWeight d u t) + 2 * atomMass d u = 1 := by
  have hd : 0 < d := hu.trans hud
  have hp := pi_pos
  by_cases h : d = 2*u
  · rw [show (fun t => angleWeight d u t) = fun _ => 1/π by simp [angleWeight, h]]
    simp [intervalIntegral.integral_const, atomMass, h, pi_ne_zero]
  · let A := |d-2*u|
    have hA : 0 < A := abs_pos.mpr (sub_ne_zero.mpr h)
    have hA2 : A^2 = (d-2*u)^2 := sq_abs _
    let D (t : ℝ) := d^2-4*u*(d-u)*cos t^2
    have hD (t : ℝ) : 0 < D t := den_pos hu hud h t
    have hDeq (t : ℝ) : D t = A^2*cos t^2+d^2*sin t^2 := by
      rw [hA2, sin_sq]
      dsimp [D]
      ring
    have hi : (∫ t in 0..π, 1 / D t) = π/(A*d) := by
      simp_rw [hDeq]
      exact inv_trig_integral hA hd
    have hw (t : ℝ) : angleWeight d u t =
        (d/(2*π*(d-u)))*(1 - A^2*(1/D t)) := by
      rw [angleWeight, if_neg h]
      change _ / D t = _
      field_simp [hp.ne', (sub_pos.mpr hud).ne', (hD t).ne']
      dsimp [D]
      rw [hA2, angular_den]
      ring
    simp_rw [hw]
    have hci : Continuous (fun t => 1 / D t) :=
      continuous_const.div (by dsimp [D]; fun_prop) fun t => (hD t).ne'
    have hi' : IntervalIntegrable (fun t => A^2*(1/D t)) volume 0 π :=
      (continuous_const.mul hci).intervalIntegrable _ _
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub intervalIntegrable_const hi',
      intervalIntegral.integral_const_mul, hi]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    unfold atomMass
    rcases lt_or_gt_of_ne h with hlt | hgt
    · rw [if_neg hlt.not_gt]
      dsimp [A] at hA ⊢
      rw [abs_of_neg (sub_neg.mpr hlt)] at hA ⊢
      field_simp [hp.ne', hd.ne', (sub_pos.mpr hud).ne', hA.ne']
      ring
    · rw [if_pos hgt]
      dsimp [A] at hA ⊢
      rw [abs_of_pos (sub_pos.mpr hgt)] at hA ⊢
      field_simp [hp.ne', hd.ne', (sub_pos.mpr hud).ne', hA.ne']
      ring

private theorem angle_integral {d u : ℝ} (hu : 0 < u) (hud : u < d)
    {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ x, f x ∂angleLaw d u) = ∫ t in 0..π, angleWeight d u t * f (angleX u t) := by
  unfold angleLaw angleBase
  rw [integral_map (x_cont u).measurable.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul ((weight_cont hu hud).measurable.ennreal_ofReal)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le pi_pos.le]
  simp_rw [ENNReal.toReal_ofReal (weight_nonneg hu hud _), smul_eq_mul]

private theorem integrate_angle {d u : ℝ} (hu : 0 < u) (hud : u < d)
    {f : ℝ → ℝ} (hf : Continuous f) : Integrable f (angleLaw d u) := by
  have hw := (weight_cont hu hud).measurable.ennreal_ofReal
  unfold angleLaw angleBase
  rw [integrable_map_measure hf.measurable.aestronglyMeasurable
    (x_cont u).measurable.aemeasurable]
  rw [← withDensity_congr_ae (coe_toNNReal_ae_eq (ae_of_all _ fun _ => ENNReal.ofReal_lt_top))]
  rw [integrable_withDensity_iff_integrable_smul hw.ennreal_toNNReal]
  change Integrable (fun x => (ENNReal.ofReal (angleWeight d u x)).toReal * f (angleX u x)) _
  simp_rw [ENNReal.toReal_ofReal (weight_nonneg hu hud _)]
  exact (((weight_cont hu hud).mul (hf.comp (x_cont u))).intervalIntegrable 0 π).1

private theorem integrate_law {d u : ℝ} (hu : 0 < u) (hud : u < d)
    {f : ℝ → ℝ} (hf : Continuous f) : Integrable f (canonical d u) := by
  unfold canonical law
  exact (integrate_angle hu hud hf).add_measure
    (((integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))).smul_measure
      ENNReal.ofReal_ne_top)

private theorem law_integral {d u : ℝ} (hu : 0 < u) (hud : u < d)
    {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x, f x ∂canonical d u) =
      (∫ t in 0..π, angleWeight d u t * f (angleX u t)) +
        atomMass d u * (f (atomPoint d u) + f (-atomPoint d u)) := by
  unfold canonical law
  rw [integral_add_measure (integrate_angle hu hud hf)
    (((integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))).smul_measure
      ENNReal.ofReal_ne_top), integral_smul_measure,
    integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_dirac, integral_dirac, angle_integral hu hud hf.measurable]
  simp [ENNReal.toReal_ofReal (atom_nonneg hud), mul_comm]

private theorem law_mass {d u : ℝ} (hu : 0 < u) (hud : u < d) :
    (canonical d u).real univ = 1 := by
  have h := law_integral hu hud (continuous_const : Continuous fun _ : ℝ => (1 : ℝ))
  simp only [integral_const, smul_eq_mul, mul_one] at h
  rw [h, mul_comm (atomMass d u), show (1 : ℝ) + 1 = 2 by norm_num]
  exact angular_mass hu hud

private theorem x_den_pos {d u x : ℝ} (hu : 0 < u) (hud : u < d)
    (hx : x ∈ Ioo (-(2*sqrt u)) (2*sqrt u)) : 0 < d^2-(d-u)*x^2 := by
  have hs := radius_sq hu.le
  have hv := mul_pos (sub_pos.mpr hx.2) ((by linarith [hx.1] : 0 < 2*sqrt u+x))
  have hv' : 0 < 4*u-x^2 := by nlinarith
  have he : d^2-(d-u)*x^2 = (d-2*u)^2+(d-u)*(4*u-x^2) := by ring
  rw [he]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sub_pos.mpr hud) hv')

private theorem density_cont {d u : ℝ} (hu : 0 < u) (hud : u < d) :
    ContinuousOn (density d u) (Ioo (-(2*sqrt u)) (2*sqrt u)) := by
  unfold density
  exact (by fun_prop : Continuous fun x : ℝ => d/(2*π)*sqrt (4*u-x^2)).continuousOn.div
    (by fun_prop) fun _ hx => (x_den_pos hu hud hx).ne'

private theorem angular_density {d u t : ℝ} (hu : 0 < u)
    (ht : t ∈ Ioo 0 π) :
    angleWeight d u t = density d u (angleX u t) * (2*sqrt u*sin t) := by
  have hs := sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have hsq : ∀ y : ℝ, (2*sqrt u*y)^2 = 4*u*y^2 := by
    intro y
    rw [mul_pow, mul_pow, sq_sqrt hu.le]
    ring
  have he : sqrt (4*u-angleX u t^2) = 2*sqrt u*sin t := by
    rw [← sqrt_sq (by positivity : 0 ≤ 2*sqrt u*sin t)]
    congr 1
    rw [angleX, hsq, hsq, sin_sq]
    ring
  have hden : d^2-(d-u)*angleX u t^2 = d^2-4*u*(d-u)*cos t^2 := by
    rw [angle_sq hu.le]
    ring
  unfold density
  rw [he, hden]
  by_cases h : d = 2*u
  · rw [angleWeight, if_pos h, angular_den, h]
    have hp : π ≠ 0 := pi_ne_zero
    field_simp [hu.ne', hs.ne', hp]
    rw [sq_sqrt hu.le]
    ring
  · rw [angleWeight, if_neg h]
    field_simp [pi_ne_zero]
    rw [sq_sqrt hu.le]

private theorem x_strictAnti {u : ℝ} (hu : 0 < u) :
    StrictAntiOn (angleX u) (Icc 0 π) := by
  intro t ht v hv h
  exact mul_lt_mul_of_pos_left (strictAntiOn_cos ht hv h) (by positivity)

private theorem law_density {d u l r : ℝ} (hu : 0 < u) (hud : u < d)
    (hl : -(2*sqrt u) < l) (hlr : l ≤ r) (hr : r < 2*sqrt u) :
    (angleLaw d u).real (Icc l r) = ∫ x in l..r, density d u x := by
  let R := 2*sqrt u
  have hR : 0 < R := by dsimp [R]; positivity
  have aux (y : ℝ) (hy : y ∈ Ioo (-R) R) :
      arccos (y/R) ∈ Ioo 0 π ∧ angleX u (arccos (y/R)) = y := by
    have h₁ : -1 < y/R := (lt_div_iff₀ hR).mpr (by simpa using hy.1)
    have h₂ : y/R < 1 := (div_lt_iff₀ hR).mpr (by simpa using hy.2)
    refine ⟨⟨arccos_pos.mpr h₂, arccos_lt_pi.mpr h₁⟩, ?_⟩
    change R*cos (arccos (y/R)) = y
    rw [cos_arccos h₁.le h₂.le]
    field_simp
  obtain ⟨ht, ht'⟩ := aux r ⟨hl.trans_le hlr, hr⟩
  obtain ⟨hv, hv'⟩ := aux l ⟨hl, hlr.trans_lt hr⟩
  let t := arccos (r/R)
  let v := arccos (l/R)
  change t ∈ Ioo 0 π at ht
  change v ∈ Ioo 0 π at hv
  change angleX u t = r at ht'
  change angleX u v = l at hv'
  have ha := x_strictAnti hu
  have htv : t ≤ v := by
    apply (ha.le_iff_ge (mem_Icc_of_Ioo hv) (mem_Icc_of_Ioo ht)).mp
    rwa [ht', hv']
  have hsub : Icc t v ⊆ Ioo 0 π := fun _ hx => ⟨ht.1.trans_le hx.1,hx.2.trans_lt hv.2⟩
  have hpre : (angleX u ⁻¹' Icc l r) ∩ Ioc 0 π = Icc t v := by
    ext x
    constructor
    · rintro ⟨hx, hx₀⟩
      have hxc : x ∈ Icc 0 π := ⟨hx₀.1.le, hx₀.2⟩
      change l ≤ angleX u x ∧ angleX u x ≤ r at hx
      rw [← ht', ← hv'] at hx
      exact ⟨(ha.le_iff_ge hxc (mem_Icc_of_Ioo ht)).mp hx.2,
        (ha.le_iff_ge (mem_Icc_of_Ioo hv) hxc).mp hx.1⟩
    · intro hx
      have hxc := mem_Icc_of_Ioo (hsub hx)
      have hleft := ha.antitoneOn hxc (mem_Icc_of_Ioo hv) hx.2
      have hright := ha.antitoneOn (mem_Icc_of_Ioo ht) hxc hx.1
      rw [hv'] at hleft
      rw [ht'] at hright
      exact ⟨⟨hleft,hright⟩, (Ioo_subset_Ioc_self (hsub hx))⟩
  have hp : (angleLaw d u).real (Icc l r) = ∫ x in t..v, angleWeight d u x := by
    rw [measureReal_def, angleLaw, angleBase, Measure.map_apply (x_cont u).measurable
      measurableSet_Icc, withDensity_apply _ (measurableSet_Icc.preimage (x_cont u).measurable),
      Measure.restrict_restrict (measurableSet_Icc.preimage (x_cont u).measurable), hpre,
      ← ofReal_integral_eq_lintegral_ofReal
        ((weight_cont hu hud).integrableOn_Icc)
        (ae_of_all _ (weight_nonneg hu hud)), ENNReal.toReal_ofReal (integral_nonneg (weight_nonneg hu hud)),
      intervalIntegral.integral_of_le htv, integral_Icc_eq_integral_Ioc]
  have hg : ContinuousOn (density d u) (angleX u '' uIcc t v) := by
    apply (density_cont hu hud).mono
    rw [uIcc_of_le htv]
    rintro _ ⟨x, hx, rfl⟩
    have hx' : angleX u x ∈ Icc l r := ((Set.ext_iff.mp hpre x).mpr hx).1
    exact ⟨hl.trans_le hx'.1,hx'.2.trans_lt hr⟩
  have hchange := intervalIntegral.integral_comp_mul_deriv'
    (f := angleX u) (f' := fun x => -(2*sqrt u*sin x))
    (g := density d u) (fun x _ => by
      simpa only [angleX, mul_neg] using! (hasDerivAt_cos x).const_mul (2*sqrt u))
    (by fun_prop) hg
  rw [ht',hv',intervalIntegral.integral_symm (a := l) (b := r)] at hchange
  have h_eq : (∫ x in t..v, (density d u ∘ angleX u) x * -(2*sqrt u*sin x)) =
      -(∫ x in t..v, angleWeight d u x) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le htv] at hx
    simp [angular_density hu (hsub hx)]
  rw [h_eq, neg_inj] at hchange
  exact hp.trans hchange

private theorem ballot_zero (s : ℕ) : ballot s 0 = 0 := by
  simp [ballot]

private theorem ballot_self {s : ℕ} (hs : 0 < s) : ballot s s = 1 := by
  have hn : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  simp [ballot, show 2*s-s = s by omega, hn]

-- In difference form, the ballot coefficients obey Pascal's identity.
private theorem ballot_sub_choose {s k : ℕ} (hs : 0 < s) (hk : k ≤ s) :
    ballot s k = ((2*s-k-1).choose (s-1) : ℝ) - ((2*s-k-1).choose s : ℝ) := by
  let n := 2*s-k-1
  let j := s-1
  have hn : n+1 = 2*s-k := by dsimp [n]; omega
  have hj : j+1 = s := by dsimp [j]; omega
  have hnj : n-j = s-k := by dsimp [n,j]; omega
  have h := Nat.choose_succ_right_eq n j
  rw [hj, hnj] at h
  have h' : (n.choose s : ℝ) * (s : ℝ) =
      (n.choose j : ℝ) * ((s : ℝ)-(k : ℝ)) := by
    exact_mod_cast (show _ from h : n.choose s * s = n.choose j * (s-k))
  have hnk : (n : ℝ)+1 = 2*(s : ℝ)-(k : ℝ) := by
    rw [← Nat.cast_one, ← Nat.cast_add, hn, Nat.cast_sub (by omega), Nat.cast_mul]
    norm_num
  have hnpos : (n : ℝ)+1 ≠ 0 := by positivity
  unfold ballot
  rw [← hn, ← hj, Nat.choose_succ_succ', hj, Nat.cast_add, Nat.cast_add, Nat.cast_one]
  rw [← mul_div_assoc, div_eq_iff hnpos, Nat.add_sub_cancel]
  change ((n.choose j : ℝ) + (n.choose s : ℝ)) * (k : ℝ) =
    ((n.choose j : ℝ) - (n.choose s : ℝ)) * ((n : ℝ)+1)
  rw [hnk]
  linear_combination 2*h'

private theorem ballot_step {s j : ℕ} (hj : j < s) :
    ballot (s+1) (j+1) - ballot (s+1) (j+2) = ballot s j := by
  rw [ballot_sub_choose (by omega) (by omega), ballot_sub_choose (by omega) (by omega),
    ballot_sub_choose (by omega) hj.le]
  let n := 2*s-j-1
  have ha : 2*(s+1)-(j+1)-1 = n+1 := by dsimp [n]; omega
  have hb : 2*(s+1)-(j+2)-1 = n := by dsimp [n]; omega
  rw [ha,hb,Nat.add_sub_cancel, Nat.choose_succ_succ', Nat.cast_add,
    show (n+1).choose s = n.choose (s-1) + n.choose s by
      conv_lhs => rw [show s = (s-1)+1 by omega]
      rw [Nat.choose_succ_succ', show s-1+1 = s by omega]]
  push_cast
  ring

private noncomputable def model (d u : ℝ) (s : ℕ) : ℝ :=
  if s = 0 then 1 else ∑ k ∈ range s, ballot s (k+1) * d^(k+1) * u^(s-(k+1))

private theorem model_recurrence (d u : ℝ) (s : ℕ) :
    (d-u)*model d u (s+1) = d^2*model d u s - d*ballot (s+1) 1 * u^(s+1) := by
  rcases s with _ | s
  · simp [model, ballot]
    ring
  let s' := s+1
  change (d-u)*model d u (s'+1) = d^2*model d u s' - d*ballot (s'+1) 1 * u^(s'+1)
  have hs : 0 < s' := Nat.succ_pos _
  let f (k : ℕ) := ballot (s'+1) (k+1)*d^(k+1)*u^(s'+1-(k+1))
  let g (k : ℕ) := d^(k+2)*u^(s'-k)
  have hd : d * model d u (s'+1) =
      (∑ k ∈ range s', ballot (s'+1) (k+1)*g k) + d^(s'+2) := by
    simp only [model, Nat.add_one_ne_zero, if_false]
    change d * (∑ k ∈ range (s'+1), f k) = _
    rw [sum_range_succ, mul_add, mul_sum]
    congr 1
    · apply sum_congr rfl
      intro k _
      simp [f, g, pow_succ d (k+1)]
      ring
    · simp [f, ballot_self (Nat.succ_pos s'), pow_succ d (s'+1)]
      ring
  have hu : u * model d u (s'+1) =
      (∑ k ∈ range s', ballot (s'+1) (k+2)*g k) + d*ballot (s'+1) 1 * u^(s'+1) := by
    simp only [model, Nat.add_one_ne_zero, if_false]
    change u * (∑ k ∈ range (s'+1), f k) = _
    rw [sum_range_succ', mul_add, mul_sum]
    congr 1
    · apply sum_congr rfl
      intro k hk
      have he : s'-k = s'+1-(k+1+1)+1 := by simp only [Finset.mem_range] at hk; omega
      simp only [f,g,he,pow_succ u]
      ring
    · simp only [f,Nat.add_sub_cancel]
      rw [pow_succ u s']
      ring
  have hd2 : d^2 * model d u s' = (∑ k ∈ range s', ballot s' k * g k) + d^(s'+2) := by
    simp only [model, hs.ne', if_false, mul_sum]
    change (∑ k ∈ range s', d^2*(ballot s' (k+1)*d^(k+1)*u^(s'-(k+1)))) = _
    have H := sum_range_succ' (fun k => ballot s' k * g k) s'
    rw [sum_range_succ] at H
    rw [ballot_zero, zero_mul, add_zero, ballot_self hs] at H
    have hg : g s' = d^(s'+2) := by simp [g]
    rw [one_mul, hg] at H
    rw [H]
    apply sum_congr rfl
    intro k _
    simp only [g]
    rw [show k+1+2 = (k+1)+2 by rfl, pow_add d]
    ring
  rw [sub_mul, hd, hu, hd2]
  have H : (∑ k ∈ range s', ballot (s'+1) (k+1) * g k) -
      (∑ k ∈ range s', ballot (s'+1) (k+2) * g k) =
        ∑ k ∈ range s', ballot s' k * g k := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro k hk
    rw [← sub_mul, ballot_step (Finset.mem_range.mp hk)]
  linarith

private theorem ballot_catalan (s : ℕ) :
    ballot (s+1) 1 = ((2*s).choose s : ℝ) / ((s : ℝ)+1) := by
  have h := Nat.choose_succ_right_eq (2*s) s
  have h' : ((2*s).choose (s+1) : ℝ) * ((s : ℝ)+1) =
      ((2*s).choose s : ℝ) * (s : ℝ) := by
    exact_mod_cast (show (2*s).choose (s+1) * (s+1) = (2*s).choose s * s by
      rwa [show 2*s-s = s by omega] at h)
  rw [ballot, show 2*(s+1)-1 = 2*s+1 by omega, Nat.choose_succ_succ']
  push_cast
  have h1 : 0 < 2*(s : ℝ)+1 := by positivity
  have h2 : 0 < (s : ℝ)+1 := by positivity
  field_simp [h1.ne',h2.ne']
  linear_combination h'

private theorem central_choose_step (s : ℕ) :
    (((2*(s+1)).choose (s+1) : ℕ) : ℝ) * ((s : ℝ)+1) =
      2*(2*(s : ℝ)+1)*((2*s).choose s : ℝ) := by
  have H := Nat.choose_mul_succ_eq (2*s) s
  rw [show 2*s+1-s = s+1 by omega] at H
  have H' : (2*(s+1)).choose (s+1) = (2*s+1).choose s + (2*s+1).choose s := by
    rw [show 2*(s+1) = (2*s+1)+1 by omega, Nat.choose_succ_succ', Nat.choose_symm_half]
  rw [H', Nat.cast_add]
  have Hr : ((2*s).choose s : ℝ) * (2*(s : ℝ)+1) =
      ((2*s+1).choose s : ℝ) * ((s : ℝ)+1) := by exact_mod_cast H
  linear_combination -2*Hr

private theorem cos_moment (s : ℕ) :
    (∫ t in 0..π, cos t^(2*s)) = π * ((2*s).choose s : ℝ) / 4^s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [show 2*(s+1) = 2*s+2 by omega, integral_cos_pow, ih]
    simp only [sin_pi, sin_zero, mul_zero, sub_self, zero_div, zero_add, Nat.cast_mul,
      Nat.cast_ofNat, pow_succ]
    have h : (2*(s : ℝ)+2) ≠ 0 := by positivity
    have h' : (4 : ℝ)^s ≠ 0 := by positivity
    field_simp [h,h']
    linear_combination -2*central_choose_step s

private theorem semicircle_moment (d : ℝ) {u : ℝ} (hu : 0 < u) (s : ℕ) :
    (∫ t in 0..π, (2*d*u/π)*sin t^2*(angleX u t)^(2*s)) =
      d*ballot (s+1) 1 * u^(s+1) := by
  have hp : π ≠ 0 := pi_ne_zero
  have hw (t : ℝ) : (2*d*u/π)*sin t^2*(angleX u t)^(2*s) =
      ((2*d*u/π)*(4*u)^s)*(cos t^(2*s)-cos t^(2*(s+1))) := by
    rw [pow_mul _ 2 s, angle_sq hu.le, mul_pow, ← pow_mul, sin_sq,
      show 2*(s+1) = 2*s+2 by omega, pow_add]
    ring
  simp_rw [hw]
  have hI (n : ℕ) : IntervalIntegrable (fun x => cos x^n) volume 0 π :=
    (continuous_cos.pow _).intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hI _) (hI _), cos_moment, cos_moment, ballot_catalan]
  have h : (s : ℝ)+1 ≠ 0 := by positivity
  have h' : (4 : ℝ)^s ≠ 0 := by positivity
  simp only [mul_pow, pow_succ]
  field_simp [hp,h,h']
  linear_combination -(2*d)*central_choose_step s

-- The quadratic denominator vanishes at both atoms.
private theorem law_recurrence {d u : ℝ} (hu : 0 < u) (hud : u < d) (s : ℕ) :
    (d-u)*(∫ x, x^(2*(s+1)) ∂canonical d u) =
      d^2*(∫ x, x^(2*s) ∂canonical d u) - d*ballot (s+1) 1*u^(s+1) := by
  let f (x : ℝ) := (d^2-(d-u)*x^2)*x^(2*s)
  have hc : Continuous f := by dsimp [f]; fun_prop
  have H := law_integral hu hud hc
  have hz : (atomPoint d u)^2 = d^2/(d-u) := by
    rw [atomPoint, div_pow, sq_sqrt (sub_nonneg.mpr hud.le)]
  have hw (t : ℝ) : angleWeight d u t * f (angleX u t) =
      (2*d*u/π)*sin t^2*(angleX u t)^(2*s) := by
    dsimp [f]
    have he : d^2-(d-u)*angleX u t^2 = d^2-4*u*(d-u)*cos t^2 := by
      rw [angle_sq hu.le]
      ring
    rw [he, ← mul_assoc, angleWeight]
    split_ifs with h
    · rw [angular_den, h]
      ring
    · rw [div_mul_cancel₀ _ (den_pos hu hud h t).ne']
  have hz' : d^2-(d-u)*(d^2/(d-u)) = 0 := by
    field_simp [(sub_pos.mpr hud).ne']
    ring
  simp_rw [hw, semicircle_moment d hu s] at H
  simp only [f, neg_sq, hz, hz', zero_mul, add_zero, mul_zero] at H
  have hf : f = fun x => d^2*x^(2*s) - (d-u)*x^(2*(s+1)) := by
    funext x
    rw [show 2*(s+1) = 2+2*s by omega, pow_add]
    dsimp [f]
    ring
  change (∫ x, f x ∂canonical d u) = _ at H
  have hI (k : ℕ) (a : ℝ) : Integrable (fun x : ℝ => a*x^k) (canonical d u) :=
    integrate_law hu hud (by fun_prop)
  rw [hf, integral_sub (hI _ _) (hI _ _), integral_const_mul, integral_const_mul] at H
  linarith

private theorem even_law_moment {d u : ℝ} (hu : 0 < u) (hud : u < d) (s : ℕ) :
    (∫ x, x^(2*s) ∂canonical d u) = model d u s := by
  induction s with
  | zero => simpa [model] using law_mass hu hud
  | succ s ih =>
    have h := law_recurrence hu hud s
    rw [ih, ← model_recurrence] at h
    exact (mul_right_inj' (sub_pos.mpr hud).ne').mp h

private theorem odd_law_moment {d u : ℝ} (hu : 0 < u) (hud : u < d) (s : ℕ) :
    (∫ x, x^(2*s+1) ∂canonical d u) = 0 := by
  rw [law_integral hu hud (by fun_prop)]
  have hn (x : ℝ) : (-x)^(2*s+1) = -(x^(2*s+1)) := by
    simp only [pow_succ (-x) (2*s), pow_succ x (2*s), pow_mul _ 2 s, neg_sq, mul_neg]
  simp only [hn, add_neg_cancel, mul_zero, add_zero]
  let f (t : ℝ) := angleWeight d u t * (angleX u t)^(2*s+1)
  have H := intervalIntegral.integral_comp_sub_left (a := 0) (b := π) f π
  rw [sub_self, sub_zero] at H
  have hw (t : ℝ) : f (π-t) = -f t := by
    simp only [f, angleWeight, angleX, cos_pi_sub, sin_pi_sub, neg_sq, mul_neg, hn]
  simp_rw [hw, intervalIntegral.integral_neg] at H
  linarith

private theorem moments_invert (d c : ℕ) (hc : 3 ≤ c) (hcd : c < d) (n : ℕ) :
    inverseMoment d c n = postedMoment d c n := by
  let D := (d : ℝ)
  let a := D-1
  let b := (c : ℝ)-1
  have hcd' : (c : ℝ) < (d : ℝ) := by exact_mod_cast hcd
  have hc' : (3 : ℝ) ≤ c := by exact_mod_cast hc
  have ha : 0 < a := by dsimp [a]; linarith
  have hb : 0 < b := by dsimp [b]; linarith
  have had : a < D := by dsimp [a]; linarith
  have hbd : b < D := by dsimp [b]; linarith
  have hab : 0 < a-b := by dsimp [a,b]; linarith
  have hden : (d : ℝ)-(c : ℝ) = a-b := by dsimp [a,b]; ring
  by_cases hn : n % 2 = 0
  · have he : n = 2*(n/2) := by omega
    let s := n/2
    change n = 2*s at he
    rw [postedMoment, if_pos hn]
    change a/(a-b)*(∫ x, x^n ∂canonical D a) -
      b/(a-b)*(∫ x, x^n ∂canonical D b) - (0:ℝ)^n = originalEven d c s
    rw [he, even_law_moment ha had, even_law_moment hb hbd]
    rcases eq_or_ne s 0 with hs | hs
    · simp [hs, model, originalEven]
      field_simp [hab.ne']
      ring
    · simp only [model, if_neg hs, zero_pow (show 2*s ≠ 0 by omega), sub_zero,
        originalEven, hden, mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro k hk
      have hk' : s-k = (s-(k+1))+1 := by have := Finset.mem_range.mp hk; omega
      change a/(a-b)*(ballot s (k+1)*D^(k+1)*a^(s-(k+1))) -
        b/(a-b)*(ballot s (k+1)*D^(k+1)*b^(s-(k+1))) =
        ballot s (k+1)*D^(k+1)*(a^(s-k)/(a-b))*(1-(b/a)^(s-k))
      rw [hk', div_pow, pow_succ a, pow_succ b]
      have hane : a^(s-(k+1)) ≠ 0 := by positivity
      field_simp [ha.ne',hab.ne',hane]
  · have he : n = 2*(n/2)+1 := by omega
    change a/(a-b)*(∫ x, x^n ∂canonical D a) -
      b/(a-b)*(∫ x, x^n ∂canonical D b) - (0:ℝ)^n = postedMoment d c n
    rw [postedMoment, if_neg hn, he, odd_law_moment ha had, odd_law_moment hb hbd]
    simp

open scoped Polynomial

private theorem canonical_finite {d u : ℝ} (hu : 0 < u) (hud : u < d) :
    IsFiniteMeasure (canonical d u) :=
  (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1:ℝ) ≠ 0)).mp
    (integrate_law hu hud continuous_const)

private theorem canonical_bounded {d u R : ℝ}
    (hR : 2*sqrt u ≤ R) (hP : |atomPoint d u| ≤ R) :
    ∀ᵐ x ∂canonical d u, x ∈ Icc (-R) R := by
  unfold canonical law angleLaw
  rw [ae_add_measure_iff]
  constructor
  · apply (MeasureTheory.ae_map_iff (p := fun x : ℝ => x ∈ Icc (-R) R)
      (x_cont u).measurable.aemeasurable measurableSet_Icc).mpr
    exact ae_of_all _ fun t => by
      have hR₀ : 0 ≤ 2*sqrt u := by positivity
      have hx : |angleX u t| ≤ R := by
        rw [angleX, abs_mul, abs_of_nonneg hR₀]
        exact (mul_le_of_le_one_right hR₀ (abs_le.mpr (cos_mem_Icc t))).trans hR
      exact abs_le.mp hx
  · apply Measure.ae_smul_measure
    rw [ae_add_measure_iff, ae_dirac_eq, ae_dirac_eq]
    simp only [Filter.eventually_pure]
    exact ⟨abs_le.mp hP, abs_le.mp (by simpa only [abs_neg] using hP)⟩

private theorem integrable_poly {μ : Measure ℝ}
    (hμ : ∀ n : ℕ, Integrable (fun x : ℝ => x^n) μ) (p : ℝ[X]) :
    Integrable (fun x => p.eval x) μ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add, Pi.add_apply] using! hp.add hq
  | monomial n a => simpa only [Polynomial.eval_monomial] using (hμ n).const_mul a

private theorem integral_poly_eq {μ ν : Measure ℝ}
    (hμ : ∀ n : ℕ, Integrable (fun x : ℝ => x^n) μ)
    (hν : ∀ n : ℕ, Integrable (fun x : ℝ => x^n) ν)
    (he : ∀ n : ℕ, (∫ x, x^n ∂μ) = ∫ x, x^n ∂ν) (p : ℝ[X]) :
    (∫ x, p.eval x ∂μ) = ∫ x, p.eval x ∂ν := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    rw [integral_add (integrable_poly hμ p) (integrable_poly hμ q),
        integral_add (integrable_poly hν p) (integrable_poly hν q), hp, hq]
  | monomial n a =>
    simp only [Polynomial.eval_monomial, integral_const_mul, he n]

-- Approximate the square root of the test function on the common bounded support.
private theorem integral_unit_le_of_squares {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {R : ℝ}
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc (-R) R) (hν : ∀ᵐ x ∂ν, x ∈ Icc (-R) R)
    (hpoly : ∀ p : ℝ[X], (∫ x, p.eval x ^ 2 ∂μ) ≤ ∫ x, p.eval x ^ 2 ∂ν)
    {f : ℝ → ℝ} (hf : Continuous f) (hf01 : ∀ x, f x ∈ Icc (0:ℝ) 1) :
    (∫ x, f x ∂μ) ≤ ∫ x, f x ∂ν := by
  by_contra! h
  let m := μ.real univ + ν.real univ
  let w := (∫ x, f x ∂μ)-(∫ x, f x ∂ν)
  have hw : 0 < w := sub_pos.mpr h
  have hm : 0 ≤ m := add_nonneg measureReal_nonneg measureReal_nonneg
  let ε := min 1 (w/(6*(m+1)))
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε₁ : ε ≤ 1 := min_le_left _ _
  have hε₂ : ε ≤ w/(6*(m+1)) := min_le_right _ _
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn (-R) R _
    (continuous_sqrt.comp hf).continuousOn ε hε
  have hbound (x : ℝ) (hx : x ∈ Icc (-R) R) : |p.eval x ^ 2 - f x| ≤ 3*ε := by
    have hs : sqrt (f x) ≤ 1 := sqrt_le_one.mpr (hf01 x).2
    have hs₀ := sqrt_nonneg (f x)
    have h₀ : |p.eval x + sqrt (f x)| ≤ 3 := by
      have e : p.eval x + sqrt (f x) = (p.eval x - sqrt (f x)) + 2*sqrt (f x) := by ring
      rw [e]
      refine (abs_add_le ..).trans ?_
      rw [abs_of_nonneg (by positivity : 0 ≤ 2*sqrt (f x))]
      have hx' : |p.eval x - sqrt (f x)| < ε := hp x hx
      linarith
    calc
      _ = |(p.eval x - sqrt (f x))*(p.eval x + sqrt (f x))| := by
        congr 1
        nlinarith [sq_sqrt (hf01 x).1]
      _ ≤ ε * 3 := by
        rw [abs_mul]
        exact mul_le_mul (hp x hx).le h₀ (abs_nonneg _) hε.le
      _ = _ := mul_comm _ _
  have err (η : Measure ℝ) [IsFiniteMeasure η] (hη : ∀ᵐ x ∂η, x ∈ Icc (-R) R) :
      |(∫ x, p.eval x ^ 2 ∂η) - ∫ x, f x ∂η| ≤ 3*ε*η.real univ := by
    have hi {g : ℝ → ℝ} (hg : Continuous g) : Integrable g η := by
      rw [← Measure.restrict_eq_self_of_ae_mem hη]
      exact hg.integrableOn_Icc
    have hp' : Continuous (fun x : ℝ => p.eval x ^ 2) := p.continuous.pow 2
    rw [← integral_sub (hi hp') (hi hf)]
    change ‖∫ x, p.eval x ^ 2 - f x ∂η‖ ≤ _
    exact norm_integral_le_of_norm_le_const (hη.mono hbound)
  have h₁ := (abs_le.mp (err μ hμ)).1
  have h₂ := (abs_le.mp (err ν hν)).2
  have h₃ : w ≤ 3*ε*m := by
    dsimp [w,m]
    linarith [hpoly p]
  have h₄ : ε*(6*(m+1)) ≤ w := (le_div_iff₀ (by positivity)).mp hε₂
  nlinarith

-- Urysohn functions transfer the integral comparison to compact sets.
private theorem compact_le_of_squares {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {R : ℝ}
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc (-R) R) (hν : ∀ᵐ x ∂ν, x ∈ Icc (-R) R)
    (hpoly : ∀ p : ℝ[X], (∫ x, p.eval x ^ 2 ∂μ) ≤ ∫ x, p.eval x ^ 2 ∂ν)
    {K : Set ℝ} (hK : IsCompact K) : μ K ≤ ν K := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨V,hKV,hV,hVm⟩ := exists_isOpen_le_add K ν
    (ne_of_gt (ENNReal.coe_lt_coe.mpr hε))
  obtain ⟨f,hfK,_,hfV,hf01⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hK hV hKV
  have hfμ : Integrable f μ := by
    rw [← Measure.restrict_eq_self_of_ae_mem hμ]
    exact f.continuous.integrableOn_Icc
  have hfν : Integrable f ν := by
    rw [← Measure.restrict_eq_self_of_ae_mem hν]
    exact f.continuous.integrableOn_Icc
  have hi {s : Set ℝ} {η : Measure ℝ} [IsFiniteMeasure η] (hs : MeasurableSet s) :
      Integrable (s.indicator (1 : ℝ → ℝ)) η := (integrable_const _).indicator hs
  have hl (x : ℝ) : K.indicator (1 : ℝ → ℝ) x ≤ f x := by
    by_cases hx : x ∈ K
    · simp [hx, hfK hx]
    · simpa [hx] using (hf01 x).1
  have hr (x : ℝ) : f x ≤ V.indicator (1 : ℝ → ℝ) x := by
    by_cases hx : x ∈ V
    · simpa [hx] using (hf01 x).2
    · have hz := image_eq_zero_of_notMem_tsupport (show x ∉ tsupport f from fun h => hx (hfV h))
      simp [hx,hz]
  have H := calc
    μ.real K = ∫ x, K.indicator (1 : ℝ → ℝ) x ∂μ :=
      (integral_indicator_one hK.measurableSet).symm
    _ ≤ ∫ x, f x ∂μ := integral_mono (hi hK.measurableSet) hfμ hl
    _ ≤ ∫ x, f x ∂ν := integral_unit_le_of_squares hμ hν hpoly f.continuous hf01
    _ ≤ ∫ x, V.indicator (1 : ℝ → ℝ) x ∂ν := integral_mono hfν (hi hV.measurableSet) hr
    _ = ν.real V := integral_indicator_one hV.measurableSet
  exact ((ENNReal.toReal_le_toReal (measure_ne_top μ K) (measure_ne_top ν V)).mp H).trans hVm

open Filter
open scoped Topology

private theorem angular_singleton {d u : ℝ} (hu : 0 < u) (x : ℝ) :
    angleLaw d u {x} = 0 := by
  rw [angleLaw, Measure.map_apply (x_cont u).measurable (measurableSet_singleton x)]
  apply withDensity_absolutelyContinuous _ _
  rw [Measure.restrict_apply ((measurableSet_singleton x).preimage (x_cont u).measurable)]
  apply Set.Subsingleton.measure_zero
  intro t ht v hv
  exact (x_strictAnti hu).injOn ⟨ht.2.1.le,ht.2.2⟩ ⟨hv.2.1.le,hv.2.2⟩
    ((mem_singleton_iff.mp ht.1).trans (mem_singleton_iff.mp hv.1).symm)

private theorem canonical_no_atoms {d u : ℝ} (hd : d ≤ 2*u) :
    canonical d u = angleLaw d u := by
  simp [law, atomMass, not_lt.mpr hd]

private theorem negative_density_point {d a b : ℝ} (hb : 0 < b) (hba : b < a)
    (had : a < d) (hdb : d ≤ 2*b) :
    ∃ x ∈ Ioo 0 (2*sqrt b), a*density d a x < b*density d b x := by
  have ha := hb.trans hba
  have hd := ha.trans had
  have hda : d < 2*a := by linarith
  have hR : 2*sqrt b < 2*sqrt a := by
    exact mul_lt_mul_of_pos_left (sqrt_lt_sqrt hb.le hba) (by norm_num)
  rcases hdb.lt_or_eq with hdb | hdb
  · -- At `x^2 = 2*d`, the weighted density reduces to `u / (π * sqrt (4*u-2*d))`.
    let x := sqrt (2*d)
    have hx : 0 < x := by dsimp [x]; positivity
    have hxsq : x^2 = 2*d := sq_sqrt (by positivity)
    have hxR (u : ℝ) (hu : 0 < u) (hdu : d < 2*u) : x < 2*sqrt u := by
      apply (sq_lt_sq₀ hx.le (by positivity)).mp
      rw [hxsq, radius_sq hu.le]
      linarith
    have hdensity (u : ℝ) (hdu : d < 2*u) :
        u*density d u x = u / (π * sqrt (4*u-2*d)) := by
      have hrad : 0 < 4*u-2*d := by linarith
      have hs := sqrt_pos.mpr hrad
      have hden : d^2-(d-u)*(2*d) = (d/2)*(4*u-2*d) := by ring
      rw [density,hxsq,hden]
      let q := 4*u-2*d
      change u*(d/(2*π)*sqrt q/(d/2*q)) = u/(π*sqrt q)
      have hq : 0 < q := hrad
      have hsq := sq_sqrt hq.le
      have hs' : 0 < sqrt q := hs
      field_simp [hd.ne',pi_ne_zero,hq.ne',hs'.ne']
      rw [hsq]
    refine ⟨x,⟨hx,hxR b hb hdb⟩,?_⟩
    have hpa : 0 < 4*a-2*d := by linarith
    have hpb : 0 < 4*b-2*d := by linarith
    rw [hdensity a hda, hdensity b hdb, div_lt_div_iff₀
      (mul_pos pi_pos (sqrt_pos.mpr hpa)) (mul_pos pi_pos (sqrt_pos.mpr hpb))]
    have H : a*sqrt (4*b-2*d) < b*sqrt (4*a-2*d) := by
      apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
      rw [mul_pow,mul_pow,sq_sqrt hpa.le,sq_sqrt hpb.le]
      have hp : 0 < 2*(a-b)*(a*(d-b)+b*(d-a)) :=
        mul_pos (mul_pos (by norm_num) (sub_pos.mpr hba))
          (add_pos (mul_pos ha (sub_pos.mpr (hba.trans had))) (mul_pos hb (sub_pos.mpr had)))
      nlinarith
    simpa only [mul_assoc, mul_comm, mul_left_comm] using mul_lt_mul_of_pos_left H pi_pos
  · -- At the critical parameter, multiply by the square root that vanishes at the edge.
    let e := 2*sqrt b
    have he : 0 < e := by dsimp [e]; positivity
    have heA : e ∈ Ioo (-(2*sqrt a)) (2*sqrt a) := ⟨by linarith [sqrt_nonneg a],hR⟩
    let F (x : ℝ) := a*density d a x * sqrt (4*b-x^2)
    have hF : ContinuousAt F e :=
      (continuousAt_const.mul ((density_cont ha had).continuousAt
        (isOpen_Ioo.mem_nhds heA))).mul (by fun_prop)
    have hFe : F e = 0 := by
      simp [F, e, radius_sq hb.le]
    have hC : 0 < d/(2*π) := by positivity
    have H : ∀ᶠ x in 𝓝 e, F x < d/(2*π) ∧ 0 < x := by
      filter_upwards [hF.eventually_lt continuousAt_const (show F e < d/(2*π) by rwa [hFe]),
        Ioi_mem_nhds he] with x h₁ h₂
      exact ⟨h₁,h₂⟩
    obtain ⟨l,r,_,hr,hsub⟩ := exists_Icc_mem_subset_of_mem_nhds H
    obtain ⟨hl,hr'⟩ := Icc_mem_nhds_iff.mp hr
    have hlpos := (hsub (left_mem_Icc.mpr (hl.trans hr').le)).2
    have hls := (hsub (left_mem_Icc.mpr (hl.trans hr').le)).1
    have hrad : 0 < 4*b-l^2 := by
      have h : l^2 < e^2 := (sq_lt_sq₀ hlpos.le he.le).mpr hl
      rw [show e^2 = 4*b from radius_sq hb.le] at h
      exact sub_pos.mpr h
    have hD : d^2-(d-b)*l^2 = b*(4*b-l^2) := by rw [hdb]; ring
    have hB : b*density d b l * sqrt (4*b-l^2) = d/(2*π) := by
      rw [density,hD]
      let q := 4*b-l^2
      change b*(d/(2*π)*sqrt q/(b*q))*sqrt q = d/(2*π)
      have hq : 0 < q := hrad
      field_simp [hb.ne', hq.ne', pi_ne_zero]
      rw [sq_sqrt hq.le]
    refine ⟨l,⟨hlpos,hl⟩,?_⟩
    apply lt_of_mul_lt_mul_right (a := sqrt (4*b-l^2)) _ (sqrt_nonneg _)
    rw [hB]
    exact hls

private theorem negative_compact {d a b : ℝ} (hb : 0 < b) (hba : b < a) (had : a < d)
    (hda : d < 2*a) :
    ∃ K : Set ℝ, IsCompact K ∧ 0 ∉ K ∧
      a*(canonical d a).real K < b*(canonical d b).real K := by
  have ha := hb.trans hba
  have hbd := hba.trans had
  by_cases hb' : 2*b < d
  · let x := atomPoint d b
    have hx : 0 < x := div_pos (hb.trans hbd) (sqrt_pos.mpr (sub_pos.mpr hbd))
    refine ⟨{x},isCompact_singleton, by simpa only [mem_singleton_iff] using Ne.symm hx.ne',?_⟩
    rw [canonical_no_atoms hda.le, measureReal_def, angular_singleton ha, ENNReal.toReal_zero,
      mul_zero]
    have hatom : 0 < atomMass d b := by rw [atomMass, if_pos hb']; positivity
    have hc : (canonical d b).real {x} = atomMass d b := by
      rw [canonical, law]
      simp only [measureReal_def, Measure.add_apply, angular_singleton hb, zero_add,
        Measure.smul_apply, smul_eq_mul, x, Measure.dirac_apply' _ (measurableSet_singleton _),
        indicator_of_mem, mem_singleton_iff, ENNReal.toReal_mul]
      simp [show -atomPoint d b ≠ atomPoint d b by linarith [show 0 < atomPoint d b from hx],
        ENNReal.toReal_ofReal hatom.le]
    rw [hc]
    positivity
  · have hdb := le_of_not_gt hb'
    obtain ⟨x,hx,hlt⟩ := negative_density_point hb hba had hdb
    have hR : 2*sqrt b < 2*sqrt a :=
      mul_lt_mul_of_pos_left (sqrt_lt_sqrt hb.le hba) (by norm_num)
    have hxa : x ∈ Ioo (-(2*sqrt a)) (2*sqrt a) :=
      ⟨by linarith [hx.1, sqrt_nonneg a],hx.2.trans hR⟩
    have hxb : x ∈ Ioo (-(2*sqrt b)) (2*sqrt b) :=
      ⟨by linarith [hx.1, sqrt_nonneg b],hx.2⟩
    have hA := continuousAt_const (y := a) |>.mul
      ((density_cont ha had).continuousAt (isOpen_Ioo.mem_nhds hxa))
    have hB := continuousAt_const (y := b) |>.mul
      ((density_cont hb hbd).continuousAt (isOpen_Ioo.mem_nhds hxb))
    have hN : ∀ᶠ y in 𝓝 x, y ∈ Ioo 0 (2*sqrt b) ∧ a*density d a y < b*density d b y := by
      filter_upwards [show ∀ᶠ y in 𝓝 x, y ∈ Ioo 0 (2*sqrt b) from
        isOpen_Ioo.mem_nhds hx, hA.eventually_lt hB hlt] with _ hy hy'
      exact ⟨hy,hy'⟩
    obtain ⟨l,r,hxlr,hNlr,hsub⟩ := exists_Icc_mem_subset_of_mem_nhds hN
    obtain ⟨hl,hr⟩ := Icc_mem_nhds_iff.mp hNlr
    have hlr := hl.trans hr
    have hL := hsub (left_mem_Icc.mpr hlr.le)
    have hR' := hsub (right_mem_Icc.mpr hlr.le)
    have hcA : ContinuousOn (density d a) (Icc l r) :=
      (density_cont ha had).mono fun y hy =>
        ⟨by linarith [(hsub hy).1.1,sqrt_nonneg a],(hsub hy).1.2.trans hR⟩
    have hcB : ContinuousOn (density d b) (Icc l r) :=
      (density_cont hb hbd).mono fun y hy =>
        ⟨by linarith [(hsub hy).1.1,sqrt_nonneg b],(hsub hy).1.2⟩
    have hC : ContinuousOn (fun y => b*density d b y-a*density d a y) (Icc l r) :=
      (continuousOn_const.mul hcB).sub (continuousOn_const.mul hcA)
    have hI := intervalIntegral.integral_pos hlr hC
      (fun y hy => (sub_pos.mpr (hsub (Ioc_subset_Icc_self hy)).2).le)
      ⟨x,hxlr,sub_pos.mpr hlt⟩
    have hIa : IntervalIntegrable (fun y => a*density d a y) volume l r :=
      (continuousOn_const.mul hcA).intervalIntegrable_of_Icc hlr.le
    have hIb : IntervalIntegrable (fun y => b*density d b y) volume l r :=
      (continuousOn_const.mul hcB).intervalIntegrable_of_Icc hlr.le
    rw [intervalIntegral.integral_sub hIb hIa, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hI
    refine ⟨Icc l r,isCompact_Icc,fun h => hL.1.1.not_ge h.1,?_⟩
    rw [canonical_no_atoms hda.le, canonical_no_atoms hdb,
      law_density ha had (by linarith [sqrt_nonneg a,hL.1.1]) hlr.le (hR'.1.2.trans hR),
      law_density hb hbd (by linarith [sqrt_nonneg b,hL.1.1]) hlr.le hR'.1.2]
    exact sub_pos.mp hI

private theorem no_measure (d c : ℕ) (hc : 3 ≤ c) (hcd : c < d) :
    ¬ ∃ τ : Measure ℝ, IsFiniteMeasure τ ∧
      (∀ k : ℕ, Integrable (fun x : ℝ => x^k) τ) ∧
      (∀ k : ℕ, (∫ x : ℝ, x^(k+1) ∂τ) = postedMoment d c (k+1)) := by
  rintro ⟨τ,hτ,hiτ,hmτ⟩
  have : IsFiniteMeasure τ := hτ
  let D := (d : ℝ)
  let a := D-1
  let b := (c : ℝ)-1
  have hc' : (3 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hcd' : (c : ℝ) < (d : ℝ) := by exact_mod_cast hcd
  have hb : 0 < b := by dsimp [b]; linarith
  have hba : b < a := by dsimp [a,b,D]; linarith
  have ha := hb.trans hba
  have had : a < D := by dsimp [a]; linarith
  have hbd := hba.trans had
  have hda : D < 2*a := by dsimp [a,D]; linarith
  have hab : 0 < a-b := sub_pos.mpr hba
  let α := a/(a-b)
  let β := b/(a-b)
  have hα : 0 ≤ α := div_nonneg ha.le hab.le
  have hβ : 0 ≤ β := div_nonneg hb.le hab.le
  let A := ENNReal.ofReal α • canonical D a
  let B := ENNReal.ofReal β • canonical D b
  let δ := Measure.dirac (0:ℝ)
  let m := τ.real univ
  let M := ENNReal.ofReal m • δ
  have hm : 0 ≤ m := measureReal_nonneg
  have : IsFiniteMeasure (canonical D a) := canonical_finite ha had
  have : IsFiniteMeasure (canonical D b) := canonical_finite hb hbd
  have : IsFiniteMeasure A := ⟨by dsimp [A]; finiteness⟩
  have : IsFiniteMeasure B := ⟨by dsimp [B]; finiteness⟩
  have : IsFiniteMeasure M := ⟨by dsimp [M,δ]; finiteness⟩
  -- Balance the zeroth moments with atoms at the origin.
  let μ := B + τ + δ
  let ν := A + M
  have hI (n : ℕ) : Integrable (fun x : ℝ => x^n) A ∧ Integrable (fun x : ℝ => x^n) B ∧
      Integrable (fun x : ℝ => x^n) δ ∧ Integrable (fun x : ℝ => x^n) M := by
    have hδ : Integrable (fun x : ℝ => x^n) δ := integrable_dirac (by simp)
    exact ⟨(integrate_law ha had (by fun_prop)).smul_measure ENNReal.ofReal_ne_top,
      (integrate_law hb hbd (by fun_prop)).smul_measure ENNReal.ofReal_ne_top,
      hδ,hδ.smul_measure ENNReal.ofReal_ne_top⟩
  have hp (n : ℕ) : (∫ x, x^n ∂μ) = ∫ x, x^n ∂ν := by
    obtain ⟨hAa,hBb,hδ,hM⟩ := hI n
    change (∫ x, x^n ∂(B+τ+δ)) = ∫ x, x^n ∂(A+M)
    rw [integral_add_measure (hBb.add_measure (hiτ n)) hδ,
      integral_add_measure hBb (hiτ n), integral_add_measure hAa hM]
    simp only [A,B,M,δ,integral_smul_measure,ENNReal.toReal_ofReal hα,
      ENNReal.toReal_ofReal hβ,ENNReal.toReal_ofReal hm,smul_eq_mul,integral_dirac]
    cases n with
    | zero =>
      simp only [pow_zero, integral_const, smul_eq_mul, mul_one, law_mass ha had,
        law_mass hb hbd]
      change β+m+1 = α+m
      dsimp [α,β]
      field_simp [hab.ne']
      ring
    | succ n =>
      have he := (moments_invert d c hc hcd (n+1)).trans (hmτ n).symm
      change α*(∫ x, x^(n+1) ∂canonical D a) -
        β*(∫ x, x^(n+1) ∂canonical D b) - (0:ℝ)^(n+1) =
          ∫ x, x^(n+1) ∂τ at he
      simp only [zero_pow (Nat.succ_ne_zero n),sub_zero,add_zero,mul_zero] at he ⊢
      linarith
  have hSq (p : ℝ[X]) : (∫ x, p.eval x ^ 2 ∂B) ≤ ∫ x, p.eval x ^ 2 ∂ν := by
    have h := integral_poly_eq
      (fun n => ((hI n).2.1.add_measure (hiτ n)).add_measure (hI n).2.2.1)
      (fun n => (hI n).1.add_measure (hI n).2.2.2) hp (p^2)
    simp only [Polynomial.eval_pow] at h
    change (∫ x, p.eval x ^ 2 ∂(B + τ + δ)) = _ at h
    have int_sq (η : Measure ℝ) (hi : ∀ n : ℕ, Integrable (fun x : ℝ => x^n) η) :
        Integrable (fun x => p.eval x ^ 2) η := by
      simp_rw [← Polynomial.eval_pow]
      exact integrable_poly hi (p^2)
    have hIB := int_sq B (fun n => (hI n).2.1)
    have hIτ := int_sq τ hiτ
    have hIδ := int_sq δ (fun n => (hI n).2.2.1)
    rw [integral_add_measure (hIB.add_measure hIτ) hIδ, integral_add_measure hIB hIτ] at h
    have hτ' : 0 ≤ ∫ x, p.eval x ^ 2 ∂τ := integral_nonneg fun x => sq_nonneg _
    have hδ' : 0 ≤ ∫ x, p.eval x ^ 2 ∂δ := integral_nonneg fun x => sq_nonneg _
    linarith
  let R := 2*sqrt a+2*sqrt b+|atomPoint D a|+|atomPoint D b|
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hAB : ∀ᵐ x ∂A, x ∈ Icc (-R) R := by
    apply Measure.ae_smul_measure (canonical_bounded ?_ ?_)
    · dsimp [R]; linarith [sqrt_nonneg b,abs_nonneg (atomPoint D a),abs_nonneg (atomPoint D b)]
    · dsimp [R]; linarith [sqrt_nonneg a,sqrt_nonneg b,abs_nonneg (atomPoint D b)]
  have hBB : ∀ᵐ x ∂B, x ∈ Icc (-R) R := by
    apply Measure.ae_smul_measure (canonical_bounded ?_ ?_)
    · dsimp [R]; linarith [sqrt_nonneg a,abs_nonneg (atomPoint D a),abs_nonneg (atomPoint D b)]
    · dsimp [R]; linarith [sqrt_nonneg a,sqrt_nonneg b,abs_nonneg (atomPoint D a)]
  have hν : ∀ᵐ x ∂ν, x ∈ Icc (-R) R := by
    change ∀ᵐ x ∂(A+M), x ∈ Icc (-R) R
    rw [ae_add_measure_iff]
    refine ⟨hAB, Measure.ae_smul_measure ?_ _⟩
    change ∀ᵐ x ∂Measure.dirac (0:ℝ), x ∈ Icc (-R) R
    rw [ae_dirac_eq,Filter.eventually_pure]
    exact ⟨neg_nonpos.mpr hR,hR⟩
  obtain ⟨K,hK,hK0,hneg⟩ := negative_compact hb hba had hda
  have hle := compact_le_of_squares hBB hν hSq hK
  have hle' : B.real K ≤ ν.real K := ENNReal.toReal_mono (measure_ne_top ν K) hle
  have hδK : δ.real K = 0 := by
    simp [δ,measureReal_def,Measure.dirac_apply' _ hK.measurableSet,hK0]
  change B.real K ≤ (A+M).real K at hle'
  rw [measureReal_add_apply, show M.real K = 0 by simp [M,hδK], add_zero] at hle'
  simp only [A,B,measureReal_ennreal_smul_apply,ENNReal.toReal_ofReal hα,
    ENNReal.toReal_ofReal hβ] at hle'
  dsimp [α,β] at hle'
  have he (r s : ℝ) : r/(a-b)*s = r*s/(a-b) := by ring
  rw [he, he, div_le_div_iff_of_pos_right hab] at hle'
  exact hneg.not_ge hle'

end OMA.MomentInversion

theorem OMA.solution : type_of% @OMA.S_mo_258216.main := by
  constructor
  · intro d u hu hud
    exact ⟨OMA.MomentInversion.law_mass hu hud,
      fun _ _ => OMA.MomentInversion.law_density hu hud⟩
  · intro d c hc hcd
    exact ⟨OMA.MomentInversion.moments_invert d c hc hcd,
      OMA.MomentInversion.no_measure d c hc hcd⟩
