import OMAStatements.S_mo_384371

open OMA.S_mo_384371 Real Set MeasureTheory

namespace OMA.P_mo_384371

lemma affine {f : Polar → ℝ} {m v : ℝ} (hf : Integrable f area)
    (ht : Integrable (fun z => z.1 * f z) area) (hm : ∫ z, f z ∂area = m)
    (hv : ∫ z, z.1 * f z ∂area = v) (a b : ℝ) :
    Integrable (fun z => (a + b * z.1) * f z) area ∧
    (∫ z, (a + b * z.1) * f z ∂area) = a * m + b * v := by
  simp_rw [add_mul, mul_assoc]
  exact ⟨(hf.const_mul a).add (ht.const_mul b), by
    rw [integral_add (hf.const_mul a) (ht.const_mul b), integral_const_mul, integral_const_mul, hm, hv]⟩

lemma gibbs_pos {v : ℝ} (hv : 0 < v) (z : Polar) : 0 < gibbs v z := by
  unfold gibbs
  positivity

lemma log_gibbs {v : ℝ} (hv : 0 < v) (z : Polar) :
    log (gibbs v z) = -(log (2 * π * v) + (1 / v) * z.1) := by
  rw [gibbs, log_mul (by positivity) (exp_pos _).ne', one_div (2 * π * v), log_inv, log_exp]
  ring

lemma tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    -(x * log x) ≤ -log y * x + y - x ∧
    (-(x * log x) = -log y * x + y - x ↔ x = y) := by
  by_cases h : x = y
  · subst x
    constructor
    · ring_nf
      rfl
    · constructor <;> intro <;> first | rfl | ring
  have H := self_sub_one_lt_mul_log (div_nonneg hx hy.le)
    (show x / y ≠ 1 by simpa [div_eq_iff hy.ne'] using h)
  rcases eq_or_lt_of_le hx with rfl | hx
  · simp only [zero_mul, mul_zero, neg_zero, zero_add, sub_zero]
    exact ⟨hy.le, trivial⟩
  rw [log_div hx.ne' hy.ne'] at H
  have H' := mul_lt_mul_of_pos_right H hy
  rw [sub_mul, one_mul, mul_assoc (x / y), mul_comm (log x - log y),
    ← mul_assoc (x / y), div_mul_cancel₀ _ hy.ne', mul_comm x] at H'
  have hlt : -(x * log x) < -log y * x + y - x := by nlinarith
  exact ⟨hlt.le, ⟨fun e => (hlt.ne e).elim, fun e => (h e).elim⟩⟩

lemma moments {v : ℝ} (hv : 0 < v) :
    Integrable (gibbs v) area ∧ (∫ z, gibbs v z ∂area) = 1 ∧
    Integrable (fun z => z.1 * gibbs v z) area ∧ (∫ z, z.1 * gibbs v z ∂area) = v := by
  let c := 1 / (2 * π * v)
  let b := 1 / v
  have hb : 0 < b := by dsimp [b]; positivity
  have hC : (∫ _ : ℝ in Ioc 0 (2 * π), (1 : ℝ)) = 2 * π := by
    simp [setIntegral_const, volume_real_Ioc_of_le two_pi_pos.le]
  have h1 := integral_exp_mul_Ioi (a := -b) (by linarith) 0
  have h2 := integral_rpow_mul_exp_neg_mul_Ioi (a := 2) two_pos hb
  have hΓ : Gamma 2 = 1 := by simpa using Gamma_nat_eq_factorial 1
  norm_num [hΓ, ← neg_mul] at h2
  have i1 := (integrableOn_exp_mul_Ioi (a := -b) (by linarith) 0).const_mul c
  have i2 : IntegrableOn (fun x : ℝ => x * exp (-b * x)) (Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1)
      (by norm_num) one_pos hb
  have iC : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc 0 (2 * π)) :=
    (continuous_const.intervalIntegrable 0 (2 * π)).1
  have e0 : gibbs v = fun z => (c * exp (-b * z.1)) * (1 : ℝ) := by
    funext z
    rw [mul_one]
    rfl
  have e1 : (fun z : Polar => z.1 * gibbs v z) =
      fun z => (c * (z.1 * exp (-b * z.1))) * (1 : ℝ) := by
    funext z
    simp only [mul_one, gibbs, b, c, mul_left_comm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e0]
    exact i1.mul_prod iC
  · rw [e0, area, integral_prod_mul (fun x => c * exp (-b * x)) (fun _ => 1),
      integral_const_mul, hC, h1]
    simp only [mul_zero, exp_zero]
    dsimp [b, c]
    field_simp [hv.ne', pi_ne_zero] <;> ring
  · rw [e1]
    exact (i2.const_mul c).mul_prod iC
  · rw [e1, area, integral_prod_mul (fun x => c * (x * exp (-b * x))) (fun _ => 1),
      integral_const_mul, hC, h2]
    dsimp [b, c]
    field_simp [hv.ne', pi_ne_zero] <;> ring

lemma off_center {v : ℝ} (hv : 0 < v) (s a : ℝ) :
    Integrable (fun z => loss s a z * gibbs v z) area ∧
    (∫ z, loss s a z * gibbs v z ∂area) = s + (1 + s) * v := by
  obtain ⟨ig, mg, it, mt⟩ := moments hv
  obtain ⟨il, ml⟩ := affine ig it mg mt s (1 + s)
  let k := fun x : ℝ => side s * (side x * gibbs v (x, 0))
  let j := fun t : ℝ => cos (t - a)
  have ik : IntegrableOn k (Ioi 0) := by
    have i := (integrableOn_exp_mul_Ioi (a := -(1 / v)) (neg_neg_of_pos (one_div_pos.mpr hv)) 0).const_mul
      (1 / (2 * π * v))
    have it : IntegrableOn (fun x : ℝ => x * gibbs v (x, 0)) (Ioi 0) := by
      have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1)
        (by norm_num) one_pos (one_div_pos.mpr hv)
      simpa only [IntegrableOn, gibbs, Prod.fst, rpow_one, mul_left_comm] using this.const_mul (1 / (2 * π * v))
    apply Integrable.const_mul _ (side s)
    apply (i.add it).mono' (by dsimp [side, gibbs]; fun_prop)
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with x hx
    have hx' : 0 < x := hx
    have hh : side x ≤ 1 + x := by
      unfold side
      exact (sqrt_le_iff).2 ⟨by positivity, by linarith⟩
    change ‖side x * gibbs v (x, 0)‖ ≤ gibbs v (x, 0) + x * gibbs v (x, 0)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (show 0 ≤ side x from sqrt_nonneg _) (gibbs_pos hv _).le)]
    simpa [add_mul] using mul_le_mul_of_nonneg_right hh (gibbs_pos hv _).le
  have ij : IntegrableOn j (Ioc 0 (2 * π)) := by
    simpa [uIoc_of_le two_pi_pos.le] using
      (show Continuous j by dsimp [j]; fun_prop).intervalIntegrable 0 (2 * π) |>.1
  have mj : (∫ t in Ioc 0 (2 * π), j t) = 0 := by
    rw [← intervalIntegral.integral_of_le two_pi_pos.le]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => sin (t - a))
      (fun t _ => by simpa [j] using (hasDerivAt_id t |>.sub_const a).sin) (by
        exact (show Continuous j by dsimp [j]; fun_prop).intervalIntegrable _ _)]
    rw [show 2 * π - a = -a + 2 * π by ring, sin_add_two_pi, zero_sub, sub_self]
  have E : (fun z => loss s a z * gibbs v z) =
      fun z => (s + (1 + s) * z.1) * gibbs v z - k z.1 * j z.2 := by
    funext z
    simp only [loss, k, j]
    change _ = (s + (1 + s) * z.1) * gibbs v z -
      side s * (side z.1 * gibbs v z) * cos (z.2 - a)
    ring
  rw [E]
  refine ⟨il.sub (ik.mul_prod ij), ?_⟩
  rw [integral_sub il (ik.mul_prod ij), ml, area, integral_prod_mul, mj, mul_zero, sub_zero, mul_one]

end OMA.P_mo_384371

open OMA.P_mo_384371

theorem OMA.solution : type_of% @OMA.S_mo_384371.main := by
  have hd (r : ℝ) := (hasDerivAt_cosh r).sub_const 1
  have hh (r : ℝ) (hr : 0 ≤ r) : side (cosh r - 1) = sinh r := by
    simp only [side, show 1 + (cosh r - 1) = cosh r by ring,
      show cosh r ^ 2 - 1 = sinh r ^ 2 by linarith [cosh_sq_sub_sinh_sq r]]
    rw [sqrt_sq (sinh_nonneg_iff.mpr hr)]
  have hmono : StrictMonoOn (fun r : ℝ => cosh r - 1) (Ioi 0) := by
    intro x hx y hy hxy
    exact sub_lt_sub_right (cosh_strictMonoOn (mem_Ioi.mp hx).le (mem_Ioi.mp hy).le hxy) _
  have hj : BijOn (fun r : ℝ => cosh r - 1) (Ioi 0) (Ioi 0) := by
    refine ⟨fun r hr => sub_pos.mpr (one_lt_cosh.mpr (ne_of_gt (mem_Ioi.mp hr))), hmono.injOn, ?_⟩
    intro t ht
    have h : 1 < 1 + t := by linarith [mem_Ioi.mp ht]
    exact ⟨arcosh (1 + t), arcosh_pos h, by simp [cosh_arcosh h.le]⟩
  refine ⟨fun r hr => ⟨hh r hr, hd r⟩, hj, ?_, ?_, ?_, ?_⟩
  · intro g
    simpa only [hj.image_eq, smul_eq_mul] using
      integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi
        (fun r _ => (hd r).hasDerivWithinAt) hmono.monotoneOn g
  · intro r u hr hu θ a
    simp only [loss, Prod.fst, Prod.snd, hh r hr, hh u hu]
    ring
  · intro a z
    simp [loss, side]
  intro v hv
  obtain ⟨ig, mg, it, mt⟩ := moments hv
  have hs (s : ℝ) (hp : 0 < s) (a : ℝ) : v < ∫ z, loss s a z * gibbs v z ∂area := by
    rw [(off_center hv s a).2]
    nlinarith
  let A := log (2 * π * v)
  let b := 1 / v
  have bv : b * v = 1 := by dsimp [b]; field_simp
  have E : info (gibbs v) = fun z => (A + b * z.1) * gibbs v z := by
    funext z
    rw [info, log_gibbs hv]
    dsimp [A, b]
    ring
  obtain ⟨ie, me⟩ := affine ig it mg mt A b
  refine ⟨⟨Filter.Eventually.of_forall (fun z => (gibbs_pos hv z).le), ig, mg, it, mt,
    fun s hp a => ⟨(off_center hv s a).1, (hs s hp a).le⟩⟩, hs, E ▸ ie, ?_, ?_⟩
  · rw [E, me, bv, mul_one, add_comm]
  intro f ⟨hf, iF, mF, iT, mT, _⟩
  obtain ⟨iA, mA⟩ := affine iF iT mF mT A b
  let q := fun z => (A + b * z.1) * f z + gibbs v z - f z
  have iq : Integrable q area := (iA.add ig).sub iF
  have mq : (∫ z, q z ∂area) = 1 + A := by
    calc
      _ = (∫ z, ((fun w => (A + b * w.1) * f w) + gibbs v) z ∂area) -
          (∫ z, f z ∂area) := integral_sub (iA.add ig) iF
      _ = _ := by
        simp only [Pi.add_apply]
        rw [integral_add iA ig, mA, bv, mg, mF]
        ring
  have hq : ∀ᵐ z ∂area, info f z ≤ q z ∧ (info f z = q z ↔ f z = gibbs v z) := by
    filter_upwards [hf] with z hz
    simpa [info, log_gibbs hv, q, A, b] using tangent hz (gibbs_pos hv z)
  have im : AEMeasurable (info f) area :=
    (iF.aestronglyMeasurable.aemeasurable.mul (iF.aestronglyMeasurable.aemeasurable.log)).neg
  refine ⟨(iq.norm).mono' (im.max aemeasurable_const).aestronglyMeasurable ?_, fun hi => ?_⟩
  · filter_upwards [hq] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (hz.1.trans (le_abs_self _)) (abs_nonneg _)
  · have hle : info f ≤ᵐ[area] q := hq.mono fun _ h => h.1
    rw [← mq]
    exact ⟨integral_mono_ae hi iq hle, (integral_eq_iff_of_ae_le hi iq hle).trans
      ⟨fun h => by filter_upwards [h, hq] with z he hz using hz.2.mp he,
       fun h => by filter_upwards [h, hq] with z he hz using hz.2.mpr he⟩⟩
