import OMAStatements.S_mo_293635
open OMA.S_mo_293635 Set MeasureTheory Real

private lemma weak (n : ℕ) {e : ℝ} (he : 0 < e) (he1 : e < 1)
    (ψ ψ' : ℝ → ℝ) (hd : ∀ r, HasDerivAt ψ (ψ' r) r) (hc : Continuous ψ') (h1 : ψ 1 = 0) :
    pairing n (fun _ => force n e) (fun _ => OMA.S_mo_293635.inner n e) (fun _ => OMA.S_mo_293635.inner n e) ψ ψ' 0 e +
    pairing n (fun _ => 0) (OMA.S_mo_293635.slope n) (tang n) ψ ψ' e 1 = 0 := by
  have hψ : Continuous ψ := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  let P := fun r : ℝ => r^(n+1) * (OMA.S_mo_293635.inner n e - force n e)
  let R := fun r : ℝ => -((n+1 : ℝ) * r⁻¹) - r^(n+1)
  have hjump : P e = R e := by
    unfold P R OMA.S_mo_293635.inner force
    rw [pow_succ e (n+1)]
    field_simp
    ring
  unfold pairing
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => P r * ψ r)
    (by
      intro r _
      convert ((((hasDerivAt_id' r).pow (n+1)).mul_const (OMA.S_mo_293635.inner n e - force n e)).mul
        (hd r)) using 1 <;> first | rfl | (simp; ring))
    (by apply Continuous.intervalIntegrable; fun_prop)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => R r * ψ r)
    (by
      intro r hr
      rw [uIcc_of_le he1.le] at hr
      have hr0 := he.trans_le hr.1
      have hR := ((((hasDerivAt_id' r).inv hr0.ne').const_mul (n+1:ℝ)).neg.sub
        ((hasDerivAt_id' r).pow (n+1)))
      convert hR.mul (hd r) using 1 <;> first | rfl | skip
      simp only [Pi.neg_apply, Pi.sub_apply, Pi.inv_apply, Pi.pow_apply, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel,
        OMA.S_mo_293635.slope, tang, sub_zero]
      rw [pow_succ r (n+1),pow_succ r n]
      field_simp
      ring)
    (by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le he1.le]
      exact continuousOn_of_forall_continuousAt fun r hr => by
        have hr0 := he.trans_le hr.1
        unfold OMA.S_mo_293635.slope tang
        fun_prop (disch := positivity))]
  have hp : P 0 = 0 := by simp [P]
  rw [hjump,hp,h1]
  ring

private lemma output (n : ℕ) {e : ℝ} (he : 0 < e) (he1 : e < 1) :
    -log e - 1 ≤ ∫ r in e..1, tang n r * r^(n+1) := by
  have h0 : 0 ∉ uIcc e 1 := by rw [uIcc_of_le he1.le]; exact fun h => he.not_ge h.1
  have hi : IntervalIntegrable (fun r : ℝ => r⁻¹) volume e 1 :=
    (continuousOn_id.inv₀ (fun _ h => by rintro rfl; exact h0 h)).intervalIntegrable
  have hh : (∫ r in e..1, tang n r * r^(n+1)) = ∫ r in e..1, r⁻¹ - r^(n+1) := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le he1.le] at hr
    have hr0 := he.trans_le hr.1
    simp only [tang]
    rw [pow_succ r (n+1)]
    field_simp
  rw [hh,intervalIntegral.integral_sub hi (by apply Continuous.intervalIntegrable; fun_prop),
    integral_inv h0, integral_pow, one_div, log_inv, one_pow]
  have h : (1-e^(n+1+1))/((↑(n+1):ℝ)+1) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [show 0 ≤ e^(n+1+1) by positivity, Nat.cast_nonneg (α := ℝ) (n+1)]
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_293635.main := by
  intro n C
  let e := exp (-(|C|+2))
  have he : 0 < e := exp_pos _
  have he1 : e < 1 := exp_lt_one_iff.mpr (by linarith [abs_nonneg C])
  refine ⟨e,he,he1,?_,?_,?_,weak n he he1,?_,?_,?_⟩
  · unfold OMA.S_mo_293635.inner outer
    rw [pow_succ e (n+1)]
    field_simp
  · simp [outer]
  · intro r hr
    constructor
    · convert ((((hasDerivAt_id' r).pow (n+1)).inv (by change r^(n+1) ≠ 0; positivity)).sub (hasDerivAt_id' r)) using 1 <;>
        first | rfl | skip
      simp only [OMA.S_mo_293635.slope,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,Pi.pow_apply]
      rw [pow_succ r (n+1), pow_succ r n]
      field_simp
    · unfold outer tang
      rw [pow_succ r (n+1)]
      field_simp
  · rw [intervalIntegral.integral_const_mul, integral_pow]
    simp only [force,Nat.cast_add,Nat.cast_one,zero_pow (by omega : n+1+1 ≠ 0),sub_zero]
    field_simp
    ring
  · intro r hr t ht
    have hr0 := he.trans_le hr.1
    have ha : 0 ≤ -OMA.S_mo_293635.slope n r - tang n r := by
      unfold OMA.S_mo_293635.slope tang
      rw [add_div,one_div]
      linarith [show 0 ≤ (n:ℝ) / r^(n+2) by positivity]
    have hb : 0 ≤ -OMA.S_mo_293635.slope n r + tang n r := by
      unfold OMA.S_mo_293635.slope tang
      linarith [show 0 ≤ ((n:ℝ)+1) / r^(n+2) by positivity,
        show 0 ≤ (r^(n+2))⁻¹ by positivity]
    linarith [mul_nonneg ht.1 (mul_nonneg ha hb)]
  · apply lt_of_lt_of_le _ (output n he he1)
    unfold e
    rw [log_exp]
    linarith [le_abs_self C]



