import OMAStatements.S_mo_45390

open Filter Asymptotics OMA.S_mo_45390
open scoped Asymptotics BigOperators

private theorem exp_rate_littleO {p q : ℝ} (h : p < q) :
    (fun x => Real.exp (p * x)) =o[atTop] (fun x => Real.exp (q * x)) := by
  apply isLittleO_of_tendsto (fun x hx => (Real.exp_ne_zero _ hx).elim)
  have ht := Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (sub_neg.mpr h)).mpr
    (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop))
  simpa [Function.comp_def, ← Real.exp_sub, sub_mul] using ht

theorem OMA.solution : type_of% @OMA.S_mo_45390.main := by
  intro a b ha hb h c hc hcb
  let g (x : ℝ) := Real.exp (c * x)
  have hadd : delayed (fun x => Real.exp x + g x) = delayed Real.exp + delayed g := by
    funext x
    have hg (k : ℕ) : ContDiffAt ℝ k g 0 :=
      (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffAt
    unfold delayed
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [show (fun x => Real.exp x + g x) = Real.exp + g from rfl,
      iteratedDeriv_add Real.contDiff_exp.contDiffAt (hg k), add_mul]
  have hbound : ∀ᶠ x : ℝ in atTop, ‖delayed g x‖ ≤ ‖Real.exp (c * x)‖ := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    have hformula : delayed g x =
        ∑ k ∈ Finset.range ⌈x⌉₊, (c * (x - k)) ^ k / k.factorial := by
      unfold delayed
      apply Finset.sum_congr rfl
      intro k _
      simp [g, iteratedDeriv_exp_const_mul, mul_pow, mul_div_assoc]
    rw [hformula, Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_of_nonneg]
    · refine le_trans ?_ (Real.sum_le_exp_of_nonneg (mul_nonneg hc.le hx) ⌈x⌉₊)
      apply Finset.sum_le_sum
      intro k hk
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀
        (mul_nonneg hc.le (sub_nonneg.mpr (Nat.lt_ceil.mp (Finset.mem_range.mp hk)).le))
        (mul_le_mul_of_nonneg_left (sub_le_self _ (Nat.cast_nonneg _)) hc.le) _) (by positivity)
    · apply Finset.sum_nonneg
      intro k hk
      have hk' := Nat.lt_ceil.mp (Finset.mem_range.mp hk)
      exact div_nonneg (pow_nonneg (mul_nonneg hc.le (sub_nonneg.mpr hk'.le)) _) (by positivity)
  have hsmall : delayed g =o[atTop] (fun x => a * Real.exp (b * x)) := by
    have hrate := (exp_rate_littleO ((lt_min_iff.mp hcb).1)).const_mul_right ha.ne'
    apply IsLittleO.of_bound
    intro ε hε
    filter_upwards [hbound, hrate.bound hε] with x hx h'x
    exact hx.trans h'x
  have htail : (fun x => a * g (b * x)) =o[atTop] (fun x => a * Real.exp (b * x)) := by
    have hrate : c * b < b := by nlinarith [(lt_min_iff.mp hcb).2]
    simpa [g, mul_assoc] using
      ((exp_rate_littleO hrate).const_mul_left a).const_mul_right ha.ne'
  have hleft := h.add_isLittleO hsmall
  rw [← hadd] at hleft
  have hrefl : (fun x => a * Real.exp (b * x)) ~[atTop]
      (fun x => a * Real.exp (b * x)) := IsEquivalent.refl
  have hright := hrefl.add_isLittleO htail
  simpa only [Pi.add_def, ← mul_add, g] using hleft.trans hright.symm
