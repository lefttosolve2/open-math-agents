import OMAStatements.S_mo_410402
import Mathlib

namespace OMA.P410402

open Set Real MeasureTheory

noncomputable def w (M : ℕ) (y : ℝ) : ℝ := 1 - (2*y - 1)^(2*M+2)
noncomputable def v (M : ℕ) (y : ℝ) : ℝ := y - (2*y - 1)^(2*M+3) / (2*(2*(M:ℝ)+3))
noncomputable def f (M : ℕ) (y : ℝ) : ℝ := (4*(M:ℝ)+4)*(2*y - 1)^(2*M+1)
noncomputable def Ph (M : ℕ) (y : ℝ) : ℝ :=
  (y - 1) - ((2*y-1)^(2*M+3) - 1)/(2*(2*(M:ℝ)+3))

theorem hasDerivAt_pow_aux (n : ℕ) (y : ℝ) :
    HasDerivAt (fun y : ℝ => (2*y - 1)^(n+1)) (2*((n:ℝ)+1)*(2*y-1)^n) y := by
  have h1 : HasDerivAt (fun y : ℝ => 2*y - 1) 2 y := by
    simpa using ((hasDerivAt_id y).const_mul (2:ℝ)).sub_const 1
  refine (h1.fun_pow (n+1)).congr_deriv ?_
  rw [Nat.add_sub_cancel]; push_cast; ring

theorem hasDerivAt_pow_div (n : ℕ) (c : ℝ) (hc : c = 2*((n:ℝ)+1)) (y : ℝ) :
    HasDerivAt (fun y : ℝ => (2*y - 1)^(n+1) / c) ((2*y-1)^n) y := by
  have hc0 : c ≠ 0 := by rw [hc]; positivity
  refine ((hasDerivAt_pow_aux n y).div_const c).congr_deriv ?_
  rw [div_eq_iff hc0, hc]; ring

theorem hasDerivAt_w (M : ℕ) (y : ℝ) : HasDerivAt (w M) (-(f M y)) y := by
  refine ((hasDerivAt_pow_aux (2*M+1) y).const_sub 1).congr_deriv ?_
  simp only [f]; push_cast; ring

theorem hasDerivAt_v (M : ℕ) (y : ℝ) : HasDerivAt (v M) (w M y) y := by
  refine ((hasDerivAt_id y).sub
    (hasDerivAt_pow_div (2*M+2) (2*(2*(M:ℝ)+3)) (by push_cast; ring) y)).congr_deriv ?_
  simp only [w]

theorem hasDerivAt_Ph (M : ℕ) (y : ℝ) : HasDerivAt (Ph M) (w M y) y := by
  have h0 : HasDerivAt (fun y : ℝ => ((2*y - 1)^(2*M+2+1) - 1) / (2*(2*(M:ℝ)+3)))
      ((2*y-1)^(2*M+2)) y := by
    have h := (hasDerivAt_pow_div (2*M+2) (2*(2*(M:ℝ)+3)) (by push_cast; ring) y).sub_const
      (1 / (2*(2*(M:ℝ)+3)))
    have e : (fun y : ℝ => ((2*y - 1)^(2*M+2+1) - 1) / (2*(2*(M:ℝ)+3)))
        = fun y : ℝ => (2*y - 1)^(2*M+2+1) / (2*(2*(M:ℝ)+3)) - 1 / (2*(2*(M:ℝ)+3)) := by
      funext y; rw [sub_div]
    rw [e]; exact h
  refine (((hasDerivAt_id y).sub_const 1).sub h0).congr_deriv ?_
  simp only [w]

theorem w_zero (M : ℕ) : w M 0 = 0 := by
  have h : ((-1:ℝ))^(2*M+2) = 1 := Even.neg_one_pow ⟨M+1, by ring⟩
  simp only [w, mul_zero, zero_sub, h, sub_self]

theorem w_one (M : ℕ) : w M 1 = 0 := by
  have h : (2*(1:ℝ) - 1) = 1 := by norm_num
  simp only [w, h, one_pow, sub_self]

theorem Ph_one (M : ℕ) : Ph M 1 = 0 := by
  have h : (2*(1:ℝ) - 1) = 1 := by norm_num
  simp only [Ph, h, one_pow, sub_self, zero_div]

theorem cont_w (M : ℕ) : Continuous (w M) := by unfold w; fun_prop
theorem cont_f (M : ℕ) : Continuous (f M) := by unfold f; fun_prop
theorem cont_Ph (M : ℕ) : Continuous (Ph M) := by unfold Ph; fun_prop

theorem contDiff_v (M : ℕ) : ContDiff ℝ 2 (v M) := by unfold v; fun_prop
theorem contDiff_f (M : ℕ) : ContDiff ℝ 1 (f M) := by unfold f; fun_prop
theorem contDiff_Ph (M : ℕ) : ContDiff ℝ 1 (Ph M) := by unfold Ph; fun_prop

theorem deriv_v (M : ℕ) : deriv (v M) = w M := by
  funext y; exact (hasDerivAt_v M y).deriv

theorem integral_f (M : ℕ) : ∫ s in (0:ℝ)..1, f M s = 0 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun y _ => hasDerivAt_w M y) ((cont_f M).neg.intervalIntegrable _ _)
  rw [intervalIntegral.integral_neg, w_zero, w_one, sub_zero] at h
  exact neg_eq_zero.mp h

theorem integral_even_pow (n : ℕ) :
    ∫ y in (0:ℝ)..1, (2*y-1)^(2*n) = 1/(2*(n:ℝ)+1) := by
  have hd : ∀ y ∈ uIcc (0:ℝ) 1,
      HasDerivAt (fun y : ℝ => (2*y-1)^(2*n+1)/(2*(2*(n:ℝ)+1))) ((2*y-1)^(2*n)) y := by
    intro y _
    exact hasDerivAt_pow_div (2*n) (2*(2*(n:ℝ)+1)) (by push_cast; ring) y
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have h1 : ((-1:ℝ))^(2*n+1) = -1 := Odd.neg_one_pow ⟨n, rfl⟩
  have h2 : (2*(1:ℝ) - 1) = 1 := by norm_num
  have h3 : (2*(0:ℝ) - 1) = -1 := by norm_num
  have hne : (2*(n:ℝ)+1) ≠ 0 := by positivity
  rw [h2, h3, h1, one_pow]
  field_simp; ring

theorem integral_w_sq (M : ℕ) :
    ∫ y in (0:ℝ)..1, (w M y)^2 = 1 - 2/(2*(M:ℝ)+3) + 1/(4*(M:ℝ)+5) := by
  have hd : ∀ y ∈ uIcc (0:ℝ) 1,
      HasDerivAt (fun y : ℝ => id y - 2 * ((2*y-1)^(2*M+2+1)/(2*(2*(M:ℝ)+3)))
        + (2*y-1)^(4*M+4+1)/(2*(4*(M:ℝ)+5))) ((w M y)^2) y := by
    intro y _
    refine (((hasDerivAt_id y).sub
      ((hasDerivAt_pow_div (2*M+2) (2*(2*(M:ℝ)+3)) (by push_cast; ring) y).const_mul 2)).add
      (hasDerivAt_pow_div (4*M+4) (2*(4*(M:ℝ)+5)) (by push_cast; ring) y)).congr_deriv ?_
    simp only [w]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((cont_w M).pow 2).intervalIntegrable _ _)]
  have h1 : ((-1:ℝ))^(2*M+2+1) = -1 := Odd.neg_one_pow ⟨M+1, by ring⟩
  have h1' : ((-1:ℝ))^(4*M+4+1) = -1 := Odd.neg_one_pow ⟨2*M+2, by ring⟩
  have h2 : (2*(1:ℝ) - 1) = 1 := by norm_num
  have h3 : (2*(0:ℝ) - 1) = -1 := by norm_num
  have hne : (2*(M:ℝ)+3) ≠ 0 := by positivity
  have hne' : (4*(M:ℝ)+5) ≠ 0 := by positivity
  simp only [h2, h3, h1, h1', one_pow, id]
  field_simp; ring

theorem integral_w_sq_ge (M : ℕ) : 1/3 ≤ ∫ y in (0:ℝ)..1, (w M y)^2 := by
  rw [integral_w_sq]
  have hM : (0:ℝ) ≤ M := Nat.cast_nonneg M
  have h1 : 2/(2*(M:ℝ)+3) ≤ 2/3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have h2 : 0 ≤ 1/(4*(M:ℝ)+5) := by positivity
  linarith

theorem area_eq : OMA.S_mo_410402.area =
    (volume : Measure (ℝ × ℝ)).restrict (Icc (-1:ℝ) 1 ×ˢ Icc (0:ℝ) 1) := by
  unfold OMA.S_mo_410402.area
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]

theorem integrable_area {F : ℝ × ℝ → ℝ} (hF : Continuous F) :
    Integrable F OMA.S_mo_410402.area := by
  rw [area_eq]
  exact hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

theorem integral_area {F : ℝ × ℝ → ℝ} (hF : Continuous F) :
    ∫ z, F z ∂OMA.S_mo_410402.area = ∫ x in Icc (-1:ℝ) 1, ∫ y in (0:ℝ)..1, F (x, y) := by
  have hi := integrable_area hF
  unfold OMA.S_mo_410402.area at hi ⊢
  rw [integral_prod F hi]
  congr 1
  funext x
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

theorem integral_area_snd {G : ℝ → ℝ} (hG : Continuous G) :
    ∫ z, G z.2 ∂OMA.S_mo_410402.area = 2 * ∫ y in (0:ℝ)..1, G y := by
  rw [integral_area (F := fun z : ℝ × ℝ => G z.2) (hG.comp continuous_snd)]
  show ∫ _x in Icc (-1:ℝ) 1, ∫ y in (0:ℝ)..1, G y = _
  rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul]
  norm_num

theorem cauchy_schwarz {μ : Measure (ℝ × ℝ)} {a b : ℝ × ℝ → ℝ}
    (ha : Integrable (fun z => a z ^ 2) μ) (hb : Integrable (fun z => b z ^ 2) μ)
    (hab : Integrable (fun z => a z * b z) μ) :
    |∫ z, a z * b z ∂μ| ≤ Real.sqrt (∫ z, a z ^ 2 ∂μ) * Real.sqrt (∫ z, b z ^ 2 ∂μ) := by
  have hA : 0 ≤ ∫ z, a z ^ 2 ∂μ := integral_nonneg (fun z => sq_nonneg _)
  have key : ∀ t : ℝ, 0 ≤ (∫ z, b z ^ 2 ∂μ) * (t * t) + (2 * ∫ z, a z * b z ∂μ) * t
      + ∫ z, a z ^ 2 ∂μ := by
    intro t
    have h1 : 0 ≤ ∫ z, (a z + t * b z) ^ 2 ∂μ := integral_nonneg (fun z => sq_nonneg _)
    have h2 : ∫ z, (a z + t * b z) ^ 2 ∂μ
        = ∫ z, (a z ^ 2 + (2 * t) * (a z * b z)) + (t * t) * b z ^ 2 ∂μ := by
      congr 1; funext z; ring
    have i1 : Integrable (fun z => a z ^ 2 + (2 * t) * (a z * b z)) μ :=
      ha.add (hab.const_mul _)
    have i2 : Integrable (fun z => (t * t) * b z ^ 2) μ := hb.const_mul _
    have i3 : Integrable (fun z => (2 * t) * (a z * b z)) μ := hab.const_mul _
    rw [h2, integral_add i1 i2, integral_add ha i3, integral_const_mul,
      integral_const_mul] at h1
    linarith
  have hdisc := discrim_le_zero key
  rw [discrim] at hdisc
  rw [← Real.sqrt_mul hA]
  apply Real.abs_le_sqrt
  nlinarith

theorem partA (M : ℕ) (φ : ℝ × ℝ → ℝ) (hφ : OMA.S_mo_410402.Test φ)
    (h0 : ∀ x : ℝ, φ (x, 0) = 0) :
    |∫ z, f M z.2 * φ z ∂OMA.S_mo_410402.area|
      ≤ Real.sqrt (2/(4*(M:ℝ)+5)) * OMA.S_mo_410402.size (OMA.S_mo_410402.vertical φ) := by
  obtain ⟨hC, -, h1⟩ := hφ
  have hvc : Continuous (OMA.S_mo_410402.vertical φ) := by
    unfold OMA.S_mo_410402.vertical
    exact (hC.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hφc : Continuous φ := hC.continuous
  have hfc : Continuous (f M) := cont_f M
  have hwc : Continuous (w M) := cont_w M
  have hd : ∀ x y : ℝ,
      HasDerivAt (fun y => φ (x, y)) (OMA.S_mo_410402.vertical φ (x, y)) y := by
    intro x y
    exact ((hC.differentiable (by norm_num)) (x, y)).hasFDerivAt.comp_hasDerivAt y
      ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
  have hx : ∀ x : ℝ, ∫ y in (0:ℝ)..1, f M y * φ (x, y)
      = ∫ y in (0:ℝ)..1, (w M y - 1) * OMA.S_mo_410402.vertical φ (x, y) := by
    intro x
    have hvx : Continuous (fun y : ℝ => OMA.S_mo_410402.vertical φ (x, y)) :=
      hvc.comp (Continuous.prodMk_right x)
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1)
      (u := w M) (u' := fun y => -(f M y)) (v := fun y => φ (x, y))
      (v' := fun y => OMA.S_mo_410402.vertical φ (x, y))
      (fun y _ => hasDerivAt_w M y) (fun y _ => hd x y)
      (hfc.neg.intervalIntegrable _ _) (hvx.intervalIntegrable _ _)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (fun y _ => hd x y) (hvx.intervalIntegrable _ _)
    simp only [h1, h0, sub_zero] at hftc
    simp only [w_zero, w_one, zero_mul, sub_zero, neg_mul, intervalIntegral.integral_neg,
      zero_sub, neg_neg] at hibp
    have hsub : ∫ y in (0:ℝ)..1, (w M y - 1) * OMA.S_mo_410402.vertical φ (x, y)
        = (∫ y in (0:ℝ)..1, w M y * OMA.S_mo_410402.vertical φ (x, y))
          - ∫ y in (0:ℝ)..1, OMA.S_mo_410402.vertical φ (x, y) := by
      have i1 : IntervalIntegrable
          (fun y : ℝ => w M y * OMA.S_mo_410402.vertical φ (x, y)) volume 0 1 :=
        (hwc.mul hvx).intervalIntegrable _ _
      rw [← intervalIntegral.integral_sub i1 (hvx.intervalIntegrable _ _)]
      congr 1; funext y; ring
    rw [hsub, hibp, hftc, sub_zero]
  have hL : ∫ z, f M z.2 * φ z ∂OMA.S_mo_410402.area
      = ∫ z, (w M z.2 - 1) * OMA.S_mo_410402.vertical φ z ∂OMA.S_mo_410402.area := by
    rw [integral_area (F := fun z : ℝ × ℝ => f M z.2 * φ z)
        ((hfc.comp continuous_snd).mul hφc),
      integral_area (F := fun z : ℝ × ℝ => (w M z.2 - 1) * OMA.S_mo_410402.vertical φ z)
        (((hwc.comp continuous_snd).sub continuous_const).mul hvc)]
    congr 1; funext x; exact hx x
  rw [hL]
  have hcs := cauchy_schwarz (μ := OMA.S_mo_410402.area) (a := fun z : ℝ × ℝ => w M z.2 - 1)
    (b := OMA.S_mo_410402.vertical φ)
    (integrable_area (((hwc.comp continuous_snd).sub continuous_const).pow 2))
    (integrable_area (hvc.pow 2))
    (integrable_area (((hwc.comp continuous_snd).sub continuous_const).mul hvc))
  have hI : ∫ z : ℝ × ℝ, (w M z.2 - 1)^2 ∂OMA.S_mo_410402.area = 2/(4*(M:ℝ)+5) := by
    rw [integral_area_snd (G := fun y => (w M y - 1)^2) ((hwc.sub continuous_const).pow 2)]
    have e : ∀ y : ℝ, (w M y - 1)^2 = (2*y-1)^(2*(2*M+2)) := by
      intro y; simp only [w]; ring
    simp only [e]
    rw [integral_even_pow]
    have hne : (4*(M:ℝ)+5) ≠ 0 := by positivity
    push_cast; field_simp; ring
  rw [hI] at hcs
  exact hcs

theorem partB (M : ℕ) (gx gy : ℝ × ℝ → ℝ)
    (hL : OMA.S_mo_410402.LowerEquation (f M) gx gy) :
    Real.sqrt (2/3) ≤ OMA.S_mo_410402.size gy := by
  obtain ⟨-, hgy, heq⟩ := hL
  have hwc : Continuous (w M) := cont_w M
  have hfc : Continuous (f M) := cont_f M
  have hPc : Continuous (Ph M) := cont_Ph M
  have hws : Continuous (fun z : ℝ × ℝ => w M z.2) := hwc.comp continuous_snd
  have hfd : ∀ z : ℝ × ℝ, HasFDerivAt (fun z : ℝ × ℝ => Ph M z.2)
      (w M z.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
    intro z
    exact (hasDerivAt_Ph M z.2).comp_hasFDerivAt z hasFDerivAt_snd
  have hT : OMA.S_mo_410402.Test (fun z : ℝ × ℝ => Ph M z.2) := by
    refine ⟨(contDiff_Ph M).comp contDiff_snd, fun x s => rfl, fun x => Ph_one M⟩
  have hhor : ∀ z : ℝ × ℝ,
      OMA.S_mo_410402.horizontal (fun z : ℝ × ℝ => Ph M z.2) z = 0 := by
    intro z; unfold OMA.S_mo_410402.horizontal; rw [(hfd z).fderiv]; simp
  have hver : ∀ z : ℝ × ℝ,
      OMA.S_mo_410402.vertical (fun z : ℝ × ℝ => Ph M z.2) z = w M z.2 := by
    intro z; unfold OMA.S_mo_410402.vertical; rw [(hfd z).fderiv]; simp
  have h := heq _ hT
  simp only [hhor, hver, mul_zero, zero_add] at h
  have e1 : ∫ y in (0:ℝ)..1, f M y * Ph M y = ∫ y in (0:ℝ)..1, (w M y)^2 := by
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1)
      (u := Ph M) (u' := w M) (v := w M) (v' := fun y => -(f M y))
      (fun y _ => hasDerivAt_Ph M y) (fun y _ => hasDerivAt_w M y)
      (hwc.intervalIntegrable _ _) (hfc.neg.intervalIntegrable _ _)
    simp only [w_zero, w_one, mul_zero, sub_zero, zero_sub, mul_neg,
      intervalIntegral.integral_neg, neg_inj] at hibp
    have e2 : ∫ y in (0:ℝ)..1, f M y * Ph M y = ∫ y in (0:ℝ)..1, Ph M y * f M y := by
      congr 1; funext y; ring
    have e3 : ∫ y in (0:ℝ)..1, (w M y)^2 = ∫ y in (0:ℝ)..1, w M y * w M y := by
      congr 1; funext y; ring
    rw [e2, e3, hibp]
  have hA : ∫ z : ℝ × ℝ, (w M z.2)^2 ∂OMA.S_mo_410402.area
      = 2 * ∫ y in (0:ℝ)..1, (w M y)^2 :=
    integral_area_snd (G := fun y => (w M y)^2) (hwc.pow 2)
  have hR : ∫ z : ℝ × ℝ, f M z.2 * Ph M z.2 ∂OMA.S_mo_410402.area
      = 2 * ∫ y in (0:ℝ)..1, (w M y)^2 := by
    rw [integral_area_snd (G := fun y => f M y * Ph M y) (hfc.mul hPc), e1]
  have hW := integral_w_sq_ge M
  have hgy2 : Integrable (fun z => gy z ^ 2) OMA.S_mo_410402.area := hgy.integrable_sq
  have hw2 : Integrable (fun z : ℝ × ℝ => (w M z.2)^2) OMA.S_mo_410402.area :=
    integrable_area (hws.pow 2)
  have hwL : MemLp (fun z : ℝ × ℝ => w M z.2) 2 OMA.S_mo_410402.area :=
    (memLp_two_iff_integrable_sq hws.aestronglyMeasurable).2 hw2
  have hmul : Integrable (fun z => gy z * w M z.2) OMA.S_mo_410402.area :=
    hgy.integrable_mul hwL
  have hcs := cauchy_schwarz (μ := OMA.S_mo_410402.area) (a := gy)
    (b := fun z : ℝ × ℝ => w M z.2) hgy2 hw2 hmul
  rw [h, hR, hA] at hcs
  set A : ℝ := 2 * ∫ y in (0:ℝ)..1, (w M y)^2 with hAdef
  have hApos : 0 < A := by rw [hAdef]; linarith
  have hsA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hApos
  have h3 : Real.sqrt A * Real.sqrt A ≤ OMA.S_mo_410402.size gy * Real.sqrt A := by
    rw [Real.mul_self_sqrt hApos.le]
    exact (le_abs_self A).trans hcs
  have h4 : Real.sqrt A ≤ OMA.S_mo_410402.size gy := le_of_mul_le_mul_right h3 hsA
  refine le_trans (Real.sqrt_le_sqrt ?_) h4
  rw [hAdef]; linarith

end OMA.P410402

theorem OMA.solution : type_of% @OMA.S_mo_410402.main := by
  intro C hC
  obtain ⟨M, hM⟩ : ∃ M : ℕ, C^2 ≤ (M:ℝ) := ⟨⌈C^2⌉₊, Nat.le_ceil _⟩
  have hM0 : (0:ℝ) ≤ M := Nat.cast_nonneg M
  have hε : (0:ℝ) < Real.sqrt (2/(4*(M:ℝ)+5)) := Real.sqrt_pos.mpr (by positivity)
  refine ⟨OMA.P410402.f M, OMA.P410402.v M, Real.sqrt (2/(4*(M:ℝ)+5)), hε,
    OMA.P410402.contDiff_v M, OMA.P410402.contDiff_f M, OMA.P410402.integral_f M,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    rw [OMA.P410402.deriv_v, (OMA.P410402.hasDerivAt_w M s).deriv, neg_neg]
  · rw [OMA.P410402.deriv_v]; exact OMA.P410402.w_zero M
  · rw [OMA.P410402.deriv_v]; exact OMA.P410402.w_one M
  · intro φ hφ h0
    exact OMA.P410402.partA M φ hφ h0
  · intro gx gy hL
    have hB := OMA.P410402.partB M gx gy hL
    refine lt_of_lt_of_le ?_ hB
    have h1 : C * Real.sqrt (2/(4*(M:ℝ)+5)) = Real.sqrt (C^2 * (2/(4*(M:ℝ)+5))) := by
      rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC.le]
    rw [h1]
    apply Real.sqrt_lt_sqrt (by positivity)
    rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
