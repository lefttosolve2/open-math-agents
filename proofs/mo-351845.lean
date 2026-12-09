import OMAStatements.S_mo_351845

-- The crux is that for every u : C(AddCircle (2 * Real.pi), ℂ), if
-- conj (u x) = u x for every x : AddCircle (2 * Real.pi), and
-- fourierCoeff u n = 0 for every n : ℤ with n < 0, then there exists
-- c : ℂ such that u x = c for every x : AddCircle (2 * Real.pi).

open MeasureTheory Set
open scoped ComplexConjugate
open OMA.S_mo_351845

private noncomputable abbrev period : ℝ := 2 * Real.pi

private theorem period_pos : 0 < period := by
  exact mul_pos (by norm_num) Real.pi_pos

private instance : Fact (0 < period) := ⟨period_pos⟩

private theorem constant_of_negative_coefficients
    (u : C(AddCircle period, ℂ)) (hreal : ∀ x, conj (u x) = u x)
    (hneg : ∀ n : ℤ, n < 0 → fourierCoeff u n = 0) :
    ∃ c : ℂ, ∀ x : AddCircle period, u x = c := by
  have hsymm (n : ℤ) : fourierCoeff u n = conj (fourierCoeff u (-n)) := by
    simp only [fourierCoeff, neg_neg, smul_eq_mul, ← integral_conj]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      dsimp only
      rw [map_mul, hreal, fourier_neg]
  have hzero (n : ℤ) (hn : n ≠ 0) : fourierCoeff u n = 0 := by
    rcases lt_or_gt_of_ne hn with h | h
    · exact hneg n h
    · rw [hsymm n, hneg (-n) (neg_neg_of_pos h), map_zero]
  have hsum := hasSum_single 0 hzero
  refine ⟨fourierCoeff u 0, fun x => ?_⟩
  have hone : HasSum (fun n => fourierCoeff u n • fourier n x) (fourierCoeff u 0) := by
    have h := hasSum_single (f := fun n => fourierCoeff u n • fourier n x) 0
      (fun n hn => by rw [hzero n hn, zero_smul])
    simpa only [fourier_zero, smul_eq_mul, mul_one] using h
  exact (has_pointwise_sum_fourier_series_of_summable hsum.summable x).unique hone

private theorem raw_coefficient_eq_zero (u : AddCircle period → ℂ) (n : ℤ) :
    fourierCoeff u n = 0 ↔
      (∫ t in (0 : ℝ)..period, u (t : AddCircle period) *
        Complex.exp (-(n : ℂ) * t * Complex.I)) = 0 := by
  have hchar (t : ℝ) : fourier (-n) (t : AddCircle period) =
      Complex.exp (-(n : ℂ) * t * Complex.I) := by
    rw [fourier_coe_apply]
    congr 1
    change (2 * (Real.pi : ℂ) * Complex.I * ((-n : ℤ) : ℂ) * (t : ℂ)) /
      ((2 * Real.pi : ℝ) : ℂ) = _
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Int.cast_neg]
    have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    field_simp
  rw [fourierCoeff_eq_intervalIntegral u n 0, zero_add]
  simp_rw [hchar, smul_eq_mul, mul_comm (Complex.exp _)]
  exact smul_eq_zero_iff_right (one_div_ne_zero period_pos.ne')

private theorem toCircle_coe_period (t : ℝ) :
    AddCircle.toCircle (t : AddCircle period) = Circle.exp t := by
  rw [AddCircle.toCircle_apply_mk]
  change Circle.exp (period / period * t) = _
  rw [div_self period_pos.ne', one_mul]

private theorem lift_surjective (g : ℝ → ℝ) (hg : Continuous g)
    (hshift : ∀ t, g (t + period) = g t + period)
    (hp : Function.Periodic (fun t => Circle.exp (g t)) period) :
    Function.Surjective hp.lift := by
  intro z
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective z
  let q := AddCircle.equivIco period (g 0) (θ : AddCircle period)
  have hq : ((q : ℝ) : AddCircle period) = (θ : AddCircle period) :=
    AddCircle.coe_equivIco
  have hmem : (q : ℝ) ∈ Icc (g 0) (g period) := by
    rw [show g period = g 0 + period by simpa only [zero_add] using hshift 0]
    exact ⟨q.property.1, q.property.2.le⟩
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc period_pos.le hg.continuousOn hmem
  refine ⟨(t : AddCircle period), ?_⟩
  rw [hp.lift_coe, ht, ← toCircle_coe_period (q : ℝ), hq, toCircle_coe_period, hθ]

private theorem integrable_circle {u : AddCircle period → ℂ} (hu : Continuous u) :
    Integrable u AddCircle.haarAddCircle :=
  hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace u)

theorem OMA.solution : type_of% @OMA.S_mo_351845.main := by
  constructor
  · intro k₀ f hk₀ hf hline hharm
    obtain ⟨a, b, hline⟩ := hline
    by_cases hb : b = 0
    · refine ⟨a, fun z => ?_⟩
      obtain ⟨t, ht⟩ := hline z
      simpa [hb] using ht
    obtain ⟨g, hg, _, hshift, hvanish⟩ := hharm
    have hp : Function.Periodic (fun t => Circle.exp (g t)) period :=
      fun t => (congrArg Circle.exp (hshift t)).trans (Circle.periodic_exp (g t))
    let G : AddCircle period → Circle := hp.lift
    have hG : Continuous G :=
      continuous_coinduced_dom.mpr (Circle.exp.continuous.comp hg)
    let F : AddCircle period → ℂ := f ∘ G
    have hF : Continuous F := hf.comp hG
    let u : C(AddCircle period, ℂ) := ⟨fun x => (F x - a) / b, by
      exact (hF.sub continuous_const).div_const b⟩
    have hreal (x : AddCircle period) : conj (u x) = u x := by
      obtain ⟨t, ht⟩ := hline (G x)
      change conj ((f (G x) - a) / b) = (f (G x) - a) / b
      rw [ht, add_sub_cancel_left, mul_div_cancel_right₀ _ hb, Complex.conj_ofReal]
    have hFdecomp : F = (fun _ => a) + (fun x => b * u x) := by
      funext x
      change F x = a + b * ((F x - a) / b)
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ hb]
      ring
    have ha (n : ℤ) (hn : n ≠ 0) : fourierCoeff (fun _ : AddCircle period => a) n = 0 := by
      have h := fourierCoeff.const_mul (fourier (T := period) 0) a n
      simpa [fourier_zero, fourierCoeff_fourier, Pi.single_eq_of_ne hn, -fourier_apply] using h
    have hu (n : ℤ) (hn : n < 0) : fourierCoeff u n = 0 := by
      have hz : fourierCoeff F n = 0 :=
        (raw_coefficient_eq_zero F n).2 (hvanish n (hn.trans_le hk₀))
      have hadd := fourierCoeff.add (integrable_const a)
        (integrable_circle (u.continuous.const_mul b))
      rw [hFdecomp, congrFun hadd n, Pi.add_apply, ha n hn.ne, zero_add,
        fourierCoeff.const_mul] at hz
      exact (mul_eq_zero.mp hz).resolve_left hb
    obtain ⟨c, hc⟩ := constant_of_negative_coefficients u hreal hu
    refine ⟨a + b * c, fun z => ?_⟩
    obtain ⟨x, hx⟩ := lift_surjective g hg hshift hp z
    calc
      f z = F x := congrArg f hx.symm
      _ = a + b * c := by
        rw [congrFun hFdecomp x]
        exact congrArg (fun y => a + b * y) (hc x)
  · constructor
    · refine ⟨id, continuous_id, strictMono_id, fun _ => rfl, ?_⟩
      intro n hn
      let R : AddCircle period → ℂ := fun x => ((AddCircle.toCircle x : ℂ).re : ℂ)
      have hR : R = fun x => (1 / 2 : ℂ) * (fourier 1 x + fourier (-1) x) := by
        funext x
        change ((AddCircle.toCircle x : ℂ).re : ℂ) =
          (1 / 2 : ℂ) * (fourier 1 x + fourier (-1) x)
        rw [fourier_neg, fourier_one, Complex.re_eq_add_conj]
        ring
      have hz : fourierCoeff R n = 0 := by
        have hn₁ : n ≠ 1 := by omega
        have hn₂ : n ≠ -1 := ne_of_lt hn
        rw [hR, fourierCoeff.const_mul]
        change (1 / 2 : ℂ) * fourierCoeff
          ((fourier 1 : AddCircle period → ℂ) + (fourier (-1) : AddCircle period → ℂ)) n = 0
        rw [congrFun (fourierCoeff.add (integrable_circle (fourier 1).continuous)
          (integrable_circle (fourier (-1)).continuous)) n]
        simp [fourierCoeff_fourier, Pi.single_eq_of_ne hn₁, Pi.single_eq_of_ne hn₂]
      simpa only [R, toCircle_coe_period, id_eq] using (raw_coefficient_eq_zero R n).1 hz
    · rintro ⟨c, hc⟩
      have h := congrArg Complex.re ((hc 1).trans (hc (-1)).symm)
      norm_num at h
