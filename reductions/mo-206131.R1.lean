import OMAStatements.S_mo_206131
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

-- Reduction mo-206131.R1 of A variation on the local Günther inequality
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_206131_R1

open MeasureTheory Set
open scoped Interval
open OMA.S_mo_206131

private theorem triangle_integrals {L : ℝ} (hL : 0 ≤ L) {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Icc 0 L ×ˢ Icc 0 L)) :
    IntervalIntegrable (fun t => ∫ r in (0 : ℝ)..t, f r t) volume 0 L ∧
      (∫ t in (0 : ℝ)..L, ∫ r in (0 : ℝ)..t, f r t) =
        ∫ r in (0 : ℝ)..L, ∫ t in r..L, f r t := by
  let m : Measure ℝ := volume.restrict (Icc 0 L)
  let triangle : Set (ℝ × ℝ) := {p | p.1 ≤ p.2}
  let g := triangle.indicator (Function.uncurry f)
  have htriangle : MeasurableSet triangle :=
    measurableSet_le measurable_fst measurable_snd
  have hg : Integrable g (m.prod m) := by
    apply Integrable.indicator _ htriangle
    change Integrable (Function.uncurry f)
      ((volume.restrict (Icc 0 L)).prod (volume.restrict (Icc 0 L)))
    rw [Measure.prod_restrict]
    exact hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hleft (t : ℝ) (ht : t ∈ Icc 0 L) :
      (∫ r, g (r, t) ∂m) = ∫ r in (0 : ℝ)..t, f r t := by
    change (∫ r, (Iic t).indicator (fun r => f r t) r ∂m) = _
    rw [integral_indicator measurableSet_Iic, intervalIntegral.integral_of_le ht.1,
      ← integral_Icc_eq_integral_Ioc]
    change (∫ r, f r t ∂(volume.restrict (Icc 0 L)).restrict (Iic t)) = _
    rw [Measure.restrict_restrict measurableSet_Iic, show Iic t ∩ Icc 0 L = Icc 0 t by
      ext r
      exact ⟨fun ⟨hrt, hr⟩ => ⟨hr.1, hrt⟩,
        fun hr => ⟨hr.2, hr.1, hr.2.trans ht.2⟩⟩]
  have hright (r : ℝ) (hr : r ∈ Icc 0 L) :
      (∫ t, g (r, t) ∂m) = ∫ t in r..L, f r t := by
    change (∫ t, (Ici r).indicator (fun t => f r t) t ∂m) = _
    rw [integral_indicator measurableSet_Ici, intervalIntegral.integral_of_le hr.2,
      ← integral_Icc_eq_integral_Ioc]
    change (∫ t, f r t ∂(volume.restrict (Icc 0 L)).restrict (Ici r)) = _
    rw [Measure.restrict_restrict measurableSet_Ici, show Ici r ∩ Icc 0 L = Icc r L by
      ext t
      exact ⟨fun ⟨hrt, ht⟩ => ⟨hrt, ht.2⟩,
        fun ht => ⟨ht.1, hr.1.trans ht.1, ht.2⟩⟩]
  constructor
  · apply (intervalIntegrable_iff_integrableOn_Icc_of_le hL).2
    refine hg.integral_prod_right.congr ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (measurableSet_Icc (a := (0 : ℝ)) (b := L))] with t ht using hleft t ht
  · rw [intervalIntegral.integral_of_le hL, ← integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le hL, ← integral_Icc_eq_integral_Ioc]
    calc
      (∫ t in Icc 0 L, ∫ r in (0 : ℝ)..t, f r t) = ∫ t, ∫ r, g (r, t) ∂m ∂m :=
        setIntegral_congr_fun measurableSet_Icc (fun t ht => (hleft t ht).symm)
      _ = ∫ r, ∫ t, g (r, t) ∂m ∂m :=
        (integral_prod_symm g hg).symm.trans (integral_prod g hg)
      _ = ∫ r in Icc 0 L, ∫ t in r..L, f r t :=
        setIntegral_congr_fun measurableSet_Icc hright

private theorem section_left {L t : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Icc 0 L ×ˢ Icc 0 L))
    (ht : t ∈ Icc 0 L) : ContinuousOn (fun r => f r t) (Icc 0 L) :=
  hf.comp (f := fun r : ℝ => (r, t)) (by fun_prop) (fun _ hr => ⟨hr, ht⟩)

private theorem section_right {L r : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Icc 0 L ×ˢ Icc 0 L))
    (hr : r ∈ Icc 0 L) : ContinuousOn (f r) (Icc 0 L) :=
  hf.comp (f := fun t : ℝ => (r, t)) (by fun_prop) (fun _ ht => ⟨hr, ht⟩)

private theorem integrate_candle {k : ℕ} {L : ℝ} (hL : 0 ≤ L) {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Icc 0 L ×ˢ Icc 0 L))
    (ht : ContinuousOn (fun p : ℝ × ℝ => deriv (f p.1) p.2) (Icc 0 L ×ˢ Icc 0 L))
    (hr : ContinuousOn (fun p : ℝ × ℝ => deriv (fun r => f r p.2) p.1) (Icc 0 L ×ˢ Icc 0 L))
    (hm : ContinuousOn (fun p : ℝ × ℝ => deriv (fun r => deriv (f r) p.2) p.1)
      (Icc 0 L ×ˢ Icc 0 L))
    (hdt : ∀ r ∈ Icc 0 L, ∀ t ∈ Icc 0 L, DifferentiableAt ℝ (f r) t)
    (hdr : ∀ r ∈ Icc 0 L, ∀ t ∈ Icc 0 L, DifferentiableAt ℝ (fun r => f r t) r)
    (hdm : ∀ r ∈ Icc 0 L, ∀ t ∈ Icc 0 L,
      DifferentiableAt ℝ (fun r => deriv (f r) t) r)
    (hzero : ∀ t ∈ Icc 0 L, f t t = 0) :
    IntervalIntegrable (fun t => ∫ r in (0 : ℝ)..t, differentialExpression k f r t) volume 0 L ∧
      (∫ t in (0 : ℝ)..L, ∫ r in (0 : ℝ)..t, differentialExpression k f r t) =
        integralExpression k f L - ∫ t in (0 : ℝ)..L, deriv (f t) t := by
  let dt : ℝ → ℝ → ℝ := fun r t => deriv (f r) t
  let dr : ℝ → ℝ → ℝ := fun r t => deriv (fun s => f s t) r
  let mixed : ℝ → ℝ → ℝ := fun r t => deriv (fun s => dt s t) r
  let c : ℝ := k
  have hcont : ContinuousOn (Function.uncurry (differentialExpression k f))
      (Icc 0 L ×ˢ Icc 0 L) :=
    ((hm.neg.sub (continuousOn_const.mul ht)).add (continuousOn_const.mul hr)).add
      (continuousOn_const.mul hf)
  refine ⟨(triangle_integrals hL hcont).1, ?_⟩
  have hFTC_t (r a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ L) (hab : a ≤ b)
      (hr' : r ∈ Icc 0 L) : (∫ t in a..b, dt r t) = f r b - f r a := by
    apply intervalIntegral.integral_deriv_eq_sub
    · rw [uIcc_of_le hab]
      exact fun t ht' => hdt r hr' t (Icc_subset_Icc ha hb ht')
    · exact ((section_right (f := dt) ht hr').mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab
  have hFTC_r (t : ℝ) (ht' : t ∈ Icc 0 L) :
      (∫ r in (0 : ℝ)..t, dr r t) = -f 0 t := by
    rw [show (∫ r in (0 : ℝ)..t, dr r t) = f t t - f 0 t from
      intervalIntegral.integral_deriv_eq_sub (fun r hr' =>
        hdr r (Icc_subset_Icc le_rfl ht'.2 (by rwa [uIcc_of_le ht'.1] at hr')) t ht')
        (((section_left (f := dr) hr ht').mono
          (Icc_subset_Icc le_rfl ht'.2)).intervalIntegrable_of_Icc ht'.1),
      hzero t ht', zero_sub]
  have hFTC_m (t : ℝ) (ht' : t ∈ Icc 0 L) :
      (∫ r in (0 : ℝ)..t, mixed r t) = dt t t - dt 0 t :=
    intervalIntegral.integral_deriv_eq_sub (fun r hr' =>
      hdm r (Icc_subset_Icc le_rfl ht'.2 (by rwa [uIcc_of_le ht'.1] at hr')) t ht')
      (((section_left (f := mixed) hm ht').mono
        (Icc_subset_Icc le_rfl ht'.2)).intervalIntegrable_of_Icc ht'.1)
  have hs (t : ℝ) (ht' : t ∈ Icc 0 L) :
      (∫ r in (0 : ℝ)..t, differentialExpression k f r t) =
        (dt 0 t - dt t t) - c * (∫ r in (0 : ℝ)..t, dt r t) - c * f 0 t +
          c ^ 2 * (∫ r in (0 : ℝ)..t, f r t) := by
    have hi {g : ℝ → ℝ → ℝ} (hg : ContinuousOn (Function.uncurry g) (Icc 0 L ×ˢ Icc 0 L)) :
        IntervalIntegrable (fun r => g r t) volume 0 t :=
      ((section_left hg ht').mono (Icc_subset_Icc le_rfl ht'.2)).intervalIntegrable_of_Icc ht'.1
    have hmi := hi (g := mixed) hm
    have hti := (hi (g := dt) ht).const_mul c
    have hri := (hi (g := dr) hr).const_mul c
    change (∫ r in (0 : ℝ)..t, -mixed r t - c * dt r t + c * dr r t + c ^ 2 * f r t) = _
    have hsum := intervalIntegral.integral_add ((hmi.neg.sub hti).add hri) ((hi hf).const_mul (c ^ 2))
    have hadd := intervalIntegral.integral_add (hmi.neg.sub hti) hri
    have hsub := intervalIntegral.integral_sub hmi.neg hti
    simp only [Pi.neg_apply] at hsum hadd hsub
    rw [hsum, hadd, hsub]
    simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_neg, hFTC_m t ht',
      hFTC_r t ht']
    ring
  have hzeroL : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL⟩
  have hswap : (∫ t in (0 : ℝ)..L, ∫ r in (0 : ℝ)..t, dt r t) =
      ∫ r in (0 : ℝ)..L, f r L := by
    rw [(triangle_integrals (f := dt) hL ht).2]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hL]
    intro r hr'
    change (∫ t in r..L, dt r t) = f r L
    rw [hFTC_t r r L hr'.1 le_rfl hr'.2 hr', hzero r hr', sub_zero]
  have hdiag : IntervalIntegrable (fun t => dt t t) volume 0 L :=
    (ht.comp (f := fun t : ℝ => (t, t)) (by fun_prop)
      (fun _ ht' => ⟨ht', ht'⟩)).intervalIntegrable_of_Icc hL
  have h0 : IntervalIntegrable (dt 0) volume 0 L :=
    (section_right (f := dt) ht hzeroL).intervalIntegrable_of_Icc hL
  have hf0 : IntervalIntegrable (f 0) volume 0 L :=
    (section_right hf hzeroL).intervalIntegrable_of_Icc hL
  have hit := (triangle_integrals (f := dt) hL ht).1
  have hif := (triangle_integrals hL hf).1
  have hsplit := intervalIntegral.integral_congr (μ := volume) (by
    rw [uIcc_of_le hL]
    exact fun t ht' => hs t ht')
  rw [hsplit,
    intervalIntegral.integral_add (((h0.sub hdiag).sub (hit.const_mul c)).sub (hf0.const_mul c))
      (hif.const_mul (c ^ 2)),
    intervalIntegral.integral_sub ((h0.sub hdiag).sub (hit.const_mul c)) (hf0.const_mul c),
    intervalIntegral.integral_sub (h0.sub hdiag) (hit.const_mul c),
    intervalIntegral.integral_sub h0 hdiag]
  simp only [intervalIntegral.integral_const_mul, hswap, hFTC_t 0 0 L le_rfl le_rfl hL hzeroL,
    hzero 0 hzeroL, sub_zero, integralExpression]
  dsimp [c, dt]
  ring

/-- Regularity of the candle and its partial derivatives, with the common diagonal slope. -/
def H1 : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ (L a b : ℝ), 0 < L → a < 0 → L < b →
    ∀ (U : Set (Point k)) (g : MetricField k) (J : JacobiField k),
      FermiMetric g U (Ioo a b) → IsNormalJacobi g (Ioo a b) J →
      (∀ t ∈ Icc 0 L, deriv (candle J t) t = deriv (hyperbolic k t) t) ∧
      ∀ f : ℝ → ℝ → ℝ, f = candle J ∨ f = hyperbolic k →
        ContinuousOn (Function.uncurry f) (Icc 0 L ×ˢ Icc 0 L) ∧
        ContinuousOn (fun p : ℝ × ℝ => deriv (f p.1) p.2) (Icc 0 L ×ˢ Icc 0 L) ∧
        ContinuousOn (fun p : ℝ × ℝ => deriv (fun r => f r p.2) p.1) (Icc 0 L ×ˢ Icc 0 L) ∧
        ContinuousOn (fun p : ℝ × ℝ => deriv (fun r => deriv (f r) p.2) p.1)
          (Icc 0 L ×ˢ Icc 0 L) ∧
        (∀ r ∈ Icc 0 L, ∀ t ∈ Icc 0 L, DifferentiableAt ℝ (f r) t) ∧
        (∀ r ∈ Icc 0 L, ∀ t ∈ Icc 0 L, DifferentiableAt ℝ (fun r => f r t) r) ∧
        (∀ r ∈ Icc 0 L, ∀ t ∈ Icc 0 L, DifferentiableAt ℝ (fun r => deriv (f r) t) r)

/-- The local differential comparison, without the integrated assertion. -/
def H2 : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ (L a b : ℝ), 0 < L → a < 0 → L < b →
    ∀ (U : Set (Point k)) (g : MetricField k) (J : JacobiField k),
      FermiMetric g U (Ioo a b) → IsNormalJacobi g (Ioo a b) J →
      (∀ r ∈ Icc 0 L, ∀ t ∈ Icc 0 L, r < t → candle J r t ≠ 0) →
      ∀ r ∈ Icc 0 L, ∀ t ∈ Icc 0 L, r < t →
        differentialExpression k (hyperbolic k) r t ≤ differentialExpression k (candle J) r t

theorem main : H1 → H2 → type_of% @OMA.S_mo_206131.main := by
  intro hreg hpoint k hk L a b hL ha hb U g J hg hJ hN
  have hdiff := hpoint k hk L a b hL ha hb U g J hg hJ hN
  refine ⟨?_, hdiff⟩
  obtain ⟨hdiag, hregular⟩ := hreg k hk L a b hL ha hb U g J hg hJ
  have hj0 (t : ℝ) (ht : t ∈ Icc 0 L) : candle J t t = 0 := by
    let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    have htab : t ∈ Ioo a b := ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩
    rw [candle, (hJ.2 t htab).1, Matrix.det_zero]
  have hs0 (t : ℝ) (_ : t ∈ Icc 0 L) : hyperbolic k t t = 0 := by
    simp [hyperbolic, hk.ne']
  obtain ⟨hj, hjt, hjr, hjm, hjdt, hjdr, hjdm⟩ := hregular (candle J) (Or.inl rfl)
  obtain ⟨hs, hst, hsr, hsm, hsdt, hsdr, hsdm⟩ := hregular (hyperbolic k) (Or.inr rfl)
  obtain ⟨hjint, hjid⟩ := integrate_candle hL.le hj hjt hjr hjm hjdt hjdr hjdm hj0 (k := k)
  obtain ⟨hsint, hsid⟩ := integrate_candle hL.le hs hst hsr hsm hsdt hsdr hsdm hs0 (k := k)
  have hmono := intervalIntegral.integral_mono_on hL.le hsint hjint (fun t ht =>
    intervalIntegral.integral_mono_on_of_le_Ioo ht.1
      (((section_left (by exact ((hsm.neg.sub (continuousOn_const.mul hst)).add
        (continuousOn_const.mul hsr)).add (continuousOn_const.mul hs)
        : ContinuousOn (Function.uncurry (differentialExpression k (hyperbolic k))) _)
        ht).mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1)
      (((section_left (by exact ((hjm.neg.sub (continuousOn_const.mul hjt)).add
        (continuousOn_const.mul hjr)).add (continuousOn_const.mul hj)
        : ContinuousOn (Function.uncurry (differentialExpression k (candle J))) _)
        ht).mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1)
      (fun r hr => hdiff r ⟨hr.1.le, hr.2.le.trans ht.2⟩ t ht hr.2))
  have heq : (∫ t in (0 : ℝ)..L, deriv (candle J t) t) =
      ∫ t in (0 : ℝ)..L, deriv (hyperbolic k t) t := by
    apply intervalIntegral.integral_congr
    rwa [uIcc_of_le hL.le]
  rw [hsid, hjid, heq] at hmono
  linarith

end OMA.R_mo_206131_R1
