import OMAStatements.S_mo_242530
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique

open MeasureTheory

namespace OMA.P_mo_242530

private lemma measurable_weight {n : ℕ} {R E : ℝ} (hR : 0 < R)
    (c : EuclideanSpace ℝ (Fin n)) :
    Measurable (fun x : EuclideanSpace ℝ (Fin n) =>
      ENNReal.ofReal ((1 + ‖x - c‖ / R) ^ (-E))) := by
  refine ENNReal.measurable_ofReal.comp ?_
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) => (1 + ‖x - c‖ / R) ^ (-E)) := by
    refine Continuous.rpow_const ?_ fun x => Or.inl ?_
    · exact continuous_const.add ((continuous_id.sub continuous_const).norm.div_const R)
    · have : 0 ≤ ‖x - c‖ / R := div_nonneg (norm_nonneg _) hR.le
      linarith
  exact hcont.measurable

private lemma peetre_weight {n : ℕ} {R E : ℝ} (hR : 0 < R) (hE : 0 ≤ E)
    (c x y : EuclideanSpace ℝ (Fin n)) :
    ENNReal.ofReal ((1 + ‖x - c‖ / R) ^ (-E)) ≤
      ENNReal.ofReal ((1 + ‖x - y‖ / R) ^ E) *
        ENNReal.ofReal ((1 + ‖y - c‖ / R) ^ (-E)) := by
  have hx0 : 0 ≤ ‖x - c‖ / R := div_nonneg (norm_nonneg _) hR.le
  have hy0 : 0 ≤ ‖y - c‖ / R := div_nonneg (norm_nonneg _) hR.le
  have hxy0 : 0 ≤ ‖x - y‖ / R := div_nonneg (norm_nonneg _) hR.le
  have hx1 : 0 < 1 + ‖x - c‖ / R := by linarith
  have hy1 : 0 < 1 + ‖y - c‖ / R := by linarith
  have hxy1 : 0 < 1 + ‖x - y‖ / R := by linarith
  have htri : ‖y - c‖ ≤ ‖x - y‖ + ‖x - c‖ := by
    calc ‖y - c‖ = ‖(y - x) + (x - c)‖ := by abel_nf
      _ ≤ ‖y - x‖ + ‖x - c‖ := norm_add_le _ _
      _ = ‖x - y‖ + ‖x - c‖ := by rw [norm_sub_rev]
  have hbase : 1 + ‖y - c‖ / R ≤ (1 + ‖x - y‖ / R) * (1 + ‖x - c‖ / R) := by
    have hdiv : ‖y - c‖ / R ≤ ‖x - y‖ / R + ‖x - c‖ / R := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right htri hR.le
    have hmul : 0 ≤ (‖x - y‖ / R) * (‖x - c‖ / R) := mul_nonneg hxy0 hx0
    nlinarith
  have hpow : (1 + ‖y - c‖ / R) ^ E ≤
      (1 + ‖x - y‖ / R) ^ E * (1 + ‖x - c‖ / R) ^ E := by
    calc (1 + ‖y - c‖ / R) ^ E
        ≤ ((1 + ‖x - y‖ / R) * (1 + ‖x - c‖ / R)) ^ E :=
          Real.rpow_le_rpow hy1.le hbase hE
      _ = (1 + ‖x - y‖ / R) ^ E * (1 + ‖x - c‖ / R) ^ E :=
          Real.mul_rpow hxy1.le hx1.le
  have hreal : (1 + ‖x - c‖ / R) ^ (-E) ≤
      (1 + ‖x - y‖ / R) ^ E * (1 + ‖y - c‖ / R) ^ (-E) := by
    rw [Real.rpow_neg hx1.le, Real.rpow_neg hy1.le]
    have hxE : 0 < (1 + ‖x - c‖ / R) ^ E := Real.rpow_pos_of_pos hx1 E
    have hyE : 0 < (1 + ‖y - c‖ / R) ^ E := Real.rpow_pos_of_pos hy1 E
    rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hxE hyE, one_mul]
    exact hpow
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hxy1.le E)]
  exact ENNReal.ofReal_le_ofReal hreal

private lemma convolved_weight_le {n : ℕ} {R E : ℝ} (hR : 0 < R) (hE : 0 ≤ E)
    (c : EuclideanSpace ℝ (Fin n)) (K : EuclideanSpace ℝ (Fin n) → ℂ)
    (y : EuclideanSpace ℝ (Fin n)) :
    ∫⁻ x, ‖K (x - y)‖ₑ * ENNReal.ofReal ((1 + ‖x - c‖ / R) ^ (-E)) ≤
      (∫⁻ z, ‖K z‖ₑ * ENNReal.ofReal ((1 + ‖z‖ / R) ^ E)) *
        ENNReal.ofReal ((1 + ‖y - c‖ / R) ^ (-E)) := by
  calc ∫⁻ x, ‖K (x - y)‖ₑ * ENNReal.ofReal ((1 + ‖x - c‖ / R) ^ (-E))
      ≤ ∫⁻ x, ‖K (x - y)‖ₑ *
          (ENNReal.ofReal ((1 + ‖x - y‖ / R) ^ E) *
            ENNReal.ofReal ((1 + ‖y - c‖ / R) ^ (-E))) := by
        refine lintegral_mono fun x => ?_
        gcongr
        exact peetre_weight hR hE c x y
    _ = ∫⁻ x, (‖K (x - y)‖ₑ * ENNReal.ofReal ((1 + ‖x - y‖ / R) ^ E)) *
          ENNReal.ofReal ((1 + ‖y - c‖ / R) ^ (-E)) := by
        congr 1; ext x; ring
    _ = (∫⁻ x, ‖K (x - y)‖ₑ * ENNReal.ofReal ((1 + ‖x - y‖ / R) ^ E)) *
          ENNReal.ofReal ((1 + ‖y - c‖ / R) ^ (-E)) :=
        lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
    _ = (∫⁻ z, ‖K z‖ₑ * ENNReal.ofReal ((1 + ‖z‖ / R) ^ E)) *
          ENNReal.ofReal ((1 + ‖y - c‖ / R) ^ (-E)) := by
        congr 1
        exact lintegral_sub_right_eq_self
          (fun z : EuclideanSpace ℝ (Fin n) => ‖K z‖ₑ * ENNReal.ofReal ((1 + ‖z‖ / R) ^ E)) y

private lemma conv_enorm_rpow_le {n : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (f K : EuclideanSpace ℝ (Fin n) → ℂ) (hf : Measurable f) (hK : Measurable K)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖∫ y, f y * K (x - y)‖ₑ ^ p ≤
      (∫⁻ z, ‖K z‖ₑ) ^ (p - 1) * ∫⁻ y, ‖f y‖ₑ ^ p * ‖K (x - y)‖ₑ := by
  have hp0 : 0 ≤ p := by linarith
  have h1 : ‖∫ y, f y * K (x - y)‖ₑ ≤ ∫⁻ y, ‖f y‖ₑ * ‖K (x - y)‖ₑ := by
    calc ‖∫ y, f y * K (x - y)‖ₑ
        ≤ ∫⁻ y, ‖f y * K (x - y)‖ₑ := enorm_integral_le_lintegral_enorm _
      _ = ∫⁻ y, ‖f y‖ₑ * ‖K (x - y)‖ₑ := by
          congr 1; ext y; exact enorm_mul _ _
  have h2 : ‖∫ y, f y * K (x - y)‖ₑ ^ p ≤ (∫⁻ y, ‖f y‖ₑ * ‖K (x - y)‖ₑ) ^ p :=
    ENNReal.rpow_le_rpow h1 hp0
  refine h2.trans ?_
  rcases eq_or_lt_of_le hp with rfl | hp1
  · simp
  · set q : ℝ := p / (p - 1)
    have hp_pos : 0 < p := by linarith
    have hp_sub_pos : 0 < p - 1 := by linarith
    have hq_pos : 0 < q := div_pos hp_pos hp_sub_pos
    have hpq_eq : 1 / p + 1 / q = 1 := by
      dsimp only [q]
      field_simp
      ring
    have hpq : p.HolderConjugate q := Real.holderConjugate_iff.mpr ⟨hp1, by simpa only [one_div] using hpq_eq⟩
    have hKsub : Measurable (fun y : EuclideanSpace ℝ (Fin n) => K (x - y)) :=
      hK.comp (measurable_const.sub measurable_id)
    have hA : AEMeasurable (fun y => ‖f y‖ₑ * ‖K (x - y)‖ₑ ^ (1 / p)) volume :=
      (hf.enorm.mul (hKsub.enorm.pow_const (1 / p))).aemeasurable
    have hB : AEMeasurable (fun y => ‖K (x - y)‖ₑ ^ (1 / q)) volume :=
      (hKsub.enorm.pow_const (1 / q)).aemeasurable
    have hsplit : (∫⁻ y, ‖f y‖ₑ * ‖K (x - y)‖ₑ) =
        ∫⁻ y, (‖f y‖ₑ * ‖K (x - y)‖ₑ ^ (1 / p)) * ‖K (x - y)‖ₑ ^ (1 / q) := by
      congr 1; ext y
      rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
        hpq_eq, ENNReal.rpow_one]
    have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hA hB
    dsimp only [Pi.mul_apply] at hholder
    rw [← hsplit] at hholder
    have hpow := ENNReal.rpow_le_rpow hholder hp0
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at hpow
    have h1p : (1 / p) * p = 1 := one_div_mul_cancel hp_pos.ne'
    have h1q : (1 / q) * p = p - 1 := by
      dsimp only [q]
      field_simp
    rw [h1p, ENNReal.rpow_one, h1q] at hpow
    have hterm1 : (∫⁻ y, (‖f y‖ₑ * ‖K (x - y)‖ₑ ^ (1 / p)) ^ p) =
        ∫⁻ y, ‖f y‖ₑ ^ p * ‖K (x - y)‖ₑ := by
      congr 1; ext y
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0, ← ENNReal.rpow_mul, h1p, ENNReal.rpow_one]
    have hterm2 : (∫⁻ y, (‖K (x - y)‖ₑ ^ (1 / q)) ^ q) = ∫⁻ z, ‖K z‖ₑ := by
      have h1qq : (1 / q) * q = 1 := one_div_mul_cancel hq_pos.ne'
      calc (∫⁻ y, (‖K (x - y)‖ₑ ^ (1 / q)) ^ q)
          = ∫⁻ y, ‖K (x - y)‖ₑ := by
              congr 1; ext y; rw [← ENNReal.rpow_mul, h1qq, ENNReal.rpow_one]
        _ = ∫⁻ z, ‖K z‖ₑ :=
              lintegral_sub_left_eq_self (fun z : EuclideanSpace ℝ (Fin n) => ‖K z‖ₑ) x
    rw [hterm1, hterm2, mul_comm] at hpow
    exact hpow

private lemma weighted_conv_lp {n : ℕ} {p R E : ℝ} (hp : 1 ≤ p) (hR : 0 < R) (hE : 0 ≤ E)
    (c : EuclideanSpace ℝ (Fin n)) (f K : EuclideanSpace ℝ (Fin n) → ℂ)
    (hf : Measurable f) (hK : Measurable K) :
    ∫⁻ x, ‖∫ y, f y * K (x - y)‖ₑ ^ p * ENNReal.ofReal ((1 + ‖x - c‖ / R) ^ (-E)) ≤
      (∫⁻ z, ‖K z‖ₑ) ^ (p - 1) *
        (∫⁻ z, ‖K z‖ₑ * ENNReal.ofReal ((1 + ‖z‖ / R) ^ E)) *
        ∫⁻ y, ‖f y‖ₑ ^ p * ENNReal.ofReal ((1 + ‖y - c‖ / R) ^ (-E)) := by
  set w : EuclideanSpace ℝ (Fin n) → ENNReal :=
    fun x => ENNReal.ofReal ((1 + ‖x - c‖ / R) ^ (-E))
  have hw_meas : Measurable w := measurable_weight hR c
  have hprod_meas : AEMeasurable
      (Function.uncurry fun x y : EuclideanSpace ℝ (Fin n) =>
        ‖f y‖ₑ ^ p * (‖K (x - y)‖ₑ * w x)) (volume.prod volume) := by
    have h1 : Measurable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        ‖f z.2‖ₑ ^ p) := (hf.comp measurable_snd).enorm.pow_const p
    have h2 : Measurable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        ‖K (z.1 - z.2)‖ₑ) := (hK.comp (measurable_fst.sub measurable_snd)).enorm
    have h3 : Measurable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        w z.1) := hw_meas.comp measurable_fst
    exact (h1.mul (h2.mul h3)).aemeasurable
  calc ∫⁻ x, ‖∫ y, f y * K (x - y)‖ₑ ^ p * w x
      ≤ ∫⁻ x, ((∫⁻ z, ‖K z‖ₑ) ^ (p - 1) * ∫⁻ y, ‖f y‖ₑ ^ p * ‖K (x - y)‖ₑ) * w x := by
        refine lintegral_mono fun x => ?_
        gcongr
        exact conv_enorm_rpow_le hp f K hf hK x
    _ = ∫⁻ x, (∫⁻ z, ‖K z‖ₑ) ^ (p - 1) * ((∫⁻ y, ‖f y‖ₑ ^ p * ‖K (x - y)‖ₑ) * w x) := by
        congr 1; ext x; ring
    _ = (∫⁻ z, ‖K z‖ₑ) ^ (p - 1) * ∫⁻ x, (∫⁻ y, ‖f y‖ₑ ^ p * ‖K (x - y)‖ₑ) * w x := by
        refine lintegral_const_mul _ ?_
        have hinner_prod : Measurable
            (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
              ‖f z.2‖ₑ ^ p * ‖K (z.1 - z.2)‖ₑ) :=
          ((hf.comp measurable_snd).enorm.pow_const p).mul
            ((hK.comp (measurable_fst.sub measurable_snd)).enorm)
        have hinner : Measurable (fun x : EuclideanSpace ℝ (Fin n) =>
            ∫⁻ y, ‖f y‖ₑ ^ p * ‖K (x - y)‖ₑ) :=
          hinner_prod.lintegral_prod_right'
        exact hinner.mul hw_meas
    _ = (∫⁻ z, ‖K z‖ₑ) ^ (p - 1) * ∫⁻ x, ∫⁻ y, ‖f y‖ₑ ^ p * (‖K (x - y)‖ₑ * w x) := by
        congr 1; congr 1; ext x
        rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        congr 1; ext y; ring
    _ = (∫⁻ z, ‖K z‖ₑ) ^ (p - 1) * ∫⁻ y, ∫⁻ x, ‖f y‖ₑ ^ p * (‖K (x - y)‖ₑ * w x) := by
        congr 1
        exact lintegral_lintegral_swap hprod_meas
    _ = (∫⁻ z, ‖K z‖ₑ) ^ (p - 1) * ∫⁻ y, ‖f y‖ₑ ^ p * ∫⁻ x, ‖K (x - y)‖ₑ * w x := by
        congr 1; congr 1; ext y
        refine lintegral_const_mul _ ?_
        exact (hK.comp (measurable_id.sub measurable_const)).enorm.mul hw_meas
    _ ≤ (∫⁻ z, ‖K z‖ₑ) ^ (p - 1) *
          ∫⁻ y, ‖f y‖ₑ ^ p *
            ((∫⁻ z, ‖K z‖ₑ * ENNReal.ofReal ((1 + ‖z‖ / R) ^ E)) * w y) := by
        gcongr with y
        exact convolved_weight_le hR hE c K y
    _ = (∫⁻ z, ‖K z‖ₑ) ^ (p - 1) *
          ∫⁻ y, (∫⁻ z, ‖K z‖ₑ * ENNReal.ofReal ((1 + ‖z‖ / R) ^ E)) * (‖f y‖ₑ ^ p * w y) := by
        congr 1; congr 1; ext y; ring
    _ = (∫⁻ z, ‖K z‖ₑ) ^ (p - 1) *
          ((∫⁻ z, ‖K z‖ₑ * ENNReal.ofReal ((1 + ‖z‖ / R) ^ E)) *
            ∫⁻ y, ‖f y‖ₑ ^ p * w y) := by
        congr 1
        exact lintegral_const_mul _ ((hf.enorm.pow_const p).mul hw_meas)
    _ = (∫⁻ z, ‖K z‖ₑ) ^ (p - 1) *
          (∫⁻ z, ‖K z‖ₑ * ENNReal.ofReal ((1 + ‖z‖ / R) ^ E)) *
          ∫⁻ y, ‖f y‖ₑ ^ p * w y := by
        ring

private lemma finset_sum_lpW_le {n : ℕ} {α : Type} {p R E : ℝ}
    (hp : 1 ≤ p) (hR : 0 < R) (c : EuclideanSpace ℝ (Fin n))
    (s : Finset α) (g : α → EuclideanSpace ℝ (Fin n) → ℂ)
    (hg : ∀ i ∈ s, Measurable (g i)) :
    (∫⁻ x, ‖∑ i ∈ s, g i x‖ₑ ^ p * ENNReal.ofReal ((1 + ‖x - c‖ / R) ^ (-E))) ^ (1 / p) ≤
      ∑ i ∈ s, (∫⁻ x, ‖g i x‖ₑ ^ p * ENNReal.ofReal ((1 + ‖x - c‖ / R) ^ (-E))) ^ (1 / p) := by
  classical
  have hp0 : 0 < p := by linarith
  have h1p0 : 0 < 1 / p := one_div_pos.mpr hp0
  set w : EuclideanSpace ℝ (Fin n) → ENNReal :=
    fun x => ENNReal.ofReal ((1 + ‖x - c‖ / R) ^ (-E))
  have hw_meas : Measurable w := measurable_weight hR c
  have hrewrite : ∀ h : EuclideanSpace ℝ (Fin n) → ℂ,
      (∫⁻ x, ‖h x‖ₑ ^ p * w x) ^ (1 / p) =
        (∫⁻ x, (‖h x‖ₑ * w x ^ (1 / p)) ^ p) ^ (1 / p) := by
    intro h
    congr 1; congr 1; ext x
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  induction s using Finset.induction_on with
  | empty =>
    simp [ENNReal.zero_rpow_of_pos hp0, hp0]
  | @insert a s ha ih =>
    have hga : Measurable (g a) := hg a (Finset.mem_insert_self a s)
    have hgs : ∀ i ∈ s, Measurable (g i) := fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have hsum_meas : Measurable (fun x => ∑ i ∈ s, g i x) :=
      Finset.measurable_sum s hgs
    rw [Finset.sum_insert ha]
    calc (∫⁻ x, ‖∑ i ∈ insert a s, g i x‖ₑ ^ p * w x) ^ (1 / p)
        = (∫⁻ x, (‖g a x + ∑ i ∈ s, g i x‖ₑ * w x ^ (1 / p)) ^ p) ^ (1 / p) := by
          rw [hrewrite]
          congr 1; congr 1; ext x
          rw [Finset.sum_insert ha]
      _ ≤ (∫⁻ x, (‖g a x‖ₑ * w x ^ (1 / p) +
            ‖∑ i ∈ s, g i x‖ₑ * w x ^ (1 / p)) ^ p) ^ (1 / p) := by
          refine ENNReal.rpow_le_rpow (lintegral_mono fun x => ?_) h1p0.le
          refine ENNReal.rpow_le_rpow ?_ hp0.le
          rw [← add_mul]
          gcongr
          exact enorm_add_le _ _
      _ ≤ (∫⁻ x, (‖g a x‖ₑ * w x ^ (1 / p)) ^ p) ^ (1 / p) +
            (∫⁻ x, (‖∑ i ∈ s, g i x‖ₑ * w x ^ (1 / p)) ^ p) ^ (1 / p) :=
          ENNReal.lintegral_Lp_add_le
            (hga.enorm.mul (hw_meas.pow_const (1 / p))).aemeasurable
            (hsum_meas.enorm.mul (hw_meas.pow_const (1 / p))).aemeasurable hp
      _ = (∫⁻ x, ‖g a x‖ₑ ^ p * w x) ^ (1 / p) +
            (∫⁻ x, ‖∑ i ∈ s, g i x‖ₑ ^ p * w x) ^ (1 / p) := by
          rw [← hrewrite, ← hrewrite]
      _ ≤ (∫⁻ x, ‖g a x‖ₑ ^ p * w x) ^ (1 / p) +
            ∑ i ∈ s, (∫⁻ x, ‖g i x‖ₑ ^ p * w x) ^ (1 / p) := by
          gcongr
          exact ih hgs

private lemma fin_cauchy_schwarz {N : ℕ} (a : Fin N → ENNReal) :
    ∑ j : Fin N, a j ≤
      (N : ENNReal) ^ ((1 : ℝ) / 2) * (∑ j : Fin N, a j ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
  have h2 : Real.HolderConjugate (2 : ℝ) 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have h := ENNReal.inner_le_Lp_mul_Lq (Finset.univ : Finset (Fin N)) (fun _ => (1 : ENNReal)) a h2
  simpa using h

end OMA.P_mo_242530

theorem OMA.solution : type_of% @OMA.S_mo_242530.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n R E hR hE c K
    exact ⟨fun x y => OMA.P_mo_242530.peetre_weight hR hE c x y,
      fun y => OMA.P_mo_242530.convolved_weight_le hR hE c K y⟩
  · intro n p R E hp hR hE c f K hf hK
    exact OMA.P_mo_242530.weighted_conv_lp hp hR hE c f K hf hK
  · intro n N ι _ _ p R E hp hR hE c P hcover hdisj f K hf hK K₂ M₁ M₂ hM₁ hM₂
    dsimp only
    intro hrepr hdec
    have hp0 : 0 < p := by linarith
    set w : EuclideanSpace ℝ (Fin n) → ENNReal :=
      fun x => ENNReal.ofReal ((1 + ‖x - c‖ / R) ^ (-E))
    set LpW : (EuclideanSpace ℝ (Fin n) → ℂ) → ENNReal :=
      fun g => (∫⁻ x, ‖g x‖ₑ ^ p * w x) ^ (1 / p)
    set fTilde : ι → EuclideanSpace ℝ (Fin n) → ℂ :=
      fun θ x => ∫ y, f θ y * K θ (x - y)
    have hfTilde_meas : ∀ θ : ι, Measurable (fTilde θ) := by
      intro θ
      have hsm : StronglyMeasurable
          (Function.uncurry fun x y : EuclideanSpace ℝ (Fin n) => f θ y * K θ (x - y)) :=
        ((hf θ).comp measurable_snd).mul ((hK θ).comp (measurable_fst.sub measurable_snd))
          |>.stronglyMeasurable
      exact hsm.integral_prod_right'.measurable
    have hG_meas : ∀ j : Fin N, Measurable (fun x => ∑ θ ∈ P j, fTilde θ x) :=
      fun j => Finset.measurable_sum (P j) fun θ _ => hfTilde_meas θ
    have hstep1 : LpW (fun x => ∑ θ : ι, f θ x) ≤
        ∑ j : Fin N, LpW (fun x => ∑ θ ∈ P j, fTilde θ x) := by
      have heq : (fun x => ∑ θ : ι, f θ x) =
          (fun x => ∑ j : Fin N, ∑ θ ∈ P j, fTilde θ x) := funext hrepr
      rw [heq]
      exact OMA.P_mo_242530.finset_sum_lpW_le hp hR c Finset.univ
        (fun j x => ∑ θ ∈ P j, fTilde θ x) (fun j _ => hG_meas j)
    have hconv_piece : ∀ θ : ι,
        LpW (fTilde θ) ≤ M₁ ^ (1 - 1 / p) * M₂ ^ (1 / p) * LpW (f θ) := by
      intro θ
      have hlp := OMA.P_mo_242530.weighted_conv_lp hp hR hE c (f θ) (K θ) (hf θ) (hK θ)
      have hbound : ∫⁻ x, ‖fTilde θ x‖ₑ ^ p * w x ≤
          M₁ ^ (p - 1) * M₂ * ∫⁻ y, ‖f θ y‖ₑ ^ p * w y := by
        refine hlp.trans ?_
        have hM1p : (∫⁻ z, ‖K θ z‖ₑ) ^ (p - 1) ≤ M₁ ^ (p - 1) :=
          ENNReal.rpow_le_rpow (hM₁ θ) (by linarith)
        have hM2p := hM₂ θ
        gcongr
      have hr := ENNReal.rpow_le_rpow hbound (by positivity : 0 ≤ 1 / p)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ← ENNReal.rpow_mul] at hr
      have hexp : (p - 1) * (1 / p) = 1 - 1 / p := by
        field_simp
      rw [hexp] at hr
      exact hr
    have hpiece_j : ∀ j : Fin N,
        (∑ θ ∈ P j, LpW (fTilde θ) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) ≤
          M₁ ^ (1 - 1 / p) * M₂ ^ (1 / p) *
            (∑ θ ∈ P j, LpW (f θ) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
      intro j
      have hsum : ∑ θ ∈ P j, LpW (fTilde θ) ^ (2 : ℝ) ≤
          (M₁ ^ (1 - 1 / p) * M₂ ^ (1 / p)) ^ (2 : ℝ) *
            ∑ θ ∈ P j, LpW (f θ) ^ (2 : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun θ _ => ?_
        rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
        exact ENNReal.rpow_le_rpow (hconv_piece θ) (by norm_num)
      have hr := ENNReal.rpow_le_rpow hsum (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ← ENNReal.rpow_mul] at hr
      have h22 : (2 : ℝ) * ((1 : ℝ) / 2) = 1 := by norm_num
      rw [h22, ENNReal.rpow_one] at hr
      exact hr
    have hunion : (Finset.univ : Finset (Fin N)).biUnion P = Finset.univ := by
      ext θ
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      exact hcover θ
    have hsum_split : ∑ j : Fin N, ∑ θ ∈ P j, LpW (f θ) ^ (2 : ℝ) =
        ∑ θ : ι, LpW (f θ) ^ (2 : ℝ) := by
      rw [← Finset.sum_biUnion (fun j₁ _ j₂ _ hne => hdisj j₁ j₂ hne), hunion]
    calc LpW (fun x => ∑ θ : ι, f θ x)
        ≤ ∑ j : Fin N, LpW (fun x => ∑ θ ∈ P j, fTilde θ x) := hstep1
      _ ≤ ∑ j : Fin N, K₂ * (∑ θ ∈ P j, LpW (fTilde θ) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) :=
          Finset.sum_le_sum fun j _ => hdec j
      _ ≤ ∑ j : Fin N, K₂ * (M₁ ^ (1 - 1 / p) * M₂ ^ (1 / p) *
            (∑ θ ∈ P j, LpW (f θ) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)) := by
          gcongr with j
          exact hpiece_j j
      _ = (M₁ ^ (1 - 1 / p) * M₂ ^ (1 / p) * K₂) *
            ∑ j : Fin N, (∑ θ ∈ P j, LpW (f θ) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
      _ ≤ (M₁ ^ (1 - 1 / p) * M₂ ^ (1 / p) * K₂) *
            ((N : ENNReal) ^ ((1 : ℝ) / 2) *
              (∑ j : Fin N, ((∑ θ ∈ P j, LpW (f θ) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)) ^ (2 : ℝ)) ^
                ((1 : ℝ) / 2)) := by
          gcongr
          exact OMA.P_mo_242530.fin_cauchy_schwarz _
      _ = (N : ENNReal) ^ ((1 : ℝ) / 2) * M₁ ^ (1 - 1 / p) * M₂ ^ (1 / p) * K₂ *
            (∑ θ : ι, LpW (f θ) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
          have hsimp : ∑ j : Fin N,
              ((∑ θ ∈ P j, LpW (f θ) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)) ^ (2 : ℝ) =
              ∑ θ : ι, LpW (f θ) ^ (2 : ℝ) := by
            rw [← hsum_split]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← ENNReal.rpow_mul]
            norm_num
          rw [hsimp]
          ring
