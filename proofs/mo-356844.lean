import OMAStatements.S_mo_356844

namespace DualityAux

open MeasureTheory Set Filter Function OMA.S_mo_356844
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {g : X → ℝ}
variable {p q : ℝ≥0∞}

lemma parts_sum {h : X → ℝ} (hh : Measurable h) :
    (∫⁻ x, ‖h x‖ₑ ∂μ) = positiveIntegral μ h + positiveIntegral μ (-h) := by
  have hsum (x : X) : ‖h x‖ₑ = ENNReal.ofReal (h x) + ENNReal.ofReal (-h x) := by
    rw [Real.enorm_eq_ofReal_abs]
    rcases le_total 0 (h x) with hx | hx
    · rw [abs_of_nonneg hx, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hx), add_zero]
    · rw [abs_of_nonpos hx, ENNReal.ofReal_of_nonpos hx, zero_add]
  simp only [hsum, positiveIntegral, Pi.neg_apply]
  exact lintegral_add_left hh.ennreal_ofReal _

lemma abs_le_enorm {h : X → ℝ} (hh : Measurable h) :
    absIntegral μ h ≤ ∫⁻ x, ‖h x‖ₑ ∂μ := by
  rw [parts_sum hh]
  unfold absIntegral
  split
  · rename_i ht
    rcases ht with ht | ht <;> simp [ht]
  · rename_i ht
    obtain ⟨ha, hb⟩ := not_or.mp ht
    calc
      _ ≤ ENNReal.ofReal ((positiveIntegral μ h).toReal + (positiveIntegral μ (-h)).toReal) := by
        apply ENNReal.ofReal_le_ofReal
        simpa [abs_of_nonneg ENNReal.toReal_nonneg] using
          abs_sub_le (positiveIntegral μ h).toReal 0 (positiveIntegral μ (-h)).toReal
      _ = _ := by rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal ha, ENNReal.ofReal_toReal hb]

lemma nonneg_abs {h : X → ℝ} (hh : Measurable h) (hn : ∀ x, 0 ≤ h x) :
    DefinedIntegral μ h ∧ absIntegral μ h = ∫⁻ x, ‖h x‖ₑ ∂μ := by
  have hneg : positiveIntegral μ (-h) = 0 := by
    simp [positiveIntegral, Pi.neg_apply, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr (hn _))]
  refine ⟨Or.inr (by simp [hneg]), ?_⟩
  rw [parts_sum hh, hneg, add_zero]
  unfold absIntegral
  rw [hneg]
  by_cases hp : positiveIntegral μ h = ∞
  · simp [hp]
  · simp [hp, abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal]

lemma upper (hg : Measurable g) [hpq : ENNReal.HolderConjugate p q] :
    dualSup μ p g ≤ eLpNorm g q μ := by
  unfold dualSup
  apply iSup_le
  intro f
  apply iSup_le
  intro _
  apply iSup_le
  intro hf1
  apply iSup_le
  intro _
  have hHolder : eLpNorm ((f : X → ℝ) • g) 1 μ ≤ eLpNorm f p μ * eLpNorm g q μ :=
    eLpNorm_smul_le_mul_eLpNorm (f := g) (φ := (f : X → ℝ)) (p := p)
      (q := q) (r := 1) (hpqr := hpq) hg.aestronglyMeasurable f.aestronglyMeasurable
  rw [hf1, one_mul] at hHolder
  rw [eLpNorm_one_eq_lintegral_enorm] at hHolder
  exact (abs_le_enorm (show Measurable (fun x => f x * g x) from f.measurable.mul hg)).trans hHolder

lemma simple_memLp (f : SimpleFunc X ℝ) (hf : μ (support f) < ∞) : MemLp f p μ := by
  refine SimpleFunc.memLp_of_finite_measure_preimage p (fun y hy => ?_)
  exact (measure_mono (fun x hx => show f x ≠ 0 from
    fun h => hy ((show f x = y from hx).symm.trans h))).trans_lt hf

lemma test_bound (hg : Measurable g) (hp : p ≠ 0)
    (f : SimpleFunc X ℝ) (hf : μ (support f) < ∞) (hpos : ∀ x, 0 ≤ f x * g x) :
    (∫⁻ x, ‖f x * g x‖ₑ ∂μ) ≤ dualSup μ p g * eLpNorm f p μ := by
  let w := eLpNorm f p μ
  have hw : w ≠ ∞ := (simple_memLp (p := p) f hf).eLpNorm_ne_top
  by_cases hw0 : w = 0
  · have hf0 := (eLpNorm_eq_zero_iff f.aestronglyMeasurable hp).mp hw0
    have hz : (∫⁻ x, ‖f x * g x‖ₑ ∂μ) = 0 := by
      rw [← lintegral_zero]
      apply lintegral_congr_ae
      filter_upwards [hf0] with x hx
      simp [show f x = 0 from hx]
    rw [hz]
    exact bot_le
  let c := w.toReal⁻¹
  let F : SimpleFunc X ℝ := c • f
  have hc' : 0 < w.toReal := ENNReal.toReal_pos hw0 hw
  have hc : 0 < c := inv_pos.mpr hc'
  have hcval : ‖c‖ₑ = w⁻¹ := by
    rw [Real.enorm_eq_ofReal_abs, abs_of_pos hc, show c = w.toReal⁻¹ from rfl,
      ENNReal.ofReal_inv_of_pos hc', ENNReal.ofReal_toReal hw]
  have hF : μ (support F) < ∞ := by
    apply (measure_mono ?_).trans_lt hf
    intro x hx hx0
    exact hx (by simp [F, hx0])
  have hF1 : eLpNorm F p μ = 1 := by
    rw [show (F : X → ℝ) = c • (f : X → ℝ) from SimpleFunc.coe_smul c f,
      eLpNorm_const_smul, hcval, ENNReal.inv_mul_cancel hw0 hw]
  have hprod (x : X) : F x * g x = c * (f x * g x) := by
    simp [F, mul_assoc]
  have hMeas : Measurable (fun x => F x * g x) := F.measurable.mul hg
  obtain ⟨hDef, hAbs⟩ := nonneg_abs (μ := μ) hMeas (by
    intro x
    rw [hprod]
    exact mul_nonneg hc.le (hpos x))
  have hTest : absIntegral μ (fun x => F x * g x) ≤ dualSup μ p g :=
    le_iSup_of_le F (le_iSup_of_le hF (le_iSup_of_le hF1 (le_iSup_of_le hDef le_rfl)))
  rw [hAbs] at hTest
  simp_rw [hprod, enorm_mul, hcval] at hTest
  have hmg : Measurable (fun x => ‖f x‖ₑ * ‖g x‖ₑ) := f.measurable.enorm.mul hg.enorm
  rw [lintegral_const_mul _ hmg] at hTest
  simp_rw [← enorm_mul] at hTest
  calc
    _ = w * (w⁻¹ * ∫⁻ x, ‖f x * g x‖ₑ ∂μ) := by rw [← mul_assoc,
      ENNReal.mul_inv_cancel hw0 hw, one_mul]
    _ ≤ w * dualSup μ p g := by gcongr
    _ = _ := mul_comm _ _

lemma sign_test (hg : Measurable g) (hp : p ≠ 0) (s : SimpleFunc X ℝ≥0∞)
    (hs : ∀ x, s x ≠ ∞) (hfin : μ (support s) < ∞) :
    (∫⁻ x, s x * ‖g x‖ₑ ∂μ) ≤ dualSup μ p g * eLpNorm (fun x => (s x).toReal) p μ := by
  let S := s.map ENNReal.toReal
  have hG : MeasurableSet {x | 0 ≤ g x} := measurableSet_le measurable_const hg
  let f := S.piecewise _ hG (-S)
  have hsign (x : X) : 0 ≤ f x * g x := by
    by_cases h : 0 ≤ g x
    · simp [f, S, SimpleFunc.coe_piecewise, h, mul_nonneg ENNReal.toReal_nonneg]
    · simp [f, S, SimpleFunc.coe_piecewise, h, neg_mul, mul_nonpos_of_nonneg_of_nonpos
        ENNReal.toReal_nonneg (le_of_not_ge h)]
  have hval (x : X) : ‖f x‖ₑ = s x := by
    by_cases h : 0 ≤ g x <;> simp [f, S, SimpleFunc.coe_piecewise, h, Real.enorm_toReal (hs x)]
  have hSupp : μ (support f) < ∞ := by
    refine (measure_mono ?_).trans_lt hfin
    intro x hx hz
    exact hx (enorm_eq_zero.mp (by simpa [hz] using hval x))
  have heq : eLpNorm f p μ = eLpNorm (fun x => (s x).toReal) p μ :=
    eLpNorm_congr_enorm_ae (.of_forall fun x => (hval x).trans (Real.enorm_toReal (hs x)).symm)
  simpa only [enorm_mul, hval, heq] using test_bound hg hp f hSupp hsign

lemma measurable_test (hg : Measurable g) (hp : p ≠ 0) {h : X → ℝ≥0∞}
    (hm : Measurable h) (hh : ∀ x, h x ≠ ∞) (hfin : μ (support h) < ∞) :
    (∫⁻ x, h x * ‖g x‖ₑ ∂μ) ≤ dualSup μ p g * eLpNorm (fun x => (h x).toReal) p μ := by
  let s := SimpleFunc.eapprox h
  have hle (n : ℕ) (x : X) : s n x ≤ h x :=
    (le_iSup (fun n => s n x) n).trans_eq (SimpleFunc.iSup_eapprox_apply hm x)
  have hst (n : ℕ) (x : X) : s n x ≠ ∞ := ne_top_of_le_ne_top (hh x) (hle n x)
  have hsupp (n : ℕ) : μ (support (s n)) < ∞ := by
    refine (measure_mono ?_).trans_lt hfin
    intro x hx hn
    exact hx (le_antisymm ((hle n x).trans_eq hn) bot_le)
  have hmeas (n : ℕ) : Measurable (fun x => s n x * ‖g x‖ₑ) := (s n).measurable.mul hg.enorm
  have hmono : Monotone (fun n x => s n x * ‖g x‖ₑ) := by
    intro i j hij x
    exact mul_le_mul_left (SimpleFunc.monotone_eapprox h hij x) _
  have hl : (∫⁻ x, h x * ‖g x‖ₑ ∂μ) =
      ⨆ n, ∫⁻ x, s n x * ‖g x‖ₑ ∂μ := by
    rw [← lintegral_iSup (μ := μ) hmeas hmono]
    apply congrArg (lintegral μ)
    funext x
    rw [← ENNReal.iSup_mul, SimpleFunc.iSup_eapprox_apply hm x]
  rw [hl]
  refine iSup_le fun n => (sign_test hg hp (s n) (hst n) (hsupp n)).trans ?_
  gcongr
  apply eLpNorm_mono_enorm
  intro x
  simpa only [Real.enorm_toReal (hst n x), Real.enorm_toReal (hh x)] using hle n x

lemma cut_integral {v : X → ℝ≥0∞} (hv : Measurable v) {E : ℕ → Set X}
    (hm : Monotone E) (hE : ∀ n, MeasurableSet (E n)) (hcover : support v ⊆ ⋃ n, E n) :
    (∫⁻ x, v x ∂μ) = ⨆ n, ∫⁻ x, (E n).indicator v x ∂μ := by
  classical
  have hmono : Monotone (fun n => (E n).indicator v) := by
    intro i j hij x
    by_cases hi : x ∈ E i
    · simp [hi, hm hij hi]
    · simp [hi]
  have heq (x : X) : (⨆ n, (E n).indicator v x) = v x := by
    apply le_antisymm
    · exact iSup_le fun i => by by_cases h : x ∈ E i <;> simp [h]
    · by_cases hx : v x = 0
      · simp [hx]
      · obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hx)
        exact le_iSup_of_le i (by simp [hi])
  rw [← lintegral_iSup (fun n => hv.indicator (hE n)) hmono]
  exact congrArg (lintegral μ) (funext fun x => (heq x).symm)

lemma indicator_test (hg : Measurable g) (hp : p ≠ 0)
    {s : Set X} (hs : MeasurableSet s) (hfin : μ s < ∞) :
    (∫⁻ x, s.indicator (fun x => ‖g x‖ₑ) x ∂μ)
      ≤ dualSup μ p g * eLpNorm (s.indicator (fun _ : X => (1 : ℝ))) p μ := by
  classical
  let h := s.indicator (fun _ : X => (1 : ℝ≥0∞))
  have hh (x : X) : h x ≠ ∞ := by
    by_cases hx : x ∈ s <;> simp [h, hx]
  have hsupport : μ (support h) < ∞ :=
    (measure_mono (show support h ⊆ s from support_indicator_subset)).trans_lt hfin
  have H := measurable_test (p := p) (h := h) hg hp (measurable_const.indicator hs) hh hsupport
  have hleft (x : X) : h x * ‖g x‖ₑ = s.indicator (fun x => ‖g x‖ₑ) x := by
    by_cases hx : x ∈ s <;> simp [h, hx]
  have hright (x : X) : (h x).toReal = s.indicator (fun _ : X => (1 : ℝ)) x := by
    by_cases hx : x ∈ s <;> simp [h, hx]
  rw [show (fun x => h x * ‖g x‖ₑ) = s.indicator (fun x => ‖g x‖ₑ) from funext hleft,
    show (fun x => (h x).toReal) = s.indicator (fun _ : X => (1 : ℝ)) from funext hright] at H
  exact H

lemma one_lower (hg : Measurable g) (hσ : SigmaFiniteSupport μ g) :
    eLpNorm g 1 μ ≤ dualSup μ ∞ g := by
  obtain ⟨E, hEm, hE, hEc⟩ := hσ
  rw [eLpNorm_one_eq_lintegral_enorm, cut_integral hg.enorm hEm (fun n => (hE n).1)
    (fun x hx => hEc (fun hx0 => hx (by simp [hx0])))]
  refine iSup_le fun n => (indicator_test hg ENNReal.top_ne_zero (hE n).1 (hE n).2).trans ?_
  calc
    _ ≤ dualSup μ ∞ g * 1 := by
      gcongr
      rw [eLpNorm_exponent_top]
      apply eLpNormEssSup_le_of_ae_enorm_bound
      exact .of_forall fun x => by by_cases hx : x ∈ E n <;> simp [hx]
    _ = _ := mul_one _

lemma top_lower (hg : Measurable g) (hσ : SigmaFiniteSupport μ g) :
    eLpNorm g ∞ μ ≤ dualSup μ 1 g := by
  classical
  by_contra! h
  obtain ⟨a, ha, ha'⟩ := exists_between h
  let T := {x : X | a < ‖g x‖ₑ}
  have hTm : MeasurableSet T := measurableSet_lt measurable_const hg.enorm
  have hTpos : μ T ≠ 0 := by
    intro hz
    apply (not_le_of_gt ha')
    rw [eLpNorm_exponent_top]
    apply eLpNormEssSup_le_of_ae_enorm_bound
    simpa [ae_iff, T, not_le] using hz
  obtain ⟨E, _, hE, hEc⟩ := hσ
  have hsub : T ⊆ ⋃ n, E n := by
    intro x hx
    refine hEc (fun hx0 => ?_)
    have hn : a < ‖g x‖ₑ := hx
    simp [hx0] at hn
  have hUnion : (⋃ n, T ∩ E n) = T := by
    rw [← inter_iUnion, inter_eq_left.mpr hsub]
  obtain ⟨n, hn⟩ := exists_measure_pos_of_not_measure_iUnion_null (μ := μ)
    (hUnion.symm ▸ hTpos)
  let s := T ∩ E n
  have hs : MeasurableSet s := hTm.inter (hE n).1
  have hf : μ s < ∞ := (measure_mono inter_subset_right).trans_lt (hE n).2
  have hle := indicator_test hg one_ne_zero hs hf
  have hN : eLpNorm (s.indicator (fun _ : X => (1 : ℝ))) 1 μ = μ s := by
    rw [eLpNorm_one_eq_lintegral_enorm, ← lintegral_indicator_one hs]
    apply congrArg (lintegral μ)
    funext x
    by_cases hx : x ∈ s <;> simp [hx]
  rw [hN] at hle
  have hbound : a * μ s ≤ ∫⁻ x, s.indicator (fun x => ‖g x‖ₑ) x ∂μ := by
    rw [← lintegral_indicator_const hs a]
    exact lintegral_mono fun x => by
      by_cases hx : x ∈ s
      · simpa [hx] using (show a ≤ ‖g x‖ₑ from hx.1.le)
      · simp [hx]
  exact (not_le_of_gt ha) ((ENNReal.mul_le_mul_iff_left hn.ne' hf.ne).mp (hbound.trans hle))

lemma finite_cut_lower (hg : Measurable g) [ENNReal.HolderConjugate p q]
    (hpt : p ≠ ∞) (hqt : q ≠ ∞) {s : Set X} (hs : MeasurableSet s)
    (hfin : μ s < ∞) (b : ℝ≥0∞) (hb : b ≠ ∞) (hbound : ∀ x ∈ s, ‖g x‖ₑ ≤ b) :
    (∫⁻ x, s.indicator (fun x => ‖g x‖ₑ ^ q.toReal) x ∂μ) ≤
      (dualSup μ p g) ^ q.toReal := by
  classical
  have hc := ENNReal.HolderConjugate.toReal_of_ne_top hpt hqt
  let v := s.indicator (fun x => ‖g x‖ₑ ^ q.toReal)
  let A := ∫⁻ x, v x ∂μ
  have hA : A < ∞ := by
    calc
      A ≤ ∫⁻ x, s.indicator (fun _ : X => b ^ q.toReal) x ∂μ := by
        apply lintegral_mono
        intro x
        by_cases hx : x ∈ s
        · simpa [v, hx] using ENNReal.rpow_le_rpow (hbound x hx) hc.symm.pos.le
        · simp [v, hx]
      _ = b ^ q.toReal * μ s := lintegral_indicator_const hs _
      _ < ∞ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hc.symm.pos.le hb) hfin
  let f := s.indicator (fun x => ‖g x‖ₑ ^ (q.toReal - 1))
  have hfm : Measurable f := (hg.enorm.pow_const _).indicator hs
  have hft (x : X) : f x ≠ ∞ := by
    by_cases hx : x ∈ s
    · simpa [f, hx] using (ENNReal.rpow_lt_top_of_nonneg hc.symm.sub_one_pos.le
        (enorm_ne_top (x := g x))).ne
    · simp [f, hx]
  have hF : μ (support f) < ∞ :=
    (measure_mono (show support f ⊆ s from support_indicator_subset)).trans_lt hfin
  have htest := measurable_test (p := p) hg (ENNReal.HolderConjugate.ne_zero p q) hfm hft hF
  have hprod (x : X) : f x * ‖g x‖ₑ = v x := by
    by_cases hx : x ∈ s
    · simp only [f, v, indicator_of_mem hx]
      simpa only [sub_add_cancel, ENNReal.rpow_one] using
        (ENNReal.rpow_add_of_nonneg (x := ‖g x‖ₑ) (q.toReal - 1) 1
          hc.symm.sub_one_pos.le zero_le_one).symm
    · simp [f, v, hx]
  have hpow (x : X) : ‖(f x).toReal‖ₑ ^ p.toReal = v x := by
    rw [Real.enorm_toReal (hft x)]
    by_cases hx : x ∈ s
    · simp only [f, v, indicator_of_mem hx]
      rw [← ENNReal.rpow_mul, hc.symm.sub_one_mul_conj]
    · simp [f, v, hx, ENNReal.zero_rpow_of_pos hc.pos]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.HolderConjugate.ne_zero p q) hpt] at htest
  simp_rw [hpow, hprod] at htest
  change A ≤ dualSup μ p g * A ^ (1 / p.toReal) at htest
  change A ≤ dualSup μ p g ^ q.toReal
  by_cases hzero : A = 0
  · simp [hzero]
  have hnonneg : 0 < 1 / q.toReal := one_div_pos.mpr hc.symm.pos
  have hpPos : 0 < 1 / p.toReal := one_div_pos.mpr hc.pos
  have hAeq : A ^ (1 / q.toReal) * A ^ (1 / p.toReal) = A := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ hnonneg.le hpPos.le, one_div, one_div,
      hc.symm.inv_add_inv_eq_one, ENNReal.rpow_one]
  have htest' : A ^ (1 / q.toReal) * A ^ (1 / p.toReal) ≤
      dualSup μ p g * A ^ (1 / p.toReal) := hAeq.le.trans htest
  have hbase := (ENNReal.mul_le_mul_iff_left
    (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hzero) hpPos.le).ne'
    (ENNReal.rpow_lt_top_of_nonneg hpPos.le hA.ne).ne).mp htest'
  rw [← ENNReal.rpow_le_rpow_iff hnonneg, ← ENNReal.rpow_mul]
  have hhq : q.toReal * (1 / q.toReal) = 1 := by field_simp [hc.symm.ne_zero]
  rw [hhq, ENNReal.rpow_one]
  exact hbase

lemma finite_lower (hg : Measurable g) (hσ : SigmaFiniteSupport μ g)
    [ENNReal.HolderConjugate p q] (hpt : p ≠ ∞) (hqt : q ≠ ∞) :
    eLpNorm g q μ ≤ dualSup μ p g := by
  classical
  obtain ⟨E, hEm, hE, hEc⟩ := hσ
  let F := fun n : ℕ => E n ∩ {x : X | ‖g x‖ₑ ≤ (n : ℝ≥0∞)}
  have hFm : Monotone F := by
    intro i j hij x hx
    refine ⟨hEm hij hx.1, ?_⟩
    change ‖g x‖ₑ ≤ (j : ℝ≥0∞)
    exact (show ‖g x‖ₑ ≤ (i : ℝ≥0∞) from hx.2).trans (by exact_mod_cast hij)
  have hF (n : ℕ) : MeasurableSet (F n) :=
    (hE n).1.inter (measurableSet_le hg.enorm measurable_const)
  have hFcover : support g ⊆ ⋃ n, F n := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hEc hx)
    obtain ⟨j, hj⟩ := ENNReal.exists_nat_gt (enorm_ne_top (x := g x))
    exact mem_iUnion.mpr ⟨max i j, hEm (le_max_left ..) hi,
      hj.le.trans (by exact_mod_cast le_max_right i j)⟩
  have hqR : 0 < q.toReal :=
    ENNReal.toReal_pos (ENNReal.HolderConjugate.ne_zero q p) hqt
  have hL : (∫⁻ x, ‖g x‖ₑ ^ q.toReal ∂μ) ≤ (dualSup μ p g) ^ q.toReal := by
    rw [cut_integral (hg.enorm.pow_const _) hFm hF
      (fun x hx => hFcover (fun hx0 => hx (by simp [hx0, ENNReal.zero_rpow_of_pos hqR])))]
    refine iSup_le fun n => finite_cut_lower hg hpt hqt (hF n)
      ((measure_mono inter_subset_left).trans_lt (hE n).2) n (ENNReal.natCast_ne_top n) (fun x hx => hx.2)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.HolderConjugate.ne_zero q p) hqt]
  have hhq : q.toReal * (1 / q.toReal) = 1 := by field_simp [hqR.ne']
  rw [← ENNReal.rpow_le_rpow_iff hqR, ← ENNReal.rpow_mul]
  have hhq' : (1 / q.toReal) * q.toReal = 1 := by rw [mul_comm, hhq]
  rwa [hhq', ENNReal.rpow_one]

lemma dual_identity (hg : Measurable g) (hσ : SigmaFiniteSupport μ g)
    [ENNReal.HolderConjugate p q] : eLpNorm g q μ = dualSup μ p g := by
  refine le_antisymm ?_ (upper hg)
  by_cases hp : p = ∞
  · have hq := (ENNReal.HolderConjugate.eq_top_iff_eq_one p q).mp hp
    simpa [hp, hq] using one_lower hg hσ
  by_cases hq : q = ∞
  · have hp1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one q p).mp hq
    simpa [hp1, hq] using top_lower hg hσ
  exact finite_lower hg hσ hp hq

lemma exists_defined_test (he : eLpNorm g q μ = dualSup μ p g)
    (ht : eLpNorm g q μ = ∞) :
    ∃ f : SimpleFunc X ℝ, μ (Function.support f) < ∞ ∧ eLpNorm f p μ = 1 ∧
      DefinedIntegral μ (fun x => f x * g x) := by
  by_contra hn
  have hz : dualSup μ p g = 0 := by
    apply le_antisymm _ bot_le
    unfold dualSup
    exact iSup_le fun f => iSup_le fun hf => iSup_le fun hf1 => iSup_le fun hd =>
      (hn ⟨f, hf, hf1, hd⟩).elim
  rw [he, hz] at ht
  exact ENNReal.zero_ne_top ht

end DualityAux

theorem OMA.solution : type_of% @OMA.S_mo_356844.main := by
  intro X _ μ g hg hσ p q hpq
  have he := DualityAux.dual_identity (p := p) (q := q) hg hσ
  exact ⟨he, DualityAux.exists_defined_test he⟩
