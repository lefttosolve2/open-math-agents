import OMAStatements.S_mo_243700
import Mathlib

/-!
# Strict increase of the cutoff payoff

Source: https://mathoverflow.net/questions/243700
Credit: @grp06

The endpoint chord forces the bid and its inverse to be the identity on
the support. Passing from s to t gains at least twice the integral of
the mean minus x over (s,t]. The loss on the remaining rectangle is
strictly smaller. This comparison works even for measures with atoms.
-/

open Set MeasureTheory Filter
open scoped Topology
namespace PayoffProof

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {L : ℝ}

lemma supported_ae (hs : μ.support = Icc 0 L) : ∀ᵐ x ∂μ, x ∈ Icc 0 L := by
  simpa [← hs] using μ.support_mem_ae

lemma coord_integrable (hs : μ.support = Icc 0 L) : Integrable (fun x : ℝ => x) μ := by
  apply (integrable_const L).mono' measurable_id.aestronglyMeasurable
  filter_upwards [supported_ae hs] with x hx
  simpa [Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2

lemma chord {b : ℝ → ℝ} (hL : 0 < L) (hc : ConcaveOn ℝ (Icc 0 L) b)
    (h0 : b 0 = 0) (h1 : b L = L) (hb : ∀ x ∈ Icc 0 L, b x ≤ x) :
    ∀ x ∈ Icc 0 L, b x = x := by
  intro x hx
  have hq : 0 ≤ x / L := div_nonneg hx.1 hL.le
  have hr : x / L ≤ 1 := (div_le_one hL).2 hx.2
  have hh := hc.2 (show (0 : ℝ) ∈ Icc 0 L from ⟨le_rfl,hL.le⟩)
    (show L ∈ Icc 0 L from ⟨hL.le,le_rfl⟩) (sub_nonneg.mpr hr) hq (by ring)
  have hxL : x / L * L = x := div_mul_cancel₀ _ hL.ne'
  simp only [smul_eq_mul, h0, h1, mul_zero, zero_add, hxL] at hh
  exact le_antisymm (hb x hx) hh

noncomputable def kernel (x y : ℝ) := if x < y then 2*y-x-x else y-x
noncomputable def first (μ : Measure ℝ) (x : ℝ) := ∫ y, kernel x y ∂μ

lemma kernel_bound {x y : ℝ} (hx : x ∈ Icc 0 L) (hy : y ∈ Icc 0 L) :
    ‖kernel x y‖ ≤ 2*L := by
  rcases hx with ⟨hx,hx'⟩
  rcases hy with ⟨hy,hy'⟩
  rw [kernel, Real.norm_eq_abs, abs_le]
  split_ifs <;> constructor <;> linarith

lemma kernel_int (hs : μ.support = Icc 0 L) {x : ℝ} (hx : x ∈ Icc 0 L) :
    Integrable (kernel x) μ := by
  apply (integrable_const (2*L)).mono'
  · unfold kernel
    exact (Measurable.ite (measurableSet_lt measurable_const measurable_id)
      (by fun_prop) (by fun_prop)).aestronglyMeasurable
  · filter_upwards [supported_ae hs] with y hy using kernel_bound hx hy

lemma first_int (hs : μ.support = Icc 0 L) : Integrable (first μ) μ := by
  have hK : Measurable (fun p : ℝ × ℝ => kernel p.1 p.2) := by
    unfold kernel
    exact Measurable.ite (measurableSet_lt measurable_fst measurable_snd) (by fun_prop) (by fun_prop)
  apply (integrable_const (2*L)).mono' hK.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  filter_upwards [supported_ae hs] with x hx
  calc
    ‖first μ x‖ ≤ ∫ y, ‖kernel x y‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : ℝ, 2*L ∂μ := by
      apply integral_mono_ae (kernel_int hs hx).norm (integrable_const _)
      filter_upwards [supported_ae hs] with y hy using kernel_bound hx hy
    _ = 2*L := by simp

lemma first_lower (hs : μ.support = Icc 0 L) {x : ℝ} (hx : x ∈ Icc 0 L) :
    2*((∫ y, y ∂μ)-x) ≤ first μ x := by
  have hId := coord_integrable hs
  calc
    2*((∫ y, y ∂μ)-x) = ∫ y, 2*(y-x) ∂μ := by
      rw [integral_const_mul, integral_sub hId (integrable_const x)]
      simp
    _ ≤ first μ x := by
      apply integral_mono_ae ((hId.sub (integrable_const x)).const_mul 2) (kernel_int hs hx)
      exact ae_of_all μ fun y => by dsimp [kernel]; split_ifs <;> linarith

lemma open_mass (hs : μ.support = Icc 0 L) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v)
    (hv : v ≤ L) : 0 < μ (Ioo u v) := by
  let c := (u+v)/2
  have hc : c ∈ Ioo u v := ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
  have hc' : c ∈ μ.support := by rw [hs]; exact ⟨hu.trans hc.1.le,hc.2.le.trans hv⟩
  exact (Measure.mem_support_iff_forall c).1 hc' _ (isOpen_Ioo.mem_nhds hc)

end PayoffProof

open Set MeasureTheory Filter
namespace PayoffProof

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {L : ℝ}

lemma mass_lt_one (hs : μ.support = Icc 0 L) {s m : ℝ} (hm : 0 ≤ m) (hmL : m < L) :
    μ.real (Ioc s m) < 1 := by
  have hpos := open_mass hs hm hmL le_rfl
  have hcmp : Ioo m L ⊆ (Ioc s m)ᶜ := fun x hx hxm => (not_lt_of_ge hxm.2) hx.1
  have hp : 0 < μ.real (Ioo m L) := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  have hh := measureReal_mono (μ := μ) hcmp
  rw [measureReal_compl measurableSet_Ioc] at hh
  simp at hh
  linarith

lemma payoff_repr {b : ℝ → ℝ} (hs : μ.support = Icc 0 L)
    (hb : ∀ x ∈ Icc 0 L, b x = x) {m : ℝ} (hm : m = ∫ y, y ∂μ) (s : ℝ) :
    OMA.S_mo_243700.payoff μ b m s =
      (∫ x in Iic s, first μ x ∂μ) + μ.real (Ioc s m) * ∫ x in Ioc s m, m-x ∂μ := by
  unfold OMA.S_mo_243700.payoff
  congr 1
  · apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (supported_ae hs)] with x hx
    simp only [hb x hx, first, kernel]
  · rw [setIntegral_const, smul_eq_mul]
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change (∫ y, y - x ∂μ) = m-x
      rw [integral_sub (coord_integrable hs) (integrable_const x), hm]
      simp

lemma strict_interval (hs : μ.support = Icc 0 L) {m s t : ℝ}
    (hm : m = ∫ y, y ∂μ) (hmL : m < L) (hs0 : 0 ≤ s) (hst : s < t) (htm : t ≤ m) :
    (∫ x in Iic s, first μ x ∂μ) + μ.real (Ioc s m) * (∫ x in Ioc s m, m-x ∂μ) <
    (∫ x in Iic t, first μ x ∂μ) + μ.real (Ioc t m) * (∫ x in Ioc t m, m-x ∂μ) := by
  let D := Ioc s t
  let T := Ioc t m
  let S := Ioc s m
  let w (x : ℝ) := m-x
  have hw : Integrable w μ := (integrable_const m).sub (coord_integrable hs)
  have hu : D ∪ T = S := Ioc_union_Ioc_eq_Ioc hst.le htm
  have hd : Disjoint D T := Ioc_disjoint_Ioc_of_le le_rfl
  have hmass : μ.real S = μ.real D + μ.real T := by
    rw [← hu, measureReal_union hd measurableSet_Ioc]
  have hweights : (∫ x in S, w x ∂μ) = (∫ x in D, w x ∂μ) + ∫ x in T, w x ∂μ := by
    rw [← hu, setIntegral_union hd measurableSet_Ioc hw.integrableOn hw.integrableOn]
  have hfirst : (∫ x in Iic t, first μ x ∂μ) =
      (∫ x in Iic s, first μ x ∂μ) + ∫ x in D, first μ x ∂μ := by
    rw [← Iic_union_Ioc_eq_Iic hst.le, setIntegral_union (Iic_disjoint_Ioc le_rfl)
      measurableSet_Ioc (first_int hs).integrableOn (first_int hs).integrableOn]
  have hgain : 2*(∫ x in D, w x ∂μ) ≤ ∫ x in D, first μ x ∂μ := by
    rw [← integral_const_mul]
    apply integral_mono_ae (hw.const_mul 2).integrableOn (first_int hs).integrableOn
    filter_upwards [ae_restrict_of_ae (supported_ae hs)] with x hx
    simpa [w, hm] using first_lower hs hx
  have hpos : 0 < ∫ x in D, w x ∂μ := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae ?_ hw.integrableOn).2
    · apply lt_of_lt_of_le (open_mass hs hs0 hst (htm.trans hmL.le))
      apply measure_mono
      intro x hx
      exact ⟨sub_ne_zero.mpr (ne_of_gt (hx.2.trans_le htm)),
        hx.1, hx.2.le⟩
    · filter_upwards [ae_restrict_mem (μ := μ) (measurableSet_Ioc (a := s) (b := t))]
        with x hx using sub_nonneg.mpr (hx.2.trans htm)
  have hlo : μ.real D * (m-t) ≤ ∫ x in D, w x ∂μ := by
    rw [← smul_eq_mul, ← setIntegral_const]
    apply integral_mono_ae (integrable_const _) hw.integrableOn
    filter_upwards [ae_restrict_mem (μ := μ) (measurableSet_Ioc (a := s) (b := t))]
      with x hx using sub_le_sub_left hx.2 m
  have hhi : (∫ x in T, w x ∂μ) ≤ m-t := by
    calc
      _ ≤ ∫ _x in T, m-t ∂μ := by
        apply integral_mono_ae hw.integrableOn (integrable_const _)
        filter_upwards [ae_restrict_mem (μ := μ) (measurableSet_Ioc (a := t) (b := m))]
          with x hx using sub_le_sub_left hx.1.le m
      _ = μ.real T * (m-t) := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ m-t := by
        exact mul_le_of_le_one_left (sub_nonneg.mpr htm) measureReal_le_one
  have hdV := (mul_le_mul_of_nonneg_left hhi (measureReal_nonneg (μ := μ) (s := D))).trans hlo
  have hsmall : μ.real S * (∫ x in D, w x ∂μ) < (∫ x in D, w x ∂μ) :=
    mul_lt_of_lt_one_left hpos (mass_lt_one hs ((hs0.trans hst.le).trans htm) hmL)
  change _ + μ.real S * (∫ x in S, w x ∂μ) < _ + μ.real T * (∫ x in T, w x ∂μ)
  rw [hmass] at hsmall
  rw [hfirst, hweights, hmass]
  linarith only [hgain, hdV, hsmall]

end PayoffProof

open Set MeasureTheory
namespace PayoffProof

theorem solution : ∀ (L bhat : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (b φ : ℝ → ℝ), 0 < L → 0 ≤ bhat → bhat < L → μ.support = Icc 0 L →
    ConcaveOn ℝ (Icc 0 L) b → b 0 = 0 → b L = L →
    (∀ x ∈ Icc 0 L, b x ≤ x) → MapsTo b (Icc 0 L) (Icc 0 L) →
    MapsTo φ (Icc 0 L) (Icc 0 L) → InvOn b φ (Icc 0 L) (Icc 0 L) →
    φ bhat = ∫ y, y ∂μ →
    StrictMonoOn (fun z => OMA.S_mo_243700.payoff μ b (φ bhat) (φ z)) (Icc 0 bhat) := by
  intro L m μ _ b φ hL hm hmL hsup hc h0 h1 hle _hbm hφ hinv hmean
  have hb := chord hL hc h0 h1 hle
  have hphi (x : ℝ) (hx : x ∈ Icc 0 L) : φ x = x :=
    (hb (φ x) (hφ hx)).symm.trans (hinv.1 hx)
  have hmφ := hphi m ⟨hm, hmL.le⟩
  rw [hmφ] at hmean
  intro s hs t ht hst
  simp only [hmφ, hphi s ⟨hs.1, hs.2.trans hmL.le⟩, hphi t ⟨ht.1, ht.2.trans hmL.le⟩,
    payoff_repr hsup hb hmean]
  exact strict_interval hsup hmean hmL hs.1 hst ht.2

end PayoffProof

theorem OMA.solution : type_of% @OMA.S_mo_243700.main := @PayoffProof.solution
