import OMAStatements.S_mo_188376
import Mathlib

-- Problem: mo-188376
-- Upstream: https://mathoverflow.net/questions/188376
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_188376
open MeasureTheory
open scoped ENNReal
open OMA.S_mo_188376

noncomputable def small : Cube 1 := ⟨0, 1, by norm_num⟩
noncomputable def big : Cube 1 := ⟨0, 4, by norm_num⟩

theorem cube_meas (Q : Cube 1) : MeasurableSet Q.carrier :=
  isClosed_Icc.measurableSet

theorem cube_vol (Q : Cube 1) : volume Q.carrier = ENNReal.ofReal Q.side := by
  simp [Cube.carrier, Real.volume_Icc_pi]

theorem cube_ne_zero (Q : Cube 1) : volume Q.carrier ≠ 0 := by
  rw [cube_vol]
  exact ne_of_gt (ENNReal.ofReal_pos.mpr Q.side_pos)

theorem cube_ne_top (Q : Cube 1) : volume Q.carrier ≠ ∞ := by
  rw [cube_vol]
  exact ENNReal.ofReal_ne_top

noncomputable def bfun : Point 1 → ℂ := small.carrier.indicator (fun _ => 1)

theorem bfun_meas : Measurable bfun :=
  measurable_const.indicator (cube_meas small)

theorem bfun_bound (x : Point 1) : ‖bfun x‖ ≤ 1 := by
  by_cases h : x ∈ small.carrier <;> simp [bfun, h]

theorem bfun_center_bound (x : Point 1) : ‖bfun x - (1 / 2 : ℂ)‖ ≤ 1 / 2 := by
  by_cases h : x ∈ small.carrier
  · simp only [bfun, Set.indicator_of_mem h]
    rw [show (1 : ℂ) - 1 / 2 = (1 / 2 : ℂ) by ring]
    norm_num [norm_div]
  · simp [bfun, h]

theorem mean_bound (Q : Cube 1) : ‖cubeMean Q bfun‖ ≤ 1 := by
  let : IsFiniteMeasure (volume.restrict Q.carrier) :=
    ⟨by simpa [Measure.restrict_apply_univ] using lt_top_iff_ne_top.mpr (cube_ne_top Q)⟩
  have h := norm_integral_le_of_norm_le_const (μ := volume.restrict Q.carrier)
    (f := bfun) (C := 1) (Filter.Eventually.of_forall bfun_bound)
  have hv : 0 < (volume Q.carrier).toReal := ENNReal.toReal_pos (cube_ne_zero Q) (cube_ne_top Q)
  rw [cubeMean, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hv.le)]
  rw [inv_mul_le_iff₀ hv, mul_one]
  simpa [Measure.real, Measure.restrict_apply_univ] using h

noncomputable def bb : BMO 1 := by
  refine ⟨bfun, ?_, ?_⟩
  · apply Integrable.locallyIntegrable
    unfold bfun
    rw [integrable_indicator_iff (cube_meas small)]
    exact integrableOn_const (cube_ne_top small)
  · apply lt_of_le_of_lt (b := 2) _ (by simp)
    unfold oscillationNorm
    apply iSup_le
    intro Q
    have h : (∫⁻ x in Q.carrier, ‖bfun x - cubeMean Q bfun‖ₑ ∂volume)
        ≤ 2 * volume Q.carrier := by
      rw [← setLIntegral_const Q.carrier 2]
      apply lintegral_mono
      intro x
      have hx := (norm_sub_le (bfun x) (cubeMean Q bfun)).trans
        (add_le_add (bfun_bound x) (mean_bound Q))
      simp only [← ofReal_norm]
      exact (ENNReal.ofReal_le_ofReal hx).trans (by norm_num)
    simp only [div_self (one_ne_zero' ℝ), ENNReal.rpow_one]
    calc
      _ ≤ (volume Q.carrier)⁻¹ * (2 * volume Q.carrier) := mul_le_mul_right h _
      _ = 2 := by rw [mul_left_comm, ENNReal.inv_mul_cancel (cube_ne_zero Q) (cube_ne_top Q), mul_one]

theorem small_in_big : small.carrier ⊆ big.carrier := by
  intro x hx
  exact ⟨hx.1, fun i => (hx.2 i).trans (by norm_num [small, big])⟩

theorem big_mean : cubeMean big bfun = (1 / 4 : ℂ) := by
  rw [cubeMean, bfun, setIntegral_indicator (cube_meas small),
    Set.inter_eq_right.mpr small_in_big, integral_const, Measure.real,
    Measure.restrict_apply_univ, cube_vol, cube_vol]
  norm_num [big, small, Measure.real, Complex.real_smul]

theorem oscillation_large : ENNReal.ofReal (1 / 2) < oscillationNorm 4 bfun := by
  have h : (∫⁻ x in small.carrier, ‖bfun x - cubeMean big bfun‖ₑ ^ (4 : ℝ) ∂volume)
      = ENNReal.ofReal (81 / 256) := by
    rw [big_mean]
    calc
      _ = ∫⁻ _ in small.carrier, ENNReal.ofReal (81 / 256) ∂volume := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (cube_meas small)] with x hx
        rw [bfun, Set.indicator_of_mem hx, show (1 : ℂ) - 1 / 4 = 3 / 4 by ring,
          show (4 : ℝ) = (4 : ℕ) by norm_num, ENNReal.rpow_natCast, ← ofReal_norm,
          ← ENNReal.ofReal_pow (norm_nonneg _) ]
        congr 1
        norm_num [Complex.norm_def]
      _ = _ := by rw [setLIntegral_const, cube_vol]; norm_num [small]
  have h' := lintegral_mono_set (μ := volume) (f := fun x =>
    ‖bfun x - cubeMean big bfun‖ₑ ^ (4 : ℝ)) small_in_big
  rw [h] at h'
  unfold oscillationNorm
  apply lt_of_lt_of_le _ (le_iSup _ big)
  rw [cube_vol]
  have hh : ENNReal.ofReal big.side = ENNReal.ofReal 4 := by norm_num [big]
  rw [hh]
  refine lt_of_lt_of_le ?_ (ENNReal.rpow_le_rpow (mul_le_mul_right h' _) (by norm_num : 0 ≤ (1 / 4 : ℝ)))
  have hbase : ENNReal.ofReal (1 / 2) ^ (4 : ℝ) <
      (ENNReal.ofReal 4)⁻¹ * ENNReal.ofReal (81 / 256) := by
    rw [show (4 : ℝ) = (4 : ℕ) by norm_num, ENNReal.rpow_natCast,
      ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_inv_of_pos (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  have hh' := ENNReal.rpow_lt_rpow hbase (by norm_num : 0 < (1 / 4 : ℝ))
  rw [← ENNReal.rpow_mul] at hh'
  norm_num at hh' ⊢
  exact hh'

end OMA.Aux_mo_188376

namespace OMA.Aux_mo_188376
open MeasureTheory
open scoped ENNReal
open OMA.S_mo_188376

theorem atom_norm (a : IntegrableClass 1) (ha : IsAtom (4 / 3) a) : ‖a‖ ≤ 1 := by
  obtain ⟨Q, hQ, hp, _⟩ := ha
  have he : (Q.carrier.indicator (fun x => a x)) =ᵐ[volume] (fun x => a x) := by
    filter_upwards [hQ] with x hx
    by_cases h : x ∈ Q.carrier <;> simp [h, hx]
  have h1 : eLpNorm a 1 volume = eLpNorm a 1 (volume.restrict Q.carrier) := by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict (cube_meas Q), eLpNorm_congr_ae he]
  have h2 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (μ := volume.restrict Q.carrier) (f := fun x => a x)
    (p := 1) (q := ENNReal.ofReal (4 / 3)) (by norm_num)
    (Lp.aestronglyMeasurable a).restrict
  rw [← h1, Measure.restrict_apply_univ, ENNReal.toReal_one,
    ENNReal.toReal_ofReal (by norm_num : 0 ≤ (4 / 3 : ℝ))] at h2
  have h3 : eLpNorm a 1 volume ≤ 1 := calc
    _ ≤ _ := h2
    _ ≤ (volume Q.carrier) ^ (1 / (4 / 3 : ℝ) - 1) *
        (volume Q.carrier) ^ (1 / 1 - 1 / (4 / 3 : ℝ)) :=
      mul_le_mul_left ((eLpNorm_restrict_le _ _ _ _).trans hp) _
    _ = 1 := by
      rw [← ENNReal.rpow_add _ _ (cube_ne_zero Q) (cube_ne_top Q)]
      norm_num
  rw [Lp.norm_def]
  exact (ENNReal.toReal_le_toReal (Lp.eLpNorm_ne_top a) ENNReal.one_ne_top).mpr h3

theorem atom_pair (a : IntegrableClass 1) (ha : IsAtom (4 / 3) a) :
    ‖∫ x, bfun x * a x ∂volume‖ ≤ 1 / 2 := by
  have ai : Integrable (fun x => a x) volume := memLp_one_iff_integrable.mp (Lp.memLp a)
  have bi : Integrable (fun x => bfun x * a x) volume :=
    ai.bdd_mul bfun_meas.aestronglyMeasurable (Filter.Eventually.of_forall bfun_bound)
  have ci : Integrable (fun x => (1 / 2 : ℂ) * a x) volume := ai.const_mul _
  have he : (∫ x, bfun x * a x ∂volume) =
      ∫ x, (bfun x - (1 / 2 : ℂ)) * a x ∂volume := by
    simp only [sub_mul, integral_sub bi ci, integral_const_mul, ha.choose_spec.2.2,
      mul_zero, sub_zero]
  rw [he]
  apply le_trans (norm_integral_le_integral_norm _)
  have hi : Integrable (fun x => (bfun x - (1 / 2 : ℂ)) * a x) volume := by
    convert bi.sub ci using 1
    funext x
    simp [sub_mul]
  calc
    _ ≤ ∫ x, (1 / 2 : ℝ) * ‖a x‖ ∂volume := by
      apply integral_mono_ae hi.norm (ai.norm.const_mul _)
      filter_upwards with x
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (bfun_center_bound x) (norm_nonneg _)
    _ = (1 / 2 : ℝ) * ‖a‖ := by
      rw [integral_const_mul, integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable a),
        Lp.norm_def, eLpNorm_one_eq_lintegral_enorm]
    _ ≤ 1 / 2 := by linarith [atom_norm a ha]

end OMA.Aux_mo_188376

namespace OMA.Aux_mo_188376
open MeasureTheory
open scoped ENNReal
open OMA.S_mo_188376

theorem hardy_le_cost {f : Hardy 1 (4 / 3)} {c a} (h : AtomicExpansion (4 / 3) f.val c a) :
    hardyNorm f ≤ ∑' j, ‖c j‖ := by
  apply csInf_le
  · use 0
    rintro r ⟨d, u, _, rfl⟩
    exact tsum_nonneg (fun i => norm_nonneg _)
  · exact ⟨c, a, h, rfl⟩

noncomputable def atomHardy (a : IntegrableClass 1) (ha : IsAtom (4 / 3) a) :
    Hardy 1 (4 / 3) := by
  refine ⟨a, fun j => if j = 0 then 1 else 0, fun _ => a, ?_, fun _ => ha, ?_⟩
  · have h := (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).summable
    apply h.congr
    intro j
    by_cases hj : j = 0 <;> simp [hj]
  · convert hasSum_ite_eq (0 : ℕ) a using 1
    funext j
    by_cases hj : j = 0 <;> simp [hj]

theorem tail_sum (f : Hardy 1 (4 / 3)) (c : ℕ → ℂ) (a : ℕ → IntegrableClass 1)
    (h : AtomicExpansion (4 / 3) f.val c a) (k : ℕ) :
    HasSum (fun j => c (j+k) • a (j+k)) (f.val - ∑ j ∈ Finset.range k, c j • a j) := by
  apply (hasSum_nat_add_iff (f := fun j => c j • a j) k).mpr
  rw [sub_add_cancel]
  exact h.2.2

theorem tail_expansion (f : Hardy 1 (4 / 3)) (c : ℕ → ℂ) (a : ℕ → IntegrableClass 1)
    (h : AtomicExpansion (4 / 3) f.val c a) (k : ℕ) :
    AtomicExpansion (4 / 3) (f.val - ∑ j ∈ Finset.range k, c j • a j)
      (fun j => c (j+k)) (fun j => a (j+k)) :=
  ⟨(summable_nat_add_iff (f := fun j => ‖c j‖) k).mpr h.1,
    fun _j => h.2.1 _, tail_sum f c a h k⟩

noncomputable def tail (f : Hardy 1 (4 / 3)) (c : ℕ → ℂ) (a : ℕ → IntegrableClass 1)
    (h : AtomicExpansion (4 / 3) f.val c a) (k : ℕ) : Hardy 1 (4 / 3) :=
  ⟨f.val - ∑ j ∈ Finset.range k, c j • a j,
    fun j => c (j + k), fun j => a (j + k), tail_expansion f c a h k⟩

theorem tail_cost (f : Hardy 1 (4 / 3)) (c : ℕ → ℂ) (a : ℕ → IntegrableClass 1)
    (h : AtomicExpansion (4 / 3) f.val c a) (k : ℕ) :
    hardyNorm (tail f c a h k) ≤ ∑' j, ‖c (j + k)‖ :=
  hardy_le_cost (f := tail f c a h k) (c := fun j => c (j+k))
    (a := fun j => a (j+k)) (tail_expansion f c a h k)

theorem tail_step (F : HardyDual 1 (4 / 3)) (f : Hardy 1 (4 / 3))
    (c : ℕ → ℂ) (a : ℕ → IntegrableClass 1)
    (h : AtomicExpansion (4 / 3) f.val c a) (k : ℕ) :
    F.val (tail f c a h k) = c k * F.val (atomHardy (a k) (h.2.1 k)) +
      F.val (tail f c a h (k+1)) := by
  apply F.property.1
  change f.val - ∑ j ∈ Finset.range k, c j • a j =
    c k • a k + (f.val - ∑ j ∈ Finset.range (k+1), c j • a j)
  rw [Finset.sum_range_succ]
  abel

theorem partial_bound (F : HardyDual 1 (4 / 3))
    (hF : ∀ a : Hardy 1 (4 / 3), IsAtom (4 / 3) a.val → ‖F.val a‖ ≤ 1 / 2)
    (f : Hardy 1 (4 / 3)) (c : ℕ → ℂ) (a : ℕ → IntegrableClass 1)
    (h : AtomicExpansion (4 / 3) f.val c a) (k : ℕ) :
    ‖F.val f‖ ≤ (1 / 2 : ℝ) * (∑ j ∈ Finset.range k, ‖c j‖) +
      ‖F.val (tail f c a h k)‖ := by
  induction k with
  | zero =>
    have e : tail f c a h 0 = f := by apply Subtype.ext; simp [tail]
    simp [e]
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hstep' : ‖F.val (tail f c a h k)‖ ≤
        (1 / 2 : ℝ) * ‖c k‖ + ‖F.val (tail f c a h (k+1))‖ := by
      rw [tail_step F f c a h k]
      apply (norm_add_le _ _).trans
      rw [norm_mul, mul_comm (1 / 2 : ℝ) ‖c k‖]
      apply add_le_add_left
      exact mul_le_mul_of_nonneg_left (hF _ (h.2.1 k)) (norm_nonneg _)
    linarith

theorem expansion_bound (F : HardyDual 1 (4 / 3))
    (hF : ∀ a : Hardy 1 (4 / 3), IsAtom (4 / 3) a.val → ‖F.val a‖ ≤ 1 / 2)
    (f : Hardy 1 (4 / 3)) (c : ℕ → ℂ) (a : ℕ → IntegrableClass 1)
    (h : AtomicExpansion (4 / 3) f.val c a) :
    ‖F.val f‖ ≤ (1 / 2 : ℝ) * ∑' j, ‖c j‖ := by
  obtain ⟨C, hC, hFC⟩ := F.property.2
  have hs := h.1
  have hbound (k : ℕ) : ‖F.val f‖ ≤ (1 / 2 : ℝ) * (∑ j ∈ Finset.range k, ‖c j‖) +
      C * ((∑' j, ‖c j‖) - ∑ j ∈ Finset.range k, ‖c j‖) := by
    have hk := (hFC (tail f c a h k)).trans (mul_le_mul_of_nonneg_left (tail_cost f c a h k) hC)
    have ht := hs.sum_add_tsum_nat_add k
    rw [show (∑' j, ‖c (j+k)‖) = (∑' j, ‖c j‖) - ∑ j ∈ Finset.range k, ‖c j‖ by linarith] at hk
    exact (partial_bound F hF f c a h k).trans (add_le_add_right hk _)
  have ht := hs.hasSum.tendsto_sum_nat
  have hlim := (ht.const_mul (1 / 2 : ℝ)).add ((ht.const_sub (∑' j, ‖c j‖)).const_mul C)
  simp only [sub_self, mul_zero, add_zero] at hlim
  exact ge_of_tendsto' hlim hbound

end OMA.Aux_mo_188376

namespace OMA.Aux_mo_188376
open MeasureTheory
open scoped ENNReal
open OMA.S_mo_188376

theorem hardy_bound (F : HardyDual 1 (4 / 3))
    (hF : ∀ a : Hardy 1 (4 / 3), IsAtom (4 / 3) a.val → ‖F.val a‖ ≤ 1 / 2)
    (f : Hardy 1 (4 / 3)) : 2 * ‖F.val f‖ ≤ hardyNorm f := by
  unfold hardyNorm
  apply le_csInf
  · obtain ⟨c, a, h⟩ := f.property
    exact ⟨_, c, a, h, rfl⟩
  · rintro r ⟨c, a, h, rfl⟩
    linarith [expansion_bound F hF f c a h]

theorem dual_bound (F : HardyDual 1 (4 / 3))
    (hF : ∀ a : Hardy 1 (4 / 3), IsAtom (4 / 3) a.val → ‖F.val a‖ ≤ 1 / 2) :
    dualNorm F ≤ 1 / 2 := by
  unfold dualNorm
  by_cases h : ({r : ℝ | ∃ f : Hardy 1 (4 / 3), hardyNorm f ≤ 1 ∧ r = ‖F.val f‖}).Nonempty
  · apply csSup_le h
    rintro r ⟨f, hf, rfl⟩
    linarith [hardy_bound F hF f]
  · rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sSup_empty]
    norm_num

end OMA.Aux_mo_188376

open OMA.S_mo_188376 OMA.Aux_mo_188376 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_188376.main) := by
  intro h
  obtain ⟨T, _, _, _, hpair, hiso⟩ := h 1 (by norm_num) (4 / 3) (by norm_num)
  have hb : ∀ a : Hardy 1 (4 / 3), IsAtom (4 / 3) a.val → ‖(T bb).val a‖ ≤ 1 / 2 := by
    intro a ha
    rw [hpair bb a ha]
    exact atom_pair a.val ha
  have hd := ENNReal.ofReal_le_ofReal (dual_bound (T bb) hb)
  have he := hiso bb
  rw [show (4 / 3 : ℝ) / (4 / 3 - 1) = 4 by norm_num] at he
  rw [he] at hd
  exact (not_lt_of_ge hd) oscillation_large
