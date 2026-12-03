import OMAStatements.S_mo_207449
import Mathlib

open Filter MeasureTheory Set
open scoped ENNReal

/-!
Start with the indicator of a short interval. Each iteration appends a translated
copy with the opposite sign, preserving unit absolute value on the enlarged support.
The binomial theorem shows that the moment of order i cancels after i+1 iterations.
Normalizing the support to the unit interval gives two profiles with equal moments
and distance one. The zero profile gives a fiber of diameter zero.
-/

namespace SignedMoments

noncomputable section

private def length (h : ℝ) (n : ℕ) : ℝ := (2 : ℝ) ^ n * h

private theorem length_succ (h : ℝ) (n : ℕ) : length h (n + 1) = 2 * length h n := by
  unfold length
  rw [pow_succ]
  ring

private def signedStep (h : ℝ) : ℕ → ℝ → ℝ
  | 0 => (Ioc 0 h).indicator (fun _ => 1)
  | n + 1 => fun x => signedStep h n x - signedStep h n (x - length h n)

private theorem signedStep_measurable (h : ℝ) (n : ℕ) : Measurable (signedStep h n) := by
  induction n with
  | zero => exact measurable_const.indicator measurableSet_Ioc
  | succ n ih => exact ih.sub (ih.comp (measurable_id.sub measurable_const))

private theorem signedStep_support (h : ℝ) (hh : 0 ≤ h) (n : ℕ) :
    (∀ x ∈ Ioc 0 (length h n), signedStep h n x = 1 ∨ signedStep h n x = -1) ∧
      (∀ x ∉ Ioc 0 (length h n), signedStep h n x = 0) := by
  induction n with
  | zero =>
      simp only [signedStep, length, pow_zero, one_mul]
      exact ⟨fun x hx => Or.inl (indicator_of_mem hx _), fun x hx => indicator_of_notMem hx _⟩
  | succ n ih =>
      rw [length_succ]
      let a := length h n
      have ha : 0 ≤ a := by unfold a length; positivity
      constructor
      · intro x hx
        change signedStep h n x - signedStep h n (x - a) = 1 ∨
          signedStep h n x - signedStep h n (x - a) = -1
        by_cases hxa : x ≤ a
        · have hr : x - a ∉ Ioc 0 a := fun ht => (not_lt_of_ge (sub_nonpos.mpr hxa)) ht.1
          rw [ih.2 _ hr, sub_zero]
          exact ih.1 x ⟨hx.1, hxa⟩
        · have hleft : x ∉ Ioc 0 a := fun ht => hxa ht.2
          have hright : x - a ∈ Ioc 0 a := ⟨sub_pos.mpr (lt_of_not_ge hxa), by linarith [hx.2]⟩
          rw [ih.2 _ hleft]
          rcases ih.1 _ hright with he | he
          · right; rw [he]; norm_num
          · left; rw [he]; norm_num
      · intro x hx
        have hleft : x ∉ Ioc 0 a := by
          intro ht
          exact hx ⟨ht.1, by linarith [ht.2]⟩
        have hright : x - a ∉ Ioc 0 a := by
          intro ht
          exact hx ⟨by linarith [ht.1], by linarith [ht.2]⟩
        change signedStep h n x - signedStep h n (x - a) = 0
        rw [ih.2 _ hleft, ih.2 _ hright, sub_zero]

private theorem signedStep_abs_le (h : ℝ) (hh : 0 ≤ h) (n : ℕ) (x : ℝ) :
    |signedStep h n x| ≤ 1 := by
  obtain ⟨hin, hout⟩ := signedStep_support h hh n
  by_cases hx : x ∈ Ioc 0 (length h n)
  · rcases hin x hx with he | he <;> simp [he]
  · simp [hout x hx]

private theorem weighted_integrable (h : ℝ) (hh : 0 ≤ h) (n i : ℕ) (a : ℝ) :
    Integrable (fun x : ℝ => (x + a) ^ i * signedStep h n x) := by
  let l := length h n
  have hl : 0 ≤ l := by unfold l length; positivity
  let f (x : ℝ) := (x + a) ^ i * signedStep h n x
  have hf : Measurable f := ((measurable_id.add measurable_const).pow_const i).mul
    (signedStep_measurable h n)
  have he : (Ioc 0 l).indicator f = f := by
    funext x
    by_cases hx : x ∈ Ioc 0 l
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, show f x = 0 by simp [f, (signedStep_support h hh n).2 x hx]]
  change Integrable f
  rw [← he, integrable_indicator_iff measurableSet_Ioc]
  apply Measure.integrableOn_of_bounded (M := (l + |a|) ^ i) (measure_Ioc_lt_top.ne) hf.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Ioc 0 l))] with x hx
  have hxa : |x + a| ≤ l + |a| :=
    (abs_add_le x a).trans (add_le_add (by simpa [abs_of_nonneg hx.1.le] using hx.2) le_rfl)
  change ‖(x + a) ^ i * signedStep h n x‖ ≤ _
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  have hb := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hxa i) (signedStep_abs_le h hh n x)
    (abs_nonneg _) (show 0 ≤ (l + |a|) ^ i by positivity)
  simpa only [mul_one] using hb

private theorem moment_integrable (h : ℝ) (hh : 0 ≤ h) (n i : ℕ) :
    Integrable (fun x : ℝ => x ^ i * signedStep h n x) := by
  simpa only [add_zero] using weighted_integrable h hh n i 0

theorem moments_zero (h : ℝ) (hh : 0 ≤ h) (n : ℕ) :
    ∀ i < n, (∫ x : ℝ, x ^ i * signedStep h n x) = 0 := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
      intro i hi
      let a := length h n
      let f (x : ℝ) := x ^ i * signedStep h n x
      let g (x : ℝ) := (x + a) ^ i * signedStep h n x
      have hf : Integrable f := moment_integrable h hh n i
      have hg : Integrable g := weighted_integrable h hh n i a
      have hm : MeasurePreserving (fun x : ℝ => x - a) volume volume :=
        measurePreserving_sub_right volume a
      have hcomp : Integrable (fun x : ℝ => g (x - a)) := hm.integrable_comp_of_integrable hg
      have he (x : ℝ) : x ^ i * signedStep h (n + 1) x = f x - g (x - a) := by
        simp only [signedStep, f, g, a, sub_add_cancel, mul_sub]
      simp_rw [he]
      rw [integral_sub hf hcomp, integral_sub_right_eq_self g a]
      let c (j : ℕ) : ℝ := a ^ (i - j) * (i.choose j : ℝ)
      let term (j : ℕ) (x : ℝ) := c j * (x ^ j * signedStep h n x)
      have expand : g = fun x => f x + ∑ j ∈ Finset.range i, term j x := by
        funext x
        dsimp only [g, f]
        rw [add_pow, Finset.sum_range_succ, add_mul, Finset.sum_mul]
        simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one]
        rw [add_comm]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        dsimp [c, term]
        ring
      have hterm (j : ℕ) : Integrable (term j) := (moment_integrable h hh n j).const_mul _
      have hsum : Integrable (fun x => ∑ j ∈ Finset.range i, term j x) :=
        integrable_finsetSum _ (fun j _ => hterm j)
      have hzero : (∑ j ∈ Finset.range i, ∫ x : ℝ, term j x) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hjn : j < n := lt_of_lt_of_le (Finset.mem_range.mp hj) (Nat.le_of_lt_succ hi)
        exact (integral_const_mul _ _).trans (by rw [ih j hjn, mul_zero])
      rw [expand, integral_add hf hsum, integral_finsetSum _ (fun j _ => hterm j), hzero,
        add_zero, sub_self]

theorem exists_signed_unit (n : ℕ) :
    ∃ g : ℝ → ℝ, Measurable g ∧ (∀ x, |g x| ≤ 1) ∧ (∀ x ∈ Ioc 0 1, |g x| = 1) ∧
      (∀ i ≤ n, (∫ x in (0 : ℝ)..1, x ^ i * g x) = 0) := by
  let h := ((2 : ℝ) ^ (n + 1))⁻¹
  have hh : 0 ≤ h := by unfold h; positivity
  have hl : length h (n + 1) = 1 := by
    unfold length h
    exact mul_inv_cancel₀ (by positivity)
  obtain ⟨hin, hout⟩ := signedStep_support h hh (n + 1)
  refine ⟨signedStep h (n + 1), signedStep_measurable _ _, signedStep_abs_le h hh _, ?_, ?_⟩
  · intro x hx
    rw [← hl] at hx
    rcases hin x hx with hv | hv <;> simp [hv]
  · intro i hi
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_indicator measurableSet_Ioc]
    have hf : (Ioc 0 (1 : ℝ)).indicator (fun x => x ^ i * signedStep h (n + 1) x) =
        fun x => x ^ i * signedStep h (n + 1) x := by
      funext x
      by_cases hx : x ∈ Ioc 0 (1 : ℝ)
      · exact indicator_of_mem hx _
      · rw [indicator_of_notMem hx, hout x (by simpa only [hl] using hx), mul_zero]
    rw [hf]
    exact moments_zero h hh (n + 1) i (Nat.lt_succ_of_le hi)

end

end SignedMoments

open OMA.S_mo_207449

namespace SignedMoments

private noncomputable abbrev μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)

private theorem μ_mass : μ univ = 1 := by
  simp [μ, Real.volume_Ioc]

private theorem norm_one {p : ℝ≥0∞} (hp : p ≠ 0) : eLpNorm (fun _ : ℝ => (1 : ℝ)) p μ = 1 := by
  have hμ : μ ≠ 0 := by
    intro h
    simpa [h] using μ_mass
  rw [eLpNorm_const _ hp hμ, μ_mass]
  simp

private theorem profile_integrable (f : Profile) (i : ℕ) :
    Integrable (fun x : ℝ => x ^ i * f.val x) μ := by
  change IntegrableOn _ (Ioc (0 : ℝ) 1) volume
  apply Measure.integrableOn_of_bounded (M := 1) measure_Ioc_lt_top.ne
    ((measurable_id.pow_const i).mul f.property.1).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) 1))] with x hx
  have hfx := f.property.2 x
  change ‖x ^ i * f.val x‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hx.1.le _) hfx.1)]
  exact mul_le_one₀ (pow_le_one₀ hx.1.le hx.2) hfx.1 hfx.2

private theorem profiles_close (f g : Profile) {p : ℝ≥0∞} (hp : p ≠ 0) :
    eLpNorm (fun x => f.val x - g.val x) p μ ≤ 1 := by
  rw [← norm_one hp]
  apply eLpNorm_mono
  intro x
  have hf := f.property.2 x
  have hg := g.property.2 x
  change |f.val x - g.val x| ≤ |(1 : ℝ)|
  rw [abs_one]
  exact abs_le.mpr ⟨by linarith [hf.1, hg.2], by linarith [hf.2, hg.1]⟩

private theorem exists_extremal_profiles (n : ℕ) {p : ℝ≥0∞} (hp : p ≠ 0) :
    ∃ f g : Profile, (∀ i : Fin (n + 1), moment f i = moment g i) ∧
      eLpNorm (fun x => f.val x - g.val x) p μ = 1 := by
  obtain ⟨b, hb, hbound, habs, hzero⟩ := exists_signed_unit n
  let f : Profile := ⟨fun x => (1 + b x) / 2, (measurable_const.add hb).div_const _, fun x => by
    obtain ⟨lo, hi⟩ := abs_le.mp (hbound x)
    exact ⟨by linarith, by linarith⟩⟩
  let g : Profile := ⟨fun x => (1 - b x) / 2, (measurable_const.sub hb).div_const _, fun x => by
    obtain ⟨lo, hi⟩ := abs_le.mp (hbound x)
    exact ⟨by linarith, by linarith⟩⟩
  have he (x : ℝ) : f.val x - g.val x = b x := by dsimp [f, g]; ring
  refine ⟨f, g, ?_, ?_⟩
  · intro i
    apply sub_eq_zero.mp
    simp only [moment, intervalIntegral.integral_of_le zero_le_one]
    rw [← integral_sub (profile_integrable f i) (profile_integrable g i)]
    simp_rw [← mul_sub, he]
    simpa only [intervalIntegral.integral_of_le zero_le_one] using hzero i (Nat.le_of_lt_succ i.isLt)
  · rw [← norm_one hp]
    apply eLpNorm_congr_norm_ae
    filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) 1))] with x hx
    rw [he, Real.norm_eq_abs, habs x hx]
    norm_num [Real.norm_eq_abs]

private def zeroProfile : Profile := ⟨fun _ => 0, measurable_const, fun _ => ⟨le_rfl, zero_le_one⟩⟩

private theorem zero_moment_implies_zero (f : Profile) (h : moment f 0 = moment zeroProfile 0) :
    f.val =ᵐ[μ] (fun _ => 0) := by
  have hfi : Integrable f.val μ := by simpa using profile_integrable f 0
  apply (integral_eq_zero_iff_of_nonneg (fun x => (f.property.2 x).1) hfi).1
  simpa [moment, zeroProfile, intervalIntegral.integral_of_le zero_le_one, μ] using h

theorem diameters (n : ℕ) (p : ℝ≥0∞) (hp : p ≠ 0) :
    (⨆ f : Profile, diameter n p (fun i => moment f i)) = 1 ∧
    (⨅ f : Profile, diameter n p (fun i => moment f i)) = 0 := by
  constructor
  · apply le_antisymm
    · refine iSup_le fun f => iSup_le fun a => iSup_le fun b => ?_
      exact profiles_close a.val b.val hp
    · obtain ⟨f, g, hfg, hnorm⟩ := exists_extremal_profiles n hp
      refine le_iSup_of_le f ?_
      have h : eLpNorm (fun x => f.val x - g.val x) p μ ≤ diameter n p (fun i => moment f i) := by
        unfold diameter
        exact le_iSup_of_le ⟨f, fun _ => rfl⟩ (le_iSup_of_le ⟨g, fun i => (hfg i).symm⟩ le_rfl)
      exact hnorm.symm.trans_le h
  · apply le_antisymm (iInf_le_of_le zeroProfile ?_) (by exact bot_le)
    refine iSup_le fun a => iSup_le fun b => ?_
    have ha := zero_moment_implies_zero a.val (a.property 0)
    have hb := zero_moment_implies_zero b.val (b.property 0)
    have hz : (fun x => a.val.val x - b.val.val x) =ᵐ[μ] (fun _ => 0) := by
      filter_upwards [ha, hb] with x hax hbx
      simp [hax, hbx]
    exact (eLpNorm_congr_ae hz).trans eLpNorm_zero' |>.le

end SignedMoments

theorem OMA.solution : type_of% @OMA.S_mo_207449.main := by
  intro n p hp
  apply SignedMoments.diameters n p
  rcases hp with rfl | rfl | rfl <;> norm_num
