import OMAReductions.R_mo_403839_R1

/-!
Integrate the prime staircase one jump at a time and remove the smooth
logarithmic integral by an explicit primitive. This leaves only the initial
integrability and a weighted endpoint estimate for the prime sum.

Credit: @para1lel. Parent reduction by @ewelinalubas (PR #225211).
-/

open Asymptotics Filter MeasureTheory Set OMA.S_mo_403839
open scoped Topology Asymptotics

namespace OMA.R_mo_403839_R1_H2_R1

/-- Integrability across the initial interval containing the principal-value singularity. -/
def H1 : Prop := IntervalIntegrable (fun t => primeCountingError t / t) volume 0 2

/-- Endpoint cancellation between the weighted prime count and the logarithmic integral. -/
def H2 : Prop :=
  (fun x : ℝ => (logarithmicIntegral x - (Nat.primeCounting ⌊x⌋₊ : ℝ)) * Real.log x - x +
    ∑ p ∈ (⌊x⌋₊ : ℕ).primesLE, Real.log (p : ℝ)) =O[atTop]
    (fun x : ℝ => Real.sqrt x * Real.log (Real.log (Real.log x)) / Real.log x)

section

private theorem inv_interval {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable (fun t : ℝ => t⁻¹) volume 2 x := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hx]
  exact continuousOn_id.inv₀ fun t ht => (show 0 < t by linarith [ht.1]).ne'

private theorem prime_integral {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable (fun t : ℝ => (Nat.primeCounting ⌊t⌋₊ : ℝ) / t) volume 2 x ∧
    (∫ t in (2 : ℝ)..x, (Nat.primeCounting ⌊t⌋₊ : ℝ) / t) =
      (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x -
        ∑ p ∈ (⌊x⌋₊ : ℕ).primesLE, Real.log (p : ℝ) := by
  classical
  let S := (⌊x⌋₊ : ℕ).primesLE
  let f (p : ℕ) := (Set.Ici (p : ℝ)).indicator (fun t : ℝ => t⁻¹)
  have eq : EqOn (fun t => ∑ p ∈ S, f p t)
      (fun t : ℝ => (Nat.primeCounting ⌊t⌋₊ : ℝ) / t) (Ioc 2 x) := by
    intro t ht
    have ht0 : 0 ≤ t := by linarith [ht.1]
    have sub : (⌊t⌋₊ : ℕ).primesLE ⊆ S := Nat.primesLE_mono (Nat.floor_mono ht.2)
    have hfilter : S.filter (fun p : ℕ => (p : ℝ) ≤ t) = (⌊t⌋₊ : ℕ).primesLE := by
      ext p
      rw [Finset.mem_filter]
      exact ⟨fun h => Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff ht0).mpr h.2,
          (Nat.mem_primesLE.mp h.1).2⟩,
        fun h => ⟨sub h, (Nat.le_floor_iff ht0).mp (Nat.mem_primesLE.mp h).1⟩⟩
    simp only [f, Set.indicator, Set.mem_Ici, ← Finset.sum_filter, hfilter, Finset.sum_const,
      nsmul_eq_mul, Nat.primesLE_card_eq_primeCounting, div_eq_mul_inv]
  have hi (p : ℕ) : IntervalIntegrable (f p) volume 2 x := by
    rw [intervalIntegrable_iff, uIoc_of_le hx]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hx |>.mp (inv_interval hx)).indicator
      measurableSet_Ici
  have isum : IntervalIntegrable (fun t => ∑ p ∈ S, f p t) volume 2 x := by
    rw [show (fun t => ∑ p ∈ S, f p t) = ∑ p ∈ S, f p from funext fun _ =>
      (Finset.sum_apply _ _ _).symm]
    exact IntervalIntegrable.sum S (fun p _ => hi p)
  have eint (p : ℕ) (hp : p ∈ S) : (∫ t in (2 : ℝ)..x, f p t) = Real.log x - Real.log p := by
    obtain ⟨hpx, hprime⟩ := Nat.mem_primesLE.mp hp
    have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
    have hpx' : (p : ℝ) ≤ x := (Nat.le_floor_iff (by linarith)).mp hpx
    have ha : (0 : ℝ) < p := by linarith
    have hb : 0 < x := by linarith
    have hae : f p =ᵐ[volume] (Set.Ioi (p : ℝ)).indicator (fun t : ℝ => t⁻¹) := by
      filter_upwards [volume.ae_ne (p : ℝ)] with t ht
      simp [f, Set.indicator, Set.mem_Ici, Set.mem_Ioi, le_iff_lt_or_eq, Ne.symm ht]
    calc
      _ = ∫ t in (2 : ℝ)..x, (Set.Ioi (p : ℝ)).indicator (fun s : ℝ => s⁻¹) t :=
        intervalIntegral.integral_congr_ae (hae.mono fun _ h _ => h)
      _ = ∫ t in (p : ℝ)..x, t⁻¹ := by
        have hs : Set.Ioi (p : ℝ) ∩ Set.Ioc 2 x = Set.Ioc (p : ℝ) x := by
          ext t
          exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hp₂.trans_lt h.1, h.2⟩⟩
        rw [intervalIntegral.integral_of_le hx, intervalIntegral.integral_of_le hpx',
          MeasureTheory.integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi, hs]
      _ = _ := by rw [integral_inv_of_pos ha hb, Real.log_div hb.ne' ha.ne']
  refine ⟨isum.congr (by simpa only [uIoc_of_le hx] using eq), ?_⟩
  calc
    _ = ∫ t in (2 : ℝ)..x, ∑ p ∈ S, f p t :=
      intervalIntegral.integral_congr_Ioo_of_le hx (fun t ht => eq.symm ⟨ht.1, ht.2.le⟩)
    _ = ∑ p ∈ S, (Real.log x - Real.log p) := by
      rw [intervalIntegral.integral_finsetSum (fun p _ => hi p)]
      exact Finset.sum_congr rfl eint
    _ = _ := by simp [S, Finset.sum_sub_distrib, Nat.primesLE_card_eq_primeCounting]

private theorem li_hasDeriv {x : ℝ} (hx : 1 < x) :
    HasDerivAt logarithmicIntegral (1 / Real.log x) x := by
  let f (t : ℝ) := 1 / Real.log t
  have continuousF : ContinuousOn f (Ioi (1 : ℝ)) :=
    continuousOn_const.div (Real.continuousOn_log.mono fun t ht => ne_of_gt (lt_trans zero_lt_one ht))
      (fun t ht => (Real.log_pos ht).ne')
  have hi : IntervalIntegrable f volume 2 x := by
    apply ContinuousOn.intervalIntegrable
    apply continuousF.mono
    intro t ht
    exact (lt_min (by norm_num) hx).trans_le ht.1
  have hct : ContinuousAt f x := continuousF.continuousAt (Ioi_mem_nhds hx)
  have hmeas : Measurable f := measurable_const.div Real.measurable_log
  have hd := intervalIntegral.integral_hasDerivAt_right hi hmeas.stronglyMeasurable.stronglyMeasurableAtFilter hct
  apply (hd.const_add (∫ u in Ioo (0 : ℝ) 1,
    (1 / Real.log (1 + u) + 1 / Real.log (1 - u)))).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with t ht
  have ht' : 1 < t := ht
  simp [logarithmicIntegral, not_lt_of_ge ht'.le, ht'.ne', f]

private theorem li_integral {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable (fun t : ℝ => logarithmicIntegral t / t) volume 2 x ∧
    (∫ t in (2 : ℝ)..x, logarithmicIntegral t / t) =
      logarithmicIntegral x * Real.log x - x - (logarithmicIntegral 2 * Real.log 2 - 2) := by
  have hdiff (t : ℝ) (ht : t ∈ uIcc (2 : ℝ) x) :
      HasDerivAt (fun z => logarithmicIntegral z * Real.log z - z) (logarithmicIntegral t / t) t := by
    rw [uIcc_of_le hx] at ht
    have ht' : 1 < t := by linarith [ht.1]
    have ht0 : 0 < t := by linarith
    have h := ((li_hasDeriv ht').fun_mul (Real.hasDerivAt_log ht0.ne')).fun_sub (hasDerivAt_id t)
    have he : 1 / Real.log t * Real.log t + logarithmicIntegral t * t⁻¹ - 1 =
        logarithmicIntegral t / t := by
      rw [one_div, inv_mul_cancel₀ (Real.log_pos ht').ne', div_eq_mul_inv]
      ring
    rw [he] at h
    exact h
  have hi : IntervalIntegrable (fun t : ℝ => logarithmicIntegral t / t) volume 2 x := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hx]
    intro t ht
    have ht' : 1 < t := by linarith [ht.1]
    exact ((li_hasDeriv ht').continuousAt.div continuousAt_id (show t ≠ 0 by linarith)).continuousWithinAt
  exact ⟨hi, intervalIntegral.integral_eq_sub_of_hasDerivAt hdiff hi⟩

private theorem scale_eventually_ge_one : ∀ᶠ x : ℝ in atTop,
    1 ≤ Real.sqrt x * Real.log (Real.log (Real.log x)) / Real.log x := by
  have hpow := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound
    (by norm_num : (0 : ℝ) < 1)
  have hlog := (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)).eventually_ge_atTop 1
  filter_upwards [hpow, hlog, eventually_gt_atTop (1 : ℝ)] with x hpx hlx hx
  change 1 ≤ Real.log (Real.log (Real.log x)) at hlx
  have hlogpos := Real.log_pos hx
  rw [Real.norm_eq_abs, abs_of_pos hlogpos, ← Real.sqrt_eq_rpow, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg x), one_mul] at hpx
  apply (le_div_iff₀ hlogpos).mpr
  rw [one_mul]
  exact hpx.trans (le_mul_of_one_le_right (Real.sqrt_nonneg x) hlx)

theorem main : H1 → H2 → OMA.R_mo_403839_R1.H2 := by
  intro initial endpoint
  let c := (∫ t in (0 : ℝ)..2, primeCountingError t / t) -
    (logarithmicIntegral 2 * Real.log 2 - 2)
  let scale := fun x : ℝ => Real.sqrt x * Real.log (Real.log (Real.log x)) / Real.log x
  have hconst : (fun _ : ℝ => c) =O[atTop] scale := by
    refine isBigO_iff.mpr ⟨‖c‖, ?_⟩
    filter_upwards [scale_eventually_ge_one] with x hx
    change 1 ≤ scale x at hx
    rw [Real.norm_eq_abs (scale x), abs_of_nonneg (zero_le_one.trans hx)]
    exact le_mul_of_one_le_right (norm_nonneg c) hx
  change (fun x : ℝ => ∫ t in (0 : ℝ)..x, primeCountingError t / t) =O[atTop] scale
  apply (endpoint.add hconst).congr'
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    obtain ⟨hp, hep⟩ := prime_integral hx
    obtain ⟨hl, hel⟩ := li_integral hx
    have heq : (fun t : ℝ => primeCountingError t / t) =
        fun t => logarithmicIntegral t / t - (Nat.primeCounting ⌊t⌋₊ : ℝ) / t := by
      funext t
      exact sub_div _ _ _
    have hright : IntervalIntegrable (fun t => primeCountingError t / t) volume 2 x :=
      heq.symm ▸ hl.sub hp
    have hs : (∫ t in (2 : ℝ)..x, primeCountingError t / t) =
        (logarithmicIntegral x * Real.log x - x - (logarithmicIntegral 2 * Real.log 2 - 2)) -
          ((Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x -
            ∑ p ∈ (⌊x⌋₊ : ℕ).primesLE, Real.log (p : ℝ)) := by
      rw [heq, intervalIntegral.integral_sub hl hp, hel, hep]
    rw [← intervalIntegral.integral_add_adjacent_intervals initial hright, hs]
    dsimp only [c]
    ring
  · rfl

end

end OMA.R_mo_403839_R1_H2_R1
