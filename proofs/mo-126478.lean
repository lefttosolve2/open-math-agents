import OMAStatements.S_mo_126478
import Mathlib

open OMA.S_mo_126478
open MeasureTheory

lemma hv15_ptA (a k T s y w : ℝ) (ha : 0 < a) (hk : 0 ≤ k) (hT : 0 < T) (hs : 0 ≤ s)
    (hss : s ≤ T / a) (hw : 0 ≤ w) (h : |y - a| ≤ s ^ 2 * w) :
    k / T ^ 2 * a ≤ k / a ^ 2 * w + k / T ^ 2 * y := by
  have h1 : a - y ≤ s ^ 2 * w := le_trans (by rw [abs_sub_comm]; exact le_abs_self _) h
  have h2 : s * a ≤ T := by rwa [le_div_iff₀ ha] at hss
  have h3 : s ^ 2 * a ^ 2 ≤ T ^ 2 := by
    have := mul_le_mul h2 h2 (by positivity) hT.le
    nlinarith
  have h4 : k / T ^ 2 * (a - y) ≤ k / a ^ 2 * w := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left h1 hk
    have h5 : k * (a - y) * a ^ 2 ≤ k * (s ^ 2 * w) * a ^ 2 :=
      mul_le_mul_of_nonneg_right this (by positivity)
    have h6 : k * w * (s ^ 2 * a ^ 2) ≤ k * w * T ^ 2 :=
      mul_le_mul_of_nonneg_left h3 (mul_nonneg hk hw)
    nlinarith
  nlinarith

lemma hv15_ptB (a k T s y w : ℝ) (ha : 0 < a) (hk : 0 ≤ k) (hT : 0 < T) (hs : 0 < s)
    (hss : T / a ≤ s) (hy : 0 ≤ y) (h : |y - a| ≤ s ^ 2 * w) :
    k / (a * s ^ 2) ≤ k / a ^ 2 * w + k / T ^ 2 * y := by
  have h1 : a - y ≤ s ^ 2 * w := le_trans (by rw [abs_sub_comm]; exact le_abs_self _) h
  have h2 : T ≤ s * a := by rwa [div_le_iff₀ ha] at hss
  have h3 : T ^ 2 ≤ a ^ 2 * s ^ 2 := by
    have := mul_le_mul h2 h2 hT.le (by positivity)
    nlinarith
  have e : k / (a * s ^ 2) = k / (a ^ 2 * s ^ 2) * (a - y) + k / (a ^ 2 * s ^ 2) * y := by
    field_simp; ring
  have h4 : k / (a ^ 2 * s ^ 2) * (a - y) ≤ k / a ^ 2 * w := by
    calc k / (a ^ 2 * s ^ 2) * (a - y) ≤ k / (a ^ 2 * s ^ 2) * (s ^ 2 * w) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = k / a ^ 2 * w := by field_simp
  have h5 : k / (a ^ 2 * s ^ 2) * y ≤ k / T ^ 2 * y := by
    apply mul_le_mul_of_nonneg_right _ hy
    exact div_le_div_of_nonneg_left hk (by positivity) h3
  linarith

lemma hv15_path (a t : ℝ) (ha : 0 < a) (ht : 0 < t) (y w : ℝ → ℝ)
    (iy : IntervalIntegrable y volume 0 t) (iw : IntervalIntegrable w volume 0 t)
    (hy : ∀ s ∈ Set.Icc (0:ℝ) t, 0 ≤ y s) (hw : ∀ s ∈ Set.Icc (0:ℝ) t, 0 ≤ w s)
    (h : ∀ s ∈ Set.Icc (0:ℝ) t, |y s - a| ≤ s ^ 2 * w s) :
    t / (∫ s in (0:ℝ)..t, y s) ≤ 2 / a + (4 * t / a ^ 2) * (∫ s in (0:ℝ)..t, w s) := by
  have hT0 : 0 ≤ ∫ s in (0:ℝ)..t, y s := intervalIntegral.integral_nonneg ht.le hy
  have hW0 : 0 ≤ ∫ s in (0:ℝ)..t, w s := intervalIntegral.integral_nonneg ht.le hw
  have hR : 2 / a ≤ 2 / a + (4 * t / a ^ 2) * (∫ s in (0:ℝ)..t, w s) := by
    have : 0 ≤ (4 * t / a ^ 2) * (∫ s in (0:ℝ)..t, w s) := mul_nonneg (by positivity) hW0
    linarith
  set T := ∫ s in (0:ℝ)..t, y s with hTdef
  set W := ∫ s in (0:ℝ)..t, w s with hWdef
  rcases eq_or_lt_of_le hT0 with hT | hT
  · rw [← hT, div_zero]; linarith [show (0:ℝ) < 2 / a by positivity]
  by_cases hbig : a * t / 2 < T
  · have : t / T ≤ 2 / a := by
      rw [div_le_div_iff₀ hT ha]; linarith
    linarith
  push_neg at hbig
  set k := 4 * t with hk
  have hk0 : 0 ≤ k := by positivity
  set ss := T / a with hss
  have hss0 : 0 < ss := by positivity
  have hsst : ss ≤ t := by rw [hss, div_le_iff₀ ha]; nlinarith
  have isub : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ t → ∀ f : ℝ → ℝ, IntervalIntegrable f volume 0 t →
      IntervalIntegrable f volume u v := by
    intro u v hu huv hv f hf
    apply hf.mono_set
    rw [Set.uIcc_of_le huv, Set.uIcc_of_le ht.le]
    exact Set.Icc_subset_Icc hu hv
  have ig : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ t →
      IntervalIntegrable (fun s => k / a ^ 2 * w s + k / T ^ 2 * y s) volume u v := by
    intro u v hu huv hv
    exact ((isub u v hu huv hv w iw).const_mul _).add ((isub u v hu huv hv y iy).const_mul _)
  have hsplit : (∫ s in (0:ℝ)..ss, (k / a ^ 2 * w s + k / T ^ 2 * y s))
      + (∫ s in ss..t, (k / a ^ 2 * w s + k / T ^ 2 * y s))
      = k / a ^ 2 * W + k / T ^ 2 * T := by
    rw [intervalIntegral.integral_add_adjacent_intervals (ig 0 ss le_rfl hss0.le hsst)
      (ig ss t hss0.le hsst le_rfl), intervalIntegral.integral_add (iw.const_mul _) (iy.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hp1 : k / T ^ 2 * a * ss ≤ ∫ s in (0:ℝ)..ss, (k / a ^ 2 * w s + k / T ^ 2 * y s) := by
    have := intervalIntegral.integral_mono_on hss0.le intervalIntegrable_const
      (ig 0 ss le_rfl hss0.le hsst) (f := fun _ => k / T ^ 2 * a) (fun s hs => by
        have hs' : s ∈ Set.Icc (0:ℝ) t := ⟨hs.1, hs.2.trans hsst⟩
        exact hv15_ptA a k T s (y s) (w s) ha hk0 hT hs.1 hs.2 (hw s hs') (h s hs'))
    calc k / T ^ 2 * a * ss = ∫ _s in (0:ℝ)..ss, k / T ^ 2 * a := by simp; ring
      _ ≤ _ := this
  have hint : ∫ s in ss..t, k / (a * s ^ 2) = k / a * (1 / ss - 1 / t) := by
    have hd : ∀ x ∈ Set.uIcc ss t, HasDerivAt (fun s => -(k / a) / s) (k / (a * x ^ 2)) x := by
      intro x hx
      rw [Set.uIcc_of_le hsst] at hx
      have hx0 : x ≠ 0 := (lt_of_lt_of_le hss0 hx.1).ne'
      have := (hasDerivAt_inv hx0).const_mul (-(k / a))
      refine (this.congr_deriv ?_).congr_of_eventuallyEq ?_
      · field_simp
      · exact Filter.Eventually.of_forall fun z => by simp [div_eq_mul_inv]
    have hc : ContinuousOn (fun s => k / (a * s ^ 2)) (Set.uIcc ss t) := by
      intro x hx
      rw [Set.uIcc_of_le hsst] at hx
      have hx0 : x ≠ 0 := (lt_of_lt_of_le hss0 hx.1).ne'
      apply ContinuousAt.continuousWithinAt
      apply continuousAt_const.div (by fun_prop)
      positivity
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
    field_simp
    ring
  have hp2 : k / a * (1 / ss - 1 / t) ≤ ∫ s in ss..t, (k / a ^ 2 * w s + k / T ^ 2 * y s) := by
    rw [← hint]
    have hc : ContinuousOn (fun s => k / (a * s ^ 2)) (Set.uIcc ss t) := by
      intro x hx
      rw [Set.uIcc_of_le hsst] at hx
      have hx0 : x ≠ 0 := (lt_of_lt_of_le hss0 hx.1).ne'
      apply ContinuousAt.continuousWithinAt
      apply continuousAt_const.div (by fun_prop)
      positivity
    apply intervalIntegral.integral_mono_on hsst hc.intervalIntegrable (ig ss t hss0.le hsst le_rfl)
    intro s hs
    have hs' : s ∈ Set.Icc (0:ℝ) t := ⟨hss0.le.trans hs.1, hs.2⟩
    exact hv15_ptB a k T s (y s) (w s) ha hk0 hT (lt_of_lt_of_le hss0 hs.1) hs.1 (hy s hs') (h s hs')
  have e1 : k / T ^ 2 * a * ss = k / T := by rw [hss]; field_simp
  have e2 : k / a * (1 / ss - 1 / t) = k / T - k / (a * t) := by rw [hss]; field_simp
  have e3 : k / T ^ 2 * T = k / T := by field_simp
  have hmain : k / T - 4 / a ≤ k / a ^ 2 * W := by
    have e4 : k / (a * t) = 4 / a := by rw [hk]; field_simp
    linarith
  have hfin : t / T - 2 / a ≤ k / T - 4 / a := by
    rw [hk]
    have : 2 / a ≤ 3 * t / T := by
      rw [div_le_div_iff₀ ha hT]; nlinarith
    have e5 : 4 * t / T = t / T + 3 * t / T := by ring
    have e6 : 4 / a = 2 / a + 2 / a := by ring
    linarith
  rw [hk] at hmain
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_126478.main := by
  intro Ω _ P _ σ X x0 t w hσ ht hσ0 hX iy iw hw0 hmod hmeas hint
  have ha : 0 < σ x0 ^ 2 := by positivity
  have hpt : ∀ ω, t / timeEnergy σ X t ω ≤
      2 / (σ x0) ^ 2 + (4 * t / (σ x0) ^ 4) * timeWeight w t ω := by
    intro ω
    have := hv15_path (σ x0 ^ 2) t ha ht (fun s => σ (X s ω) ^ 2) (fun s => w s ω) (iy ω) (iw ω)
      (fun s _ => sq_nonneg _) (fun s hs => hw0 ω s hs) (fun s hs => hmod ω s hs)
    unfold timeEnergy timeWeight
    rw [show (σ x0) ^ 4 = (σ x0 ^ 2) ^ 2 by ring]
    exact this
  have hnn : ∀ ω, 0 ≤ t / timeEnergy σ X t ω := fun ω =>
    div_nonneg ht.le (intervalIntegral.integral_nonneg ht.le (fun s _ => sq_nonneg _))
  have hg : Integrable (fun ω => 2 / (σ x0) ^ 2 + (4 * t / (σ x0) ^ 4) * timeWeight w t ω) P :=
    (integrable_const _).add (hint.const_mul _)
  have hI : Integrable (fun ω => t / timeEnergy σ X t ω) P := by
    refine hg.mono' (measurable_const.div hmeas).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hnn ω)]; exact hpt ω
  refine ⟨hI, ?_⟩
  calc ∫ ω, t / timeEnergy σ X t ω ∂P
      ≤ ∫ ω, (2 / (σ x0) ^ 2 + (4 * t / (σ x0) ^ 4) * timeWeight w t ω) ∂P :=
        integral_mono hI hg hpt
    _ = 2 / (σ x0) ^ 2 + (4 * t / (σ x0) ^ 4) * (∫ ω, timeWeight w t ω ∂P) := by
        rw [integral_add (integrable_const _) (hint.const_mul _), integral_const, integral_const_mul]
        simp
