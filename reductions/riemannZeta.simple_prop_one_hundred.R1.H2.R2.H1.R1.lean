import OMAReductions.R_riemannZeta_simple_prop_one_hundred_R1_H2_R2
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
Split the positive-spacing bound into the classical Fourier band and its
complement. The complementary estimate is only needed for smooth cutoffs
of the tested intervals. The finite pair sums preserve every multiplicity.
A compactness argument makes the final lower bound uniform in the threshold.
-/

noncomputable section

namespace OMA.R_riemannZeta_simple_prop_one_hundred_R1_H2_R2_H1_R1

open MeasureTheory Filter Set ZetaZeros
open scoped BigOperators Topology FourierTransform SchwartzMap ContDiff

lemma integral_sub_le {D : ℝ → ℝ} (hD : Continuous D)
    (hD₁ : ∀ x, D x ≤ 1) {a b : ℝ} (hab : a ≤ b) :
    (∫ x in 0..b, D x) - (∫ x in 0..a, D x) ≤ b - a := by
  rw [intervalIntegral.integral_interval_sub_left (hD.intervalIntegrable 0 b)
    (hD.intervalIntegrable 0 a)]
  have le := intervalIntegral.integral_mono_on (μ := volume) hab
    (hD.intervalIntegrable a b) intervalIntegrable_const
    (fun x _ => hD₁ x)
  simpa using le

/-- A smooth below-indicator test with an explicit loss at the two endpoints. -/
lemma smooth_test {D : ℝ → ℝ} (hD : Continuous D) (hD₀ : ∀ x, 0 ≤ D x)
    (hD₁ : ∀ x, D x ≤ 1) {u δ : ℝ} (hδ : 0 < δ) (hδu : 2 * δ < u) :
    let b : ContDiffBump (u / 2) := ⟨u / 2 - δ, u / 2, by linarith, by linarith⟩
    ∃ f : 𝓢(ℝ, ℂ),
      (∀ x, f x = (b x : ℂ)) ∧
      (∀ x, (f x).re ≤ 1) ∧
      (∀ x, x ≤ 0 ∨ u ≤ x → f x = 0) ∧
      (∫ x in 0..u, D x) - 2 * δ ≤ ∫ x, (f x).re * D x := by
  let b : ContDiffBump (u / 2) := ⟨u / 2 - δ, u / 2, by linarith, by linarith⟩
  have hs : HasCompactSupport (fun x => (b x : ℂ)) := by
    have he : Function.support (fun x => (b x : ℂ)) = Function.support (fun x => b x) := by
      ext x
      simp [Function.mem_support]
    unfold HasCompactSupport tsupport
    rw [he]
    exact b.hasCompactSupport
  have hcd : ContDiff ℝ ∞ (fun x => (b x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (b.contDiff (n := ⊤))
  have hz {x : ℝ} (hx : x ≤ 0 ∨ u ≤ x) : b x = 0 := by
    apply b.zero_of_le_dist
    change u / 2 ≤ dist x (u / 2)
    rw [Real.dist_eq, le_abs]
    rcases hx with h | h
    · right
      linarith
    · left
      linarith
  refine ⟨hs.toSchwartzMap hcd, fun _ => rfl, fun x => b.le_one,
    fun x hx => by change (b x : ℂ) = 0; simp [hz hx], ?_⟩
  have hplateau {x : ℝ} (hx : x ∈ Icc δ (u - δ)) : b x = 1 := by
    apply b.one_of_mem_closedBall
    change dist x (u / 2) ≤ u / 2 - δ
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hx.1, hx.2]
  have hfg : Continuous (fun x => b x * D x) := b.continuous.mul hD
  have hrestrict : (∫ x, b x * D x) = ∫ x in (0 : ℝ)..u, b x * D x := by
    rw [intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ u)]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have : x ≤ 0 ∨ u ≤ x := by
      by_contra! h
      exact hx ⟨h.1, h.2.le⟩
    simp [hz this]
  have hplateau' : (∫ x in δ..u - δ, b x * D x) = ∫ x in δ..u - δ, D x := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hx' : x ∈ Icc δ (u - δ) := by simpa [uIcc_of_le (by linarith : δ ≤ u - δ)] using hx
    simp [hplateau hx']
  have hmono := intervalIntegral.integral_mono_interval (μ := volume)
    hδ.le (by linarith : δ ≤ u - δ) (by linarith : u - δ ≤ u)
    (f := fun x => b x * D x) (ae_of_all _ fun x => mul_nonneg b.nonneg (hD₀ x))
    (hfg.intervalIntegrable 0 u)
  have hleft := integral_sub_le hD hD₁ hδ.le
  have hright := integral_sub_le hD hD₁ (a := u - δ) (b := u) (by linarith)
  have hmid := intervalIntegral.integral_interval_sub_left (μ := volume)
    (hD.intervalIntegrable 0 (u - δ))
    (hD.intervalIntegrable 0 δ)
  change (∫ x in 0..u, D x) - 2 * δ ≤ ∫ x, b x * D x
  rw [hrestrict]
  rw [hplateau', ← hmid] at hmono
  simp only [intervalIntegral.integral_same, sub_zero] at hleft
  linarith

lemma finite_pair_test_le (Z : Finset ℂ) (m : ℂ → ℝ) (hm : ∀ z, 0 ≤ m z)
    {L u : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf1 : ∀ x, f x ≤ 1) (hf0 : ∀ x, x ≤ 0 ∨ u ≤ x → f x = 0) :
    (∑ z ∈ Z, ∑ w ∈ Z, m z * m w * f ((w.im - z.im) * L)) ≤
      ∑ z ∈ Z, ∑ w ∈ Z,
        if z.im < w.im ∧ (w.im - z.im) * L ≤ u then m z * m w else 0 := by
  apply Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun w _ => ?_
  by_cases h : z.im < w.im ∧ (w.im - z.im) * L ≤ u
  · rw [if_pos h]
    exact mul_le_of_le_one_right (mul_nonneg (hm z) (hm w)) (hf1 _)
  · rw [if_neg h, hf0]
    · simp
    · by_contra! hh
      exact h ⟨sub_pos.mp ((mul_pos_iff_of_pos_right hL).mp hh.1), hh.2.le⟩

lemma compact_uniform_lower (a b : ℝ) (mass : ℝ → ℝ)
    (hmass : ∀ ⦃u v⦄, u ≤ v → mass v - mass u ≤ v - u)
    (C : ℝ → ℝ → ℝ) (W : ℝ → ℝ)
    (hW : ∀ᶠ T : ℝ in atTop, 0 ≤ W T) (hC : ∀ T, Monotone (C T))
    (hpoint : ∀ v : ℝ, 0 < v → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ T : ℝ in atTop, (mass v - ε) * W T ≤ C T v)
    (ha : 0 < a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ u ∈ Icc a b, (mass u - ε) * W T ≤ C T u := by
  let U : {v : ℝ // 0 < v} → Set ℝ := fun v => Ioo v.1 (v.1 + ε / 2)
  have hcover : Icc a b ⊆ ⋃ v, U v := by
    intro u hu
    have hu0 : 0 < u := ha.trans_le hu.1
    let d := min (u / 2) (ε / 4)
    have hd : 0 < d := lt_min (by positivity) (by positivity)
    have hdu : d ≤ u / 2 := min_le_left _ _
    have hdε : d ≤ ε / 4 := min_le_right _ _
    refine mem_iUnion.mpr ⟨⟨u - d, by linarith⟩, ?_⟩
    change u - d < u ∧ u < u - d + ε / 2
    constructor <;> linarith
  obtain ⟨S, hS⟩ := isCompact_Icc.elim_finite_subcover U (fun _ => isOpen_Ioo) hcover
  have hfinite : ∀ᶠ T : ℝ in atTop, ∀ v ∈ S, (mass v.1 - ε / 2) * W T ≤ C T v.1 := by
    rw [Filter.eventually_all_finset]
    intro v hv
    exact hpoint v.1 v.2 _ (by positivity)
  filter_upwards [hW, hfinite] with T hWT hT u hu
  have huS := hS hu
  simp only [mem_iUnion] at huS
  obtain ⟨v, hvS, hv⟩ := huS
  have hv' : v.1 < u ∧ u < v.1 + ε / 2 := hv
  have h := hmass hv'.1.le
  exact (mul_le_mul_of_nonneg_right (by linarith) hWT).trans ((hT v hvS).trans (hC T hv'.1.le))

lemma reference_integrable {D : ℝ → ℝ} (hD : Continuous D)
    (hD₀ : ∀ x, 0 ≤ D x) (hD₁ : ∀ x, D x ≤ 1) (f : 𝓢(ℝ, ℂ)) :
    Integrable (fun x => (f x).re * D x) := by
  refine (Complex.reCLM.integrable_comp f.integrable).mono ?_ ?_
  · exact ((Complex.continuous_re.comp f.continuous).mul hD).aestronglyMeasurable
  · filter_upwards with x
    rw [norm_mul, Real.norm_of_nonneg (hD₀ x)]
    exact mul_le_of_le_one_right (norm_nonneg _) (hD₁ x)

/-- The finite pair statistic for test functions confined to Montgomery's band. -/
def H1 : Prop :=
  ∀ g : 𝓢(ℝ, ℂ), (∃ r : ℝ, 0 < r ∧ r < 1 ∧
      ∀ a : ℝ, r ≤ |a| → (𝓕 g : 𝓢(ℝ, ℂ)) a = 0) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
    ∀ Z : Finset ℂ, (Z : Set ℂ) = nontrivialZeros riemannZeta 0 T →
    let m := fun z => (analyticOrderNatAt riemannZeta z : ℝ)
    let L := Real.log T / (2 * Real.pi)
    ((g 0).re + (∫ x, (g x).re * (1 - Real.sinc (Real.pi * x) ^ 2)) - ε) *
        N riemannZeta 0 T ≤
      ∑ z ∈ Z, ∑ w ∈ Z, m z * m w * (g ((w.im - z.im) * L)).re

/-- A complementary-frequency lower estimate for the smooth interval probes.
The complementary part may use any cutoff which vanishes near frequency zero,
as long as the discarded part lies strictly inside Montgomery's band. -/
def H2 : Prop :=
  ∀ (u δ : ℝ) (hδ : 0 < δ) (hδu : 2 * δ < u),
    let b : ContDiffBump (u / 2) := ⟨u / 2 - δ, u / 2, by linarith, by linarith⟩
    ∀ f : 𝓢(ℝ, ℂ), (∀ x, f x = (b x : ℂ)) →
      ∃ h : 𝓢(ℝ, ℂ),
        (∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ a : ℝ, r ≤ |a| → (𝓕 (f - h) : 𝓢(ℝ, ℂ)) a = 0) ∧
        (∃ r : ℝ, 0 < r ∧ ∀ a : ℝ, |a| ≤ r → (𝓕 h : 𝓢(ℝ, ℂ)) a = 0) ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
        ∀ Z : Finset ℂ, (Z : Set ℂ) = nontrivialZeros riemannZeta 0 T →
        let m := fun z => (analyticOrderNatAt riemannZeta z : ℝ)
        let L := Real.log T / (2 * Real.pi)
        ((h 0).re + (∫ x, (h x).re * (1 - Real.sinc (Real.pi * x) ^ 2)) - ε) *
            N riemannZeta 0 T ≤
          ∑ z ∈ Z, ∑ w ∈ Z, m z * m w * (h ((w.im - z.im) * L)).re

theorem main : H1 → H2 → OMA.R_riemannZeta_simple_prop_one_hundred_R1_H2_R2.H1 := by
  classical
  intro h1 h2
  let D := fun x : ℝ => 1 - Real.sinc (Real.pi * x) ^ 2
  let mass := fun u : ℝ => ∫ x in 0..u, D x
  have hD : Continuous D := by dsimp [D]; fun_prop
  have hD₀ (x : ℝ) : 0 ≤ D x :=
    sub_nonneg.mpr ((sq_le_one_iff_abs_le_one _).2 (Real.abs_sinc_le_one _))
  have hD₁ (x : ℝ) : D x ≤ 1 := sub_le_self _ (sq_nonneg _)
  let W := fun T : ℝ => (N riemannZeta 0 T : ℝ)
  let Z := fun T : ℝ => (OMA.R_riemannZeta_simple_prop_one_hundred_R1_H2_R2.finite_window
    (a := 0) (b := T) le_rfl).toFinset
  let m := fun z : ℂ => (analyticOrderNatAt riemannZeta z : ℝ)
  let L := fun T : ℝ => Real.log T / (2 * Real.pi)
  let C := fun T u : ℝ => ∑ z ∈ Z T, ∑ w ∈ Z T,
    if z.im < w.im ∧ (w.im - z.im) * L T ≤ u then m z * m w else 0
  have hZ (T : ℝ) : ((Z T : Finset ℂ) : Set ℂ) = nontrivialZeros riemannZeta 0 T :=
    Set.Finite.coe_toFinset _
  have hmon (T : ℝ) : Monotone (C T) := by
    intro u v huv
    apply Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun w _ => ?_
    split_ifs with hu hv hv
    · rfl
    · exact (hv ⟨hu.1, hu.2.trans huv⟩).elim
    · positivity
    · rfl
  have hW : ∀ T, 0 ≤ W T := fun _ => Nat.cast_nonneg _
  have hpoint (u : ℝ) (hu : 0 < u) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ T : ℝ in atTop, (mass u - ε) * W T ≤ C T u := by
    let δ := min (u / 4) (ε / 8)
    have hδ : 0 < δ := lt_min (by positivity) (by positivity)
    have hδu : 2 * δ < u := by linarith [min_le_left (u / 4) (ε / 8)]
    have hδε : 2 * δ ≤ ε / 4 := by linarith [min_le_right (u / 4) (ε / 8)]
    obtain ⟨f, hfb, hf1, hf0, hmass⟩ := smooth_test hD hD₀ hD₁ hδ hδu
    obtain ⟨h, hband, _, hhigh⟩ := h2 u δ hδ hδu f hfb
    let g := f - h
    have hsum : g + h = f := sub_add_cancel f h
    have hsumre (x : ℝ) : (g x).re + (h x).re = (f x).re := by
      simpa only [add_apply, Complex.add_re] using
        congrArg (fun k : 𝓢(ℝ, ℂ) => (k x).re) hsum
    have hint : (∫ x, (g x).re * D x) + (∫ x, (h x).re * D x) =
        ∫ x, (f x).re * D x := by
      rw [← integral_add (reference_integrable hD hD₀ hD₁ g) (reference_integrable hD hD₀ hD₁ h)]
      apply integral_congr_ae
      filter_upwards with x
      simp only [← add_mul, hsumre]
    have hlow := h1 g hband (ε / 4) (by positivity)
    have hhigh := hhigh (ε / 4) (by positivity)
    filter_upwards [hlow, hhigh, eventually_gt_atTop (1 : ℝ)] with T hlo hhi hT
    have hLT : 0 < L T := div_pos (Real.log_pos hT) (by positivity)
    have hs := add_le_add (hlo (Z T) (hZ T)) (hhi (Z T) (hZ T))
    change ((g 0).re + (∫ x, (g x).re * D x) - ε / 4) * W T +
      ((h 0).re + (∫ x, (h x).re * D x) - ε / 4) * W T ≤
      (∑ z ∈ Z T, ∑ w ∈ Z T, m z * m w * (g ((w.im - z.im) * L T)).re) +
      (∑ z ∈ Z T, ∑ w ∈ Z T, m z * m w * (h ((w.im - z.im) * L T)).re) at hs
    have hbase : (g 0).re + (∫ x, (g x).re * D x) - ε / 4 +
        ((h 0).re + (∫ x, (h x).re * D x) - ε / 4) =
        (∫ x, (f x).re * D x) - (ε / 4 + ε / 4) := by
      have hz : (f 0).re = 0 := by simp [hf0 0 (Or.inl le_rfl)]
      linarith [hsumre 0]
    rw [← add_mul, hbase] at hs
    simp_rw [← Finset.sum_add_distrib, ← mul_add, hsumre] at hs
    change mass u - 2 * δ ≤ _ at hmass
    have hloss : mass u - ε ≤ (∫ x, (f x).re * D x) - (ε / 4 + ε / 4) := by
      linarith
    exact (mul_le_mul_of_nonneg_right hloss (hW T)).trans
      (hs.trans (finite_pair_test_le (Z T) m (fun _ => Nat.cast_nonneg _) hLT hf1
        (fun x hx => by simp [hf0 x hx])))
  intro B _ ε hε
  have h := compact_uniform_lower (1 / 2) B mass (fun _ _ h => integral_sub_le hD hD₁ h) C W
    (Eventually.of_forall hW) hmon hpoint (by norm_num) hε
  filter_upwards [h] with T hT Z' hZ' u hu
  have he : Z' = Z T := Finset.coe_injective (hZ'.trans (hZ T).symm)
  subst Z'
  exact hT u hu

end OMA.R_riemannZeta_simple_prop_one_hundred_R1_H2_R2_H1_R1
