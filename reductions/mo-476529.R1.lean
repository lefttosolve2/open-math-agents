import OMAStatements.S_mo_476529

-- Credit: @para1lel
-- The finite Gaussian envelope reduction follows @ilpoli’s note on the problem desk.

namespace OMA.R_mo_476529_R1

open MeasureTheory Filter Set
open scoped Topology Convolution

private theorem continuous_envelope {n : ℕ} (c a : Fin (n + 1) → ℚ) :
    Continuous (fun x : ℝ => Real.exp (Finset.univ.sup' Finset.univ_nonempty
      (fun i => (c i : ℝ) - (a i : ℝ) * x ^ 2))) := by
  apply Real.continuous_exp.comp
  exact Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ =>
    continuous_const.sub (continuous_const.mul (continuous_id.pow 2))

private theorem no_positive_lower_tail {p : ℝ → ℝ} (hp : Integrable p)
    {K : ℝ} (hK : 0 < K) (T : ℝ) (h : ∀ x ∈ Ioi T, K ≤ p x) : False := by
  have hc : IntegrableOn (fun _ : ℝ => K) (Ioi T) := by
    apply hp.restrict.mono' aestronglyMeasurable_const
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simpa only [Real.norm_of_nonneg hK.le] using h x hx
  rcases (integrableOn_const_iff (C := K)).mp hc with hzero | hne
  · exact hK.ne' (by simpa using hzero)
  · simp [Real.volume_Ioi] at hne

private theorem at_abs {p : ℝ → ℝ} (he : Function.Even p) (x : ℝ) : p |x| = p x := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx, he]

private theorem bounded_density {p : ℝ → ℝ} (hp : Integrable p)
    (hpos : ∀ x, 0 < p x) (he : Function.Even p)
    (hc : ConvexOn ℝ (Ici 0) (fun x => Real.log (p (Real.sqrt x)))) : ∀ x, p x ≤ p 0 := by
  intro x
  by_contra! hx
  have hx₂ : 0 < x ^ 2 := sq_pos_of_ne_zero (by rintro rfl; exact lt_irrefl _ hx)
  have hlog : Real.log (p 0) < Real.log (p (Real.sqrt (x ^ 2))) := by
    rw [Real.sqrt_sq_eq_abs, at_abs he]
    exact Real.strictMonoOn_log (hpos _) (hpos _) hx
  apply no_positive_lower_tail hp (hpos x) |x|
  intro t ht
  have ht₀ : 0 ≤ t := (abs_nonneg x).trans ht.le
  have ht₂ : x ^ 2 < t ^ 2 := by
    rw [← sq_abs x]
    exact pow_lt_pow_left₀ ht (abs_nonneg _) (by decide)
  have hs := hc.slope_mono_adjacent (show (0 : ℝ) ∈ Ici 0 by simp)
    (mem_Ici.mpr (sq_nonneg t)) hx₂ ht₂
  have hp' : 0 < (Real.log (p (Real.sqrt (x ^ 2))) - Real.log (p (Real.sqrt 0))) / (x ^ 2 - 0) := by
    rw [Real.sqrt_zero, sub_zero]
    exact div_pos (sub_pos.mpr hlog) hx₂
  have hlog' : Real.log (p (Real.sqrt (x ^ 2))) ≤ Real.log (p (Real.sqrt (t ^ 2))) := by
    by_contra! hn
    exact (not_lt_of_ge (hp'.le.trans hs))
      (div_neg_of_neg_of_pos (sub_neg.mpr hn) (sub_pos.mpr ht₂))
  rw [Real.sqrt_sq_eq_abs, at_abs he, Real.sqrt_sq_eq_abs, abs_of_nonneg ht₀] at hlog'
  exact (Real.strictMonoOn_log.le_iff_le (hpos _) (hpos _)).mp hlog'

private theorem negative_minorant_slope {p : ℝ → ℝ} (hp : Integrable p)
    (hpos : ∀ x, 0 < p x) (a b : ℝ)
    (h : ∀ t ≥ 0, a * t + b ≤ Real.log (p (Real.sqrt t))) : a < 0 := by
  by_contra! ha
  apply no_positive_lower_tail hp (Real.exp_pos b) 0
  intro t ht
  have hlog := (le_add_of_nonneg_left (mul_nonneg ha (sq_nonneg t))).trans (h (t ^ 2) (sq_nonneg t))
  rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (mem_Ioi.mp ht).le] at hlog
  exact (Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log (hpos t))

private theorem positive_convolution {p q : ℝ → ℝ} (hp : Integrable p) (hq : Integrable q)
    (hp₀ : ∀ x, 0 < p x) (hq₀ : ∀ x, 0 < q x) {K : ℝ} (hqK : ∀ x, q x ≤ K) :
    ∀ x, 0 < ∫ y, p y * q (x - y) := by
  intro x
  have hm : AEStronglyMeasurable (fun y => p y * q (x - y)) volume :=
    hp.aestronglyMeasurable.mul (hq.aestronglyMeasurable.comp_quasiMeasurePreserving
      (volume.measurePreserving_sub_left x).quasiMeasurePreserving)
  have hi : Integrable (fun y => p y * q (x - y)) := by
    apply (hp.mul_const K).mono' hm
    exact Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (mul_nonneg (hp₀ y).le (hq₀ _).le)]
      exact mul_le_mul_of_nonneg_left (hqK _) (hp₀ y).le
  rw [integral_pos_iff_support_of_nonneg (fun y => (mul_pos (hp₀ y) (hq₀ _)).le) hi]
  have hs : Function.support (fun y => p y * q (x - y)) = univ := by
    ext y
    simp [(hp₀ y).ne', (hq₀ (x - y)).ne']
  rw [hs, Real.volume_univ]
  simp

private theorem even_convolution {p q : ℝ → ℝ} (hp : Function.Even p) (hq : Function.Even q) :
    Function.Even (fun x => ∫ y, p y * q (x - y)) := by
  intro x
  change (∫ y, p y * q (-x - y)) = (∫ y, p y * q (x - y))
  rw [← volume.measurePreserving_neg.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding
    (fun y => p y * q (-x - y))]
  exact integral_congr_ae (Eventually.of_forall fun y => by
    change p (-y) * q (-x - -y) = _
    rw [hp, show -x - -y = -(x - y) by ring, hq])

private theorem rational_secants {f : ℝ → ℝ} (hf : Continuous f)
    (hr : ∀ a b c : ℚ, 0 < a → a < b → b < c →
      ((c : ℝ) - a) * f b ≤ ((c : ℝ) - b) * f a + ((b : ℝ) - a) * f c) :
    ConvexOn ℝ (Ici 0) f := by
  have hpos (x y z : ℝ) : 0 < x → x < y → y < z →
      (z - x) * f y ≤ (z - y) * f x + (y - x) * f z := by
    refine (Rat.denseRange_cast (𝕜 := ℝ)).induction_on₃
      (p := fun x y z => 0 < x → x < y → y < z →
        (z - x) * f y ≤ (z - y) * f x + (y - x) * f z) ?_ ?_ x y z
    · apply isOpen_compl_iff.mp
      have ha : Continuous (fun p : ℝ × ℝ × ℝ => p.1) := continuous_fst
      have hb : Continuous (fun p : ℝ × ℝ × ℝ => p.2.1) := continuous_fst.comp continuous_snd
      have hc : Continuous (fun p : ℝ × ℝ × ℝ => p.2.2) := continuous_snd.comp continuous_snd
      have hzero : Continuous (fun _ : ℝ × ℝ × ℝ => (0 : ℝ)) := continuous_const
      have hopen := (((isOpen_lt hzero ha).inter (isOpen_lt ha hb)).inter (isOpen_lt hb hc)).inter
        (isOpen_lt (((hc.sub hb).mul (hf.comp ha)).add ((hb.sub ha).mul (hf.comp hc)))
          ((hc.sub ha).mul (hf.comp hb)))
      convert hopen using 1
      ext p
      simp only [mem_compl_iff, mem_ofPred_eq, mem_inter_iff, Classical.not_imp, not_le,
        Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Function.comp_apply]
      tauto
    · intro a b c ha hab hbc
      exact hr a b c (by exact_mod_cast ha) (by exact_mod_cast hab) (by exact_mod_cast hbc)
  apply convexOn_of_slope_mono_adjacent (convex_Ici (0 : ℝ))
  intro x y z hx _ hxy hyz
  have hh : (z - x) * f y ≤ (z - y) * f x + (y - x) * f z := by
    let _ : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    have ht (u : ℝ) : Tendsto (fun t : ℝ => f (u + t)) (𝓝[>] 0) (𝓝 (f u)) := by
      have hc : Continuous (fun t : ℝ => f (u + t)) := hf.comp (continuous_const.add continuous_id')
      simpa only [add_zero] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    apply le_of_tendsto_of_tendsto (tendsto_const_nhds.mul (ht y))
      ((tendsto_const_nhds.mul (ht x)).add (tendsto_const_nhds.mul (ht z)))
    filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht₀
    have hh := hpos (x+t) (y+t) (z+t) (add_pos_of_nonneg_of_pos hx ht₀) (by linarith) (by linarith)
    simpa only [add_sub_add_right_eq_sub] using hh
  apply (div_le_div_iff₀ (sub_pos.mpr hxy) (sub_pos.mpr hyz)).mpr
  linarith

private theorem finite_approximation_le {p : ℝ → ℝ} (hp₀ : ∀ x, 0 < p x)
    (he : Function.Even p) {n : ℕ} (c a : Fin (n + 1) → ℚ)
    (hle : ∀ t ≥ 0, ∀ i, (c i : ℝ) - (a i : ℝ) * t ≤ Real.log (p (Real.sqrt t))) :
    ∀ x, Real.exp (Finset.univ.sup' Finset.univ_nonempty
      (fun i => (c i : ℝ) - (a i : ℝ) * x ^ 2)) ≤ p x := by
  intro x
  rw [← Real.exp_log (hp₀ x)]
  apply Real.exp_le_exp.mpr
  apply Finset.sup'_le
  intro i _
  simpa only [Real.sqrt_sq_eq_abs, at_abs he] using hle (x ^ 2) (sq_nonneg x) i

private theorem converge_envelopes {p q : ℝ → ℝ} (P Q : ℕ → ℝ → ℝ)
    (hp : Integrable p) {K : ℝ} (hqK : ∀ x, q x ≤ K)
    (hPc : ∀ n, Continuous (P n)) (hQc : ∀ n, Continuous (Q n))
    (hP : ∀ n x, 0 ≤ P n x ∧ P n x ≤ p x) (hQ : ∀ n x, 0 ≤ Q n x ∧ Q n x ≤ q x)
    (hPl : ∀ x ≠ 0, Tendsto (fun n => P n x) atTop (𝓝 (p x)))
    (hQl : ∀ x ≠ 0, Tendsto (fun n => Q n x) atTop (𝓝 (q x))) :
    ∀ x, Tendsto (fun n => ∫ y, P n y * Q n (x - y)) atTop
      (𝓝 (∫ y, p y * q (x - y))) := by
  intro x
  apply tendsto_integral_filter_of_dominated_convergence (fun y => p y * K)
  · exact Eventually.of_forall fun n =>
      ((hPc n).mul ((hQc n).comp (continuous_const.sub continuous_id'))).aestronglyMeasurable
  · exact Eventually.of_forall fun n => Eventually.of_forall fun y => by
      have hp₀ := (hP n y).1
      have hq₀ := (hQ n (x - y)).1
      rw [Real.norm_of_nonneg (mul_nonneg hp₀ hq₀)]
      exact mul_le_mul ((hP n y).2) (((hQ n (x-y)).2).trans (hqK _)) hq₀ (hp₀.trans (hP n y).2)
  · exact hp.mul_const K
  · have hae (z : ℝ) : ∀ᵐ y : ℝ ∂volume, y ≠ z := by
      rw [ae_iff]
      simp
    filter_upwards [hae 0, hae x] with y hy hyx
    exact (hPl y hy).mul (hQl (x-y) (sub_ne_zero.mpr hyx.symm))

/-- Approximate the convex profile from below by finite maxima of rational affine minorants. -/
def H1 : Prop :=
  ∀ F : ℝ → ℝ, ConvexOn ℝ (Ici 0) F →
    (∀ a b : ℝ, (∀ t ≥ 0, a * t + b ≤ F t) → a < 0) →
    ∃ (k : ℕ → ℕ) (c a : (n : ℕ) → Fin (k n + 1) → ℚ),
      (∀ n i, 0 < a n i) ∧
      (∀ n t, 0 ≤ t → ∀ i, (c n i : ℝ) - (a n i : ℝ) * t ≤ F t) ∧
      ∀ t > 0, Tendsto (fun n => Finset.univ.sup' Finset.univ_nonempty
        (fun i => (c n i : ℝ) - (a n i : ℝ) * t)) atTop (𝓝 (F t))

/-- The only convolution inequality is a secant comparison at rational arguments for finite Gaussian envelopes. -/
def H2 : Prop :=
  ∀ (m n : ℕ) (c a : Fin (m + 1) → ℚ) (d b : Fin (n + 1) → ℚ),
    (∀ i, 0 < a i) → (∀ i, 0 < b i) →
    let P := fun x : ℝ => Real.exp (Finset.univ.sup' Finset.univ_nonempty
      (fun i => (c i : ℝ) - (a i : ℝ) * x ^ 2))
    let Q := fun x : ℝ => Real.exp (Finset.univ.sup' Finset.univ_nonempty
      (fun i => (d i : ℝ) - (b i : ℝ) * x ^ 2))
    let L := fun t : ℝ => Real.log (∫ y, P y * Q (Real.sqrt t - y))
    ∀ u v w : ℚ, 0 < u → u < v → v < w →
      ((w : ℝ) - u) * L v ≤ ((w : ℝ) - v) * L u + ((v : ℝ) - u) * L w

theorem main : H1 → H2 → type_of% @OMA.S_mo_476529.main := by
  intro happrox hfinite p q hp hq
  change Integrable p ∧ (∫ x, p x) = 1 ∧ (∀ x, 0 < p x) ∧ Function.Even p ∧
    ConvexOn ℝ (Ici 0) (fun x => Real.log (p (Real.sqrt x))) at hp
  change Integrable q ∧ (∫ x, q x) = 1 ∧ (∀ x, 0 < q x) ∧ Function.Even q ∧
    ConvexOn ℝ (Ici 0) (fun x => Real.log (q (Real.sqrt x))) at hq
  obtain ⟨hp, hp1, hp₀, hpe, hpc⟩ := hp
  obtain ⟨hq, hq1, hq₀, hqe, hqc⟩ := hq
  let r := fun x : ℝ => ∫ y, p y * q (x - y)
  change Integrable r ∧ (∫ x, r x) = 1 ∧ (∀ x, 0 < r x) ∧ Function.Even r ∧
    ConvexOn ℝ (Ici 0) (fun x => Real.log (r (Real.sqrt x)))
  have hqB := bounded_density hq hq₀ hqe hqc
  have hpos := positive_convolution hp hq hp₀ hq₀ hqB
  refine ⟨hp.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hq, ?_,
    hpos, even_convolution hpe hqe, ?_⟩
  · have h := integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hp hq
    change (∫ x, r x) = (∫ x, p x) * (∫ x, q x) at h
    rw [h, hp1, hq1, mul_one]
  obtain ⟨k, c, a, ha, hpdown, hplim⟩ :=
    happrox _ hpc (negative_minorant_slope hp hp₀)
  obtain ⟨l, d, b, hb, hqdown, hqlim⟩ :=
    happrox _ hqc (negative_minorant_slope hq hq₀)
  let envelope := fun {n : ℕ} (u v : Fin (n + 1) → ℚ) (x : ℝ) =>
    Real.exp (Finset.univ.sup' Finset.univ_nonempty (fun i => (u i : ℝ) - (v i : ℝ) * x ^ 2))
  let P (n : ℕ) := envelope (c n) (a n)
  let Q (n : ℕ) := envelope (d n) (b n)
  have hP₀ (n : ℕ) (x : ℝ) : 0 < P n x := Real.exp_pos _
  have hQ₀ (n : ℕ) (x : ℝ) : 0 < Q n x := Real.exp_pos _
  have hP (n : ℕ) (x : ℝ) : P n x ≤ p x := finite_approximation_le hp₀ hpe _ _ (hpdown n) x
  have hQ (n : ℕ) (x : ℝ) : Q n x ≤ q x := finite_approximation_le hq₀ hqe _ _ (hqdown n) x
  have hPc (n : ℕ) : Continuous (P n) := continuous_envelope _ _
  have hQc (n : ℕ) : Continuous (Q n) := continuous_envelope _ _
  have itend {f : ℝ → ℝ} (hf₀ : ∀ x, 0 < f x) (hfe : Function.Even f)
      (s : ℕ → ℕ) (u v : (n : ℕ) → Fin (s n + 1) → ℚ)
      (h : ∀ t > 0, Tendsto (fun n => Finset.univ.sup' Finset.univ_nonempty
        (fun i => (u n i : ℝ) - (v n i : ℝ) * t)) atTop (𝓝 (Real.log (f (Real.sqrt t))))) :
      ∀ x ≠ 0, Tendsto (fun n => envelope (u n) (v n) x) atTop (𝓝 (f x)) := by
    intro x hx
    have h' := (Real.continuous_exp.tendsto _).comp (h (x ^ 2) (sq_pos_of_ne_zero hx))
    have ht : Tendsto (fun n => envelope (u n) (v n) x) atTop
        (𝓝 (Real.exp (Real.log (f (Real.sqrt (x ^ 2)))))) := h'
    simpa only [Real.sqrt_sq_eq_abs, at_abs hfe, Real.exp_log (hf₀ x)] using ht
  have hlim := converge_envelopes P Q hp hqB hPc hQc
    (fun n x => ⟨(hP₀ n x).le, hP n x⟩) (fun n x => ⟨(hQ₀ n x).le, hQ n x⟩)
    (itend hp₀ hpe k c a hplim) (itend hq₀ hqe l d b hqlim)
  let L (n : ℕ) := fun t => Real.log (∫ y, P n y * Q n (Real.sqrt t - y))
  have hL (n : ℕ) : ConvexOn ℝ (Ici 0) (L n) := by
    have hpI : Integrable (P n) := hp.mono' (hPc n).aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa only [Real.norm_of_nonneg (hP₀ n x).le] using hP n x)
    have hqI : Integrable (Q n) := hq.mono' (hQc n).aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa only [Real.norm_of_nonneg (hQ₀ n x).le] using hQ n x)
    have hbdd : BddAbove (range fun x => ‖Q n x‖) := by
      refine ⟨q 0, ?_⟩
      rintro _ ⟨x, rfl⟩
      simpa only [Real.norm_of_nonneg (hQ₀ n x).le] using (hQ n x).trans (hqB x)
    have hcont : Continuous (fun x => ∫ y, P n y * Q n (x - y)) :=
      hbdd.continuous_convolution_right_of_integrable (ContinuousLinearMap.mul ℝ ℝ) hpI (hQc n)
    have hpos' := positive_convolution hpI hqI (hP₀ n) (hQ₀ n)
      (fun x => (hQ n x).trans (hqB x))
    apply rational_secants ((hcont.comp Real.continuous_sqrt).log (fun x => (hpos' _).ne'))
    exact hfinite (k n) (l n) (c n) (a n) (d n) (b n) (ha n) (hb n)
  have ht (x : ℝ) : Tendsto (fun n => L n x) atTop
      (𝓝 (Real.log (r (Real.sqrt x)))) :=
    (hlim (Real.sqrt x)).log (hpos _).ne'
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy α β hα hβ hsum
  exact le_of_tendsto_of_tendsto (ht (α • x + β • y))
    (((ht x).const_mul α).add ((ht y).const_mul β))
    (Eventually.of_forall fun n => (hL n).2 hx hy hα hβ hsum)

end OMA.R_mo_476529_R1
