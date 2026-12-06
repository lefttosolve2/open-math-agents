import OMAStatements.S_mo_177018

namespace OMA.S_mo_177018

lemma reflect_le (r : ℝ) (k : ℤ) : reflect r ≤ |r - 2 * k| := by
  unfold reflect
  have hf := Int.fract_nonneg (r / 2)
  have hf1 := Int.fract_lt_one (r / 2)
  have hr : r = 2 * (⌊r/2⌋ : ℝ) + 2 * Int.fract (r / 2) := by
    rw [Int.fract]; ring
  generalize Int.fract (r / 2) = f at *
  generalize ⌊r/2⌋ = m at *
  subst hr
  have a1 := le_abs_self (2 * f - 1)
  have a2 := neg_abs_le (2 * f - 1)
  have b1 := le_abs_self (2 * (m:ℝ) + 2 * f - 2 * k)
  have b2 := neg_abs_le (2 * (m:ℝ) + 2 * f - 2 * k)
  rcases le_or_gt 0 (m - k) with h | h
  · have hj : (0:ℝ) ≤ (m:ℝ) - k := by
      have : (0:ℝ) ≤ ((m - k : ℤ) : ℝ) := by exact_mod_cast h
      push_cast at this; linarith
    linarith
  · have hj : (m:ℝ) - k ≤ -1 := by
      have : ((m - k : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (by omega : m - k ≤ -1)
      push_cast at this; linarith
    linarith

lemma reflect_eq_exists (r : ℝ) : ∃ k : ℤ, reflect r = |r - 2 * k| := by
  unfold reflect
  have hf := Int.fract_nonneg (r / 2)
  have hf1 := Int.fract_lt_one (r / 2)
  have hr : r = 2 * (⌊r/2⌋ : ℝ) + 2 * Int.fract (r / 2) := by
    rw [Int.fract]; ring
  set f := Int.fract (r / 2)
  set m := ⌊r/2⌋
  rcases le_total (2*f) 1 with h2 | h2
  · refine ⟨m, ?_⟩
    rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; linarith
  · refine ⟨m + 1, ?_⟩
    push_cast
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; linarith

lemma reflect_nonneg (r : ℝ) : 0 ≤ reflect r := by
  obtain ⟨k, hk⟩ := reflect_eq_exists r; rw [hk]; exact abs_nonneg _

lemma reflect_le_one (r : ℝ) : reflect r ≤ 1 := by
  unfold reflect
  have := abs_nonneg (2 * Int.fract (r / 2) - 1); linarith

lemma reflect_lip (a b : ℝ) : |reflect a - reflect b| ≤ |a - b| := by
  obtain ⟨k, hk⟩ := reflect_eq_exists a
  obtain ⟨l, hl⟩ := reflect_eq_exists b
  have h1 := reflect_le a l
  have h2 := reflect_le b k
  rw [abs_le]; constructor
  · have := abs_sub_le b a (2 * k)
    rw [abs_sub_comm b a] at this; linarith
  · have := abs_sub_le a b (2 * l); linarith

lemma reflect_self {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : reflect r = r := by
  obtain ⟨k, hk⟩ := reflect_eq_exists r
  have := reflect_le r 0
  simp at this
  rw [abs_of_nonneg h0] at this
  rw [hk] at this ⊢
  apply le_antisymm this
  rcases le_or_gt k 0 with h | h
  · have : (k:ℝ) ≤ 0 := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]; linarith
  · have : (1:ℝ) ≤ k := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith)]; linarith

lemma reflect_periodic (r : ℝ) (k : ℤ) : reflect (r + 2 * k) = reflect r := by
  unfold reflect
  rw [show (r + 2 * k) / 2 = r / 2 + k by ring, Int.fract_add_intCast]

lemma reflect_neg (r : ℝ) : reflect (-r) = reflect r := by
  apply le_antisymm
  · obtain ⟨k, hk⟩ := reflect_eq_exists r
    rw [hk]; have := reflect_le (-r) (-k); push_cast at this
    rw [show -r - 2 * -(k:ℝ) = -(r - 2*k) by ring, abs_neg] at this; exact this
  · obtain ⟨k, hk⟩ := reflect_eq_exists (-r)
    rw [hk]; have := reflect_le r (-k); push_cast at this
    rw [show r - 2 * -(k:ℝ) = -(-r - 2*k) by ring, abs_neg] at this; exact this

lemma reflect_repr (r : ℝ) : ∃ k : ℤ, r = reflect r + 2 * k ∨ r = -reflect r + 2 * k := by
  obtain ⟨k, hk⟩ := reflect_eq_exists r
  refine ⟨k, ?_⟩
  rcases le_total 0 (r - 2*k) with h | h
  · left; rw [hk, abs_of_nonneg h]; ring
  · right; rw [hk, abs_of_nonpos h]; ring

open MeasureTheory UnitAddTorus in
lemma mFourier_gamma {ι : Type*} [Fintype ι] (n : ι → ℤ) (z w : ι → ℝ) (t : ℝ) :
    mFourier n (fun i => ((z i + t * w i : ℝ) : AddCircle (1:ℝ))) =
      Complex.exp (2 * Real.pi * Complex.I * (∑ i, (n i : ℝ) * z i : ℝ)) *
      Complex.exp (2 * Real.pi * Complex.I * (∑ i, (n i : ℝ) * w i : ℝ) * t) := by
  simp only [mFourier, ContinuousMap.coe_mk, fourier_coe_apply]
  rw [← Complex.exp_add, ← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _; ring

open MeasureTheory in
instance unitAddCircle_prob : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩

open MeasureTheory UnitAddTorus in
lemma torus_prob {ι : Type*} [Fintype ι] : IsProbabilityMeasure (volume : Measure (UnitAddTorus ι)) := by
  infer_instance

open MeasureTheory UnitAddTorus in
noncomputable abbrev μT (ι : Type*) [Fintype ι] : Measure (UnitAddTorus ι) :=
  @MeasureTheory.MeasureSpace.volume _ (@MeasureTheory.MeasureSpace.pi ι _ (fun _ => UnitAddCircle)
    (fun _ => instMeasureSpaceUnitAddCircle))

open MeasureTheory UnitAddTorus in
lemma μT_eq (ι : Type*) [Fintype ι] :
    μT ι = Measure.pi (fun _ => (AddCircle.haarAddCircle : Measure UnitAddCircle)) := rfl

open MeasureTheory UnitAddTorus in
instance μT_prob (ι : Type*) [Fintype ι] : IsProbabilityMeasure (μT ι) := by
  rw [μT_eq]; infer_instance
open MeasureTheory UnitAddTorus in
instance μT_pos (ι : Type*) [Fintype ι] : (μT ι).IsOpenPosMeasure := by
  rw [μT_eq]; infer_instance

open MeasureTheory UnitAddTorus in
lemma integral_mFourier {ι : Type*} [Fintype ι] (n : ι → ℤ) (hn : n ≠ 0) :
    ∫ x, mFourier n x ∂(μT ι) = 0 := by
  have h := (orthonormal_mFourier (d := ι)).2 (show (0 : ι → ℤ) ≠ n from Ne.symm hn)
  simp only at h
  rw [MeasureTheory.L2.inner_def] at h
  have hB := coeFn_mFourierLp 2 n
  have h0 := coeFn_mFourierLp 2 (0 : ι → ℤ)
  rw [integral_congr_ae (hB.mono fun x hx => by rw [hx])] at h
  rw [integral_congr_ae (h0.mono fun x hx => by rw [hx])] at h
  simp only [mFourier_zero] at h
  simp at h
  exact h


noncomputable def orb {ι : Type*} (z w : ι → ℝ) (t : ℝ) : UnitAddTorus ι :=
  fun i => ((z i + t * w i : ℝ) : AddCircle (1:ℝ))

lemma continuous_orb {ι : Type*} (z w : ι → ℝ) : Continuous (orb z w) := by
  unfold orb
  apply continuous_pi; intro i
  exact (AddCircle.continuous_mk' (1:ℝ)).comp (continuous_const.add (continuous_id.mul continuous_const))

open MeasureTheory UnitAddTorus Filter Topology in
lemma avg_char_tendsto {ι : Type*} [Fintype ι] (z w : ι → ℝ) (n : ι → ℤ)
    (hB : (∑ i, (n i : ℝ) * w i) ≠ 0) :
    Tendsto (fun T : ℝ => (T:ℂ)⁻¹ * ∫ t in (0:ℝ)..T, mFourier n (orb z w t)) atTop (𝓝 0) := by
  set B := ∑ i, (n i : ℝ) * w i
  set A := ∑ i, (n i : ℝ) * z i
  have hc : (2 * Real.pi * Complex.I * (B:ℂ)) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero) (by exact_mod_cast hB)
  have key : ∀ T : ℝ, ∫ t in (0:ℝ)..T, mFourier n (orb z w t) =
      Complex.exp (2 * Real.pi * Complex.I * (A:ℂ)) *
        ((Complex.exp (2 * Real.pi * Complex.I * (B:ℂ) * T) - Complex.exp (2 * Real.pi * Complex.I * (B:ℂ) * (0:ℝ))) /
          (2 * Real.pi * Complex.I * (B:ℂ))) := by
    intro T
    have hp : ∀ t : ℝ, mFourier n (orb z w t) = Complex.exp (2 * Real.pi * Complex.I * (A:ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (B:ℂ) * t) := fun t => mFourier_gamma n z w t
    simp_rw [hp]
    rw [intervalIntegral.integral_const_mul, integral_exp_mul_complex hc]
  have hnorm : ∀ x : ℝ, ‖Complex.exp (2 * Real.pi * Complex.I * (x:ℂ))‖ = 1 := by
    intro x
    rw [show (2 * Real.pi * Complex.I * (x:ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have bound : ∀ T : ℝ, 0 < T → ‖(T:ℂ)⁻¹ * ∫ t in (0:ℝ)..T, mFourier n (orb z w t)‖ ≤
      (2 / ‖2 * Real.pi * Complex.I * (B:ℂ)‖) / T := by
    intro T hT
    rw [key, norm_mul, norm_mul, norm_div, hnorm]
    have h1 : ‖Complex.exp (2 * Real.pi * Complex.I * (B:ℂ) * T) - Complex.exp (2 * Real.pi * Complex.I * (B:ℂ) * (0:ℝ))‖ ≤ 2 := by
      calc _ ≤ ‖Complex.exp (2 * Real.pi * Complex.I * (B:ℂ) * T)‖ + ‖Complex.exp (2 * Real.pi * Complex.I * (B:ℂ) * (0:ℝ))‖ := norm_sub_le _ _
        _ = 2 := by
          rw [show (2 * Real.pi * Complex.I * (B:ℂ) * T) = 2 * Real.pi * Complex.I * ((B * T : ℝ) : ℂ) by push_cast; ring,
            show (2 * Real.pi * Complex.I * (B:ℂ) * ((0:ℝ):ℂ)) = 2 * Real.pi * Complex.I * ((0 : ℝ) : ℂ) by push_cast; ring,
            hnorm, hnorm]; norm_num
    have hpos : 0 < ‖2 * Real.pi * Complex.I * (B:ℂ)‖ := norm_pos_iff.mpr hc
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT, one_mul]
    set h := ‖Complex.exp (2 * Real.pi * Complex.I * (B:ℂ) * T) - Complex.exp (2 * Real.pi * Complex.I * (B:ℂ) * (0:ℝ))‖
    set p := ‖2 * Real.pi * Complex.I * (B:ℂ)‖
    rw [inv_mul_eq_div, div_div, div_div]
    exact div_le_div_of_nonneg_right h1 (by positivity)
  have ht : Tendsto (fun T : ℝ => (2 / ‖2 * Real.pi * Complex.I * (B:ℂ)‖) / T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  exact bound T hT

open MeasureTheory UnitAddTorus in
lemma cmap_integrable {ι : Type*} [Fintype ι] (g : C(UnitAddTorus ι, ℂ)) :
    Integrable (fun x => g x) (μT ι) :=
  g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

open MeasureTheory UnitAddTorus Filter Topology in
lemma avg_tendsto {ι : Type*} [Fintype ι] (z w : ι → ℝ)
    (hw : ∀ c : ι → ℤ, (∑ i, (c i : ℝ) * w i) = 0 → c = 0)
    (g : C(UnitAddTorus ι, ℂ)) (hg : g ∈ Submodule.span ℂ (Set.range (mFourier (d := ι)))) :
    Tendsto (fun T : ℝ => (T:ℂ)⁻¹ * ∫ t in (0:ℝ)..T, g (orb z w t)) atTop
      (𝓝 (∫ x, g x ∂(μT ι))) := by
  have hii : ∀ (f : C(UnitAddTorus ι, ℂ)) (T : ℝ),
      IntervalIntegrable (fun t => f (orb z w t)) volume 0 T :=
    fun f T => (f.continuous.comp (continuous_orb z w)).intervalIntegrable 0 T
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, rfl⟩ := hx
    by_cases hn : n = 0
    · subst hn
      simp only [mFourier_zero, ContinuousMap.one_apply, intervalIntegral.integral_const, sub_zero,
        integral_const, smul_eq_mul, mul_one]
      simp only [probReal_univ, Complex.real_smul, Complex.ofReal_one, mul_one]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
      rw [inv_mul_cancel₀ (by exact_mod_cast hT.ne')]
    · rw [integral_mFourier n hn]
      apply avg_char_tendsto
      intro h; exact hn (hw n h)
  | zero =>
    simp
  | add x y _ _ hx hy =>
    have e : ∀ T : ℝ, (T:ℂ)⁻¹ * ∫ t in (0:ℝ)..T, (x + y) (orb z w t) =
        (T:ℂ)⁻¹ * (∫ t in (0:ℝ)..T, x (orb z w t)) + (T:ℂ)⁻¹ * ∫ t in (0:ℝ)..T, y (orb z w t) := by
      intro T
      simp only [ContinuousMap.add_apply]
      rw [intervalIntegral.integral_add (hii x T) (hii y T), mul_add]
    simp_rw [e]
    simp only [ContinuousMap.add_apply]
    rw [integral_add (cmap_integrable x) (cmap_integrable y)]
    exact hx.add hy
  | smul a x _ hx =>
    have e : ∀ T : ℝ, (T:ℂ)⁻¹ * ∫ t in (0:ℝ)..T, (a • x) (orb z w t) =
        a * ((T:ℂ)⁻¹ * ∫ t in (0:ℝ)..T, x (orb z w t)) := by
      intro T
      simp only [ContinuousMap.smul_apply, smul_eq_mul]
      rw [intervalIntegral.integral_const_mul]; ring
    simp_rw [e]
    simp only [ContinuousMap.smul_apply, smul_eq_mul]
    rw [integral_const_mul]
    exact hx.const_mul a

open MeasureTheory UnitAddTorus Filter Topology in
theorem kronecker {ι : Type*} [Fintype ι] (z w y : ι → ℝ)
    (hw : ∀ c : ι → ℤ, (∑ i, (c i : ℝ) * w i) = 0 → c = 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ i, ∃ k : ℤ, |z i + t * w i - y i - k| < ε := by
  by_contra H
  push_neg at H
  set yh : UnitAddTorus ι := fun i => ((y i : ℝ) : AddCircle (1:ℝ))
  set Fr : UnitAddTorus ι → ℝ := fun p => max 0 (ε - dist p yh)
  have hFr : Continuous Fr := continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))
  let F : C(UnitAddTorus ι, ℂ) := ⟨fun p => (Fr p : ℂ), Complex.continuous_ofReal.comp hFr⟩
  have hF0 : ∀ t, 0 ≤ t → F (orb z w t) = 0 := by
    intro t ht
    obtain ⟨i, hi⟩ := H t ht
    have hd : ε ≤ dist (orb z w t) yh := by
      refine le_trans ?_ (dist_le_pi_dist _ _ i)
      rw [dist_eq_norm]
      simp only [orb, yh]
      rw [← AddCircle.coe_sub, UnitAddCircle.norm_eq]
      have := hi (round (z i + t * w i - y i))
      exact this
    show ((Fr (orb z w t) : ℝ) : ℂ) = 0
    simp only [Fr]
    rw [max_eq_left (by linarith)]; simp
  have hI : 0 < ∫ p, Fr p ∂(μT ι) := by
    apply Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hFr
      (HasCompactSupport.of_compactSpace _) (fun p => le_max_left _ _) (x := yh)
    simp only [Fr, dist_self, sub_zero]
    rw [max_eq_right hε.le]; exact hε.ne'
  set I := ∫ p, Fr p ∂(μT ι)
  have hIF : ∫ p, F p ∂(μT ι) = (I : ℂ) := by
    show ∫ p, ((Fr p : ℝ) : ℂ) ∂(μT ι) = _
    exact integral_ofReal
  have hcl : F ∈ closure ((Submodule.span ℂ (Set.range (mFourier (d := ι)))) : Set C(UnitAddTorus ι, ℂ)) := by
    rw [← Submodule.topologicalClosure_coe, span_mFourier_closure_eq_top]; trivial
  obtain ⟨P, hP, hPd⟩ := Metric.mem_closure_iff.mp hcl (I / 4) (by linarith)
  rw [dist_eq_norm] at hPd
  have hT := avg_tendsto z w hw P hP
  have hb : ∀ᶠ T : ℝ in atTop, ‖(T:ℂ)⁻¹ * ∫ t in (0:ℝ)..T, P (orb z w t)‖ ≤ ‖F - P‖ := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T hTp
    have e : ∫ t in (0:ℝ)..T, P (orb z w t) = ∫ t in (0:ℝ)..T, (P - F) (orb z w t) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hTp.le] at ht
      simp only [ContinuousMap.sub_apply, hF0 t ht.1, sub_zero]
    rw [e, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hTp]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T)
      (f := fun t => (P - F) (orb z w t)) (C := ‖P - F‖)
      (fun t _ => ContinuousMap.norm_coe_le_norm _ _)
    rw [sub_zero, abs_of_pos hTp, norm_sub_rev] at this
    calc T⁻¹ * ‖∫ t in (0:ℝ)..T, (P - F) (orb z w t)‖ ≤ T⁻¹ * (‖F - P‖ * T) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = ‖F - P‖ := by field_simp
  have h1 : ‖∫ x, P x ∂(μT ι)‖ ≤ ‖F - P‖ := le_of_tendsto hT.norm hb
  have h2 : ‖∫ x, F x ∂(μT ι) - ∫ x, P x ∂(μT ι)‖ ≤ ‖F - P‖ := by
    rw [← integral_sub (cmap_integrable F) (cmap_integrable P)]
    have := norm_integral_le_of_norm_le_const (μ := μT ι) (C := ‖F - P‖)
      (f := fun x => F x - P x) (Eventually.of_forall fun x => ContinuousMap.norm_coe_le_norm (F - P) x)
    simpa [probReal_univ] using this
  rw [hIF] at h2
  have h3 : ‖((I:ℝ):ℂ)‖ ≤ 2 * ‖F - P‖ := by
    calc ‖((I:ℝ):ℂ)‖ = ‖(((I:ℝ):ℂ) - ∫ x, P x ∂(μT ι)) + ∫ x, P x ∂(μT ι)‖ := by ring_nf
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := by linarith
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hI] at h3
  linarith

lemma visits_of_noRel {n d : ℕ} (x v : Configuration n d) (hv : NoIntegerRelation v) :
    VisitsEveryConfiguration x v := by
  intro y hy ε hε
  have hw : ∀ c : Fin n × Fin d → ℤ, (∑ p, (c p : ℝ) * (v p.1 p.2 / 2)) = 0 → c = 0 := by
    intro c hc
    rw [Fintype.sum_prod_type] at hc
    have : (∑ i, ∑ j, ((fun i j => c (i, j)) i j : ℝ) * v i j) = 0 := by
      have e : (∑ i, ∑ j, ((fun i j => c (i, j)) i j : ℝ) * v i j) =
          2 * ∑ i, ∑ j, (c (i, j) : ℝ) * (v i j / 2) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      rw [e, hc]; ring
    funext p
    exact hv _ this p.1 p.2
  obtain ⟨t, ht, hk⟩ := kronecker (fun p : Fin n × Fin d => x p.1 p.2 / 2)
    (fun p => v p.1 p.2 / 2) (fun p => y p.1 p.2 / 2) hw (ε / 2) (by linarith)
  refine ⟨t, ht, fun i j => ?_⟩
  obtain ⟨k, hk⟩ := hk (i, j)
  simp only at hk
  have hy1 := hy i j
  unfold position
  have : y i j = reflect (y i j + 2 * k) := by
    rw [reflect_periodic, reflect_self hy1.1 hy1.2]
  rw [this]
  calc |reflect (x i j + t * v i j) - reflect (y i j + 2 * k)| ≤ |x i j + t * v i j - (y i j + 2 * k)| :=
        reflect_lip _ _
    _ = 2 * |x i j / 2 + t * (v i j / 2) - y i j / 2 - k| := by
        rw [← abs_two, ← abs_mul, abs_two]; congr 1; ring
    _ < ε := by linarith

lemma exists_odd_rel {n d : ℕ} (v : Configuration n d) :
    ∀ N : ℕ, ∀ c : Fin n → Fin d → ℤ, (∑ i, ∑ j, (c i j).natAbs) = N →
      (∑ i, ∑ j, (c i j : ℝ) * v i j) = 0 → (∃ i j, c i j ≠ 0) →
      ∃ c' : Fin n → Fin d → ℤ, (∑ i, ∑ j, (c' i j : ℝ) * v i j) = 0 ∧ ∃ i j, Odd (c' i j) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro c hN hc hne
  by_cases hodd : ∃ i j, Odd (c i j)
  · exact ⟨c, hc, hodd⟩
  push_neg at hodd
  have hev : ∀ i j, c i j = 2 * (c i j / 2) := by
    intro i j
    have := hodd i j
    rw [Int.not_odd_iff_even] at this
    obtain ⟨m, hm⟩ := this
    omega
  set c' : Fin n → Fin d → ℤ := fun i j => c i j / 2
  have hc' : (∑ i, ∑ j, (c' i j : ℝ) * v i j) = 0 := by
    have e : (∑ i, ∑ j, (c i j : ℝ) * v i j) = 2 * ∑ i, ∑ j, (c' i j : ℝ) * v i j := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
      rw [hev i j]; simp only [c']; push_cast; ring
    rw [e] at hc; linarith
  obtain ⟨i0, j0, h0⟩ := hne
  have hN' : (∑ i, ∑ j, (c' i j).natAbs) < N := by
    have e : N = 2 * ∑ i, ∑ j, (c' i j).natAbs := by
      rw [← hN, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
      simp only [c']; rw [hev i j, Int.mul_ediv_cancel_left _ two_ne_zero, Int.natAbs_mul]; rfl
    have hpos : 0 < ∑ i, ∑ j, (c' i j).natAbs := by
      apply lt_of_lt_of_le _ (Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ i0))
      apply lt_of_lt_of_le _ (Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ j0))
      simp only [c']
      have := hev i0 j0
      omega
    omega
  exact ih _ hN' c' rfl hc' ⟨i0, j0, by have := hev i0 j0; simp only [c']; omega⟩

lemma near_target {a y ε : ℝ} (hy : y = 0 ∨ y = 1) (h : |reflect a - y| < ε) :
    ∃ k : ℤ, |a - y - 2 * k| < ε := by
  obtain ⟨k, hk⟩ := reflect_eq_exists a
  have hle : |a - 2 * k| ≤ 1 := hk ▸ reflect_le_one a
  rw [hk] at h
  rcases hy with rfl | rfl
  · exact ⟨k, by simpa using h⟩
  · rw [abs_lt] at h
    rcases le_total 0 (a - 2 * k) with h1 | h1
    · rw [abs_of_nonneg h1] at h hle
      exact ⟨k, by rw [abs_lt]; constructor <;> linarith⟩
    · rw [abs_of_nonpos h1] at h hle
      exact ⟨k - 1, by push_cast; rw [abs_lt]; constructor <;> linarith⟩

lemma sum_bound {n d : ℕ} (c : Fin n → Fin d → ℤ) (e : Configuration n d) (ε : ℝ)
    (h : ∀ i j, |e i j| ≤ ε) :
    |∑ i, ∑ j, (c i j : ℝ) * e i j| ≤ ε * ∑ i, ∑ j, |(c i j : ℝ)| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum; intro i _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum; intro j _
  rw [abs_mul, mul_comm ε]
  exact mul_le_mul_of_nonneg_left (h i j) (abs_nonneg _)

lemma noRel_of_visits {n d : ℕ} (x v : Configuration n d) (h : VisitsEveryConfiguration x v) :
    NoIntegerRelation v := by
  intro c hc
  by_contra hne
  push_neg at hne
  obtain ⟨c', hc', i0, j0, hodd⟩ := exists_odd_rel v _ c rfl hc hne
  set S := ∑ i, ∑ j, |(c' i j : ℝ)|
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  set ε := 1 / (4 * (S + 1)) with hε
  have hεpos : 0 < ε := by positivity
  have key : ∀ y : Configuration n d, y ∈ unitCube n d → (∀ i j, y i j = 0 ∨ y i j = 1) →
      ∃ K : ℤ, |(∑ i, ∑ j, (c' i j : ℝ) * x i j) - (∑ i, ∑ j, (c' i j : ℝ) * y i j) - 2 * K| ≤ ε * S := by
    intro y hy hy01
    obtain ⟨t, -, ht⟩ := h y hy ε hεpos
    have : ∀ i j, ∃ k : ℤ, |x i j + t * v i j - y i j - 2 * k| < ε :=
      fun i j => near_target (hy01 i j) (ht i j)
    choose k hk using this
    refine ⟨∑ i, ∑ j, c' i j * k i j, ?_⟩
    have e : (∑ i, ∑ j, (c' i j : ℝ) * (x i j + t * v i j - y i j - 2 * k i j)) =
        (∑ i, ∑ j, (c' i j : ℝ) * x i j) + t * (∑ i, ∑ j, (c' i j : ℝ) * v i j)
          - (∑ i, ∑ j, (c' i j : ℝ) * y i j) - 2 * ((∑ i, ∑ j, c' i j * k i j : ℤ) : ℝ) := by
      push_cast
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
    rw [hc', mul_zero, add_zero] at e
    rw [← e]
    exact sum_bound c' _ ε (fun i j => (hk i j).le)
  obtain ⟨K0, hK0⟩ := key (fun _ _ => 0) (fun i j => by simp)
    (fun i j => Or.inl rfl)
  set y1 : Configuration n d := fun i j => if i = i0 then (if j = j0 then 1 else 0) else 0
  obtain ⟨K1, hK1⟩ := key y1 (fun i j => by simp only [y1]; split_ifs <;> simp)
    (fun i j => by simp only [y1]; split_ifs <;> simp)
  have hy1 : (∑ i, ∑ j, (c' i j : ℝ) * y1 i j) = c' i0 j0 := by
    simp [y1]
  rw [hy1] at hK1
  simp only [mul_zero, Finset.sum_const_zero, sub_zero] at hK0
  have hsmall : ε * S < 1 / 4 := by
    rw [hε, div_mul_eq_mul_div, one_mul, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hm : |((c' i0 j0 - 2 * (K0 - K1) : ℤ) : ℝ)| < 1 := by
    push_cast
    have := abs_sub (∑ i, ∑ j, (c' i j : ℝ) * x i j - 2 * K0)
      (∑ i, ∑ j, (c' i j : ℝ) * x i j - c' i0 j0 - 2 * K1)
    calc |(c' i0 j0 : ℝ) - 2 * (K0 - K1)| =
        |(∑ i, ∑ j, (c' i j : ℝ) * x i j - 2 * K0) - (∑ i, ∑ j, (c' i j : ℝ) * x i j - c' i0 j0 - 2 * K1)| := by
          ring_nf
      _ < 1 := by linarith
  have hne0 : c' i0 j0 - 2 * (K0 - K1) ≠ 0 := by
    obtain ⟨m, hm⟩ := hodd; omega
  have : (1:ℝ) ≤ |((c' i0 j0 - 2 * (K0 - K1) : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    have : 1 ≤ |c' i0 j0 - 2 * (K0 - K1)| := Int.one_le_abs hne0
    exact_mod_cast this
  linarith

lemma separation_le {d : ℕ} (a b : Fin d → ℝ) (ha : ∀ j, a j ∈ Set.Icc (0:ℝ) 1)
    (hb : ∀ j, b j ∈ Set.Icc (0:ℝ) 1) : separation a b ≤ Real.sqrt d := by
  unfold separation
  apply Real.sqrt_le_sqrt
  have : ∀ j, (a j - b j) ^ 2 ≤ 1 := by
    intro j
    have := ha j; have := hb j
    rw [sq_le_one_iff_abs_le_one, abs_le]; constructor <;> linarith [(ha j).1, (ha j).2, (hb j).1, (hb j).2]
  calc (∑ j, (a j - b j) ^ 2) ≤ ∑ _j : Fin d, (1:ℝ) := Finset.sum_le_sum fun j _ => this j
    _ = d := by simp

lemma position_mem {n d : ℕ} (x v : Configuration n d) (t : ℝ) (i : Fin n) (j : Fin d) :
    position x v t i j ∈ Set.Icc (0:ℝ) 1 :=
  ⟨reflect_nonneg _, reflect_le_one _⟩

lemma part2 (n d : ℕ) (hn : 2 ≤ n) (hd : 0 < d) (x v : Configuration n d)
    (hv : NoIntegerRelation v) :
    (∀ i : Fin n, IsLUB {r : ℝ | ∃ t : ℝ, 0 ≤ t ∧
        ∀ j : Fin n, j ≠ i → r ≤ separation (position x v t i) (position x v t j)}
        (Real.sqrt d)) ∧
      IsGLB {vol : ℝ | ∃ t side : ℝ, 0 ≤ t ∧ 0 ≤ side ∧
        FitsInSubcube (position x v t) side ∧ vol = side ^ d} 0 := by
  have hvis := visits_of_noRel x v hv
  constructor
  · intro i
    have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
    have mem : ∀ r, r < Real.sqrt d → r ∈ {r : ℝ | ∃ t : ℝ, 0 ≤ t ∧
        ∀ j : Fin n, j ≠ i → r ≤ separation (position x v t i) (position x v t j)} := by
      intro r hr
      rcases le_or_gt r 0 with hr0 | hr0
      · exact ⟨0, le_rfl, fun j _ => hr0.trans (Real.sqrt_nonneg _)⟩
      set ε := (Real.sqrt d - r) / (4 * Real.sqrt d) with hε
      have hεpos : 0 < ε := by apply div_pos <;> linarith
      have hε4 : ε < 1 / 4 := by
        rw [hε, div_lt_iff₀ (by positivity)]; linarith
      set y : Configuration n d := fun i' _ => if i' = i then 0 else 1
      obtain ⟨t, ht, hty⟩ := hvis y (fun i' j => by simp only [y]; split_ifs <;> simp) ε hεpos
      refine ⟨t, ht, fun j hj => ?_⟩
      unfold separation
      rw [Real.le_sqrt hr0.le]
      have hc : ∀ k, (1 - 2 * ε) ^ 2 ≤ (position x v t i k - position x v t j k) ^ 2 := by
        intro k
        have h1 := hty i k; have h2 := hty j k
        simp only [y, if_pos rfl, if_neg hj] at h1 h2
        rw [abs_lt] at h1 h2
        nlinarith
      have hsum : (d:ℝ) * (1 - 2 * ε) ^ 2 ≤ ∑ k, (position x v t i k - position x v t j k) ^ 2 := by
        calc (d:ℝ) * (1 - 2 * ε) ^ 2 = ∑ _k : Fin d, (1 - 2 * ε) ^ 2 := by simp
          _ ≤ _ := Finset.sum_le_sum fun k _ => hc k
      have hr2 : r ≤ (1 - 2 * ε) * Real.sqrt d := by
        have : 2 * ε * Real.sqrt d = (Real.sqrt d - r) / 2 := by
          rw [hε]; field_simp; ring
        nlinarith
      have hsq : Real.sqrt d ^ 2 = d := Real.sq_sqrt (by positivity)
      calc r ^ 2 ≤ ((1 - 2 * ε) * Real.sqrt d) ^ 2 := by
            apply pow_le_pow_left₀ hr0.le hr2
        _ = d * (1 - 2 * ε) ^ 2 := by rw [mul_pow, hsq]; ring
        _ ≤ _ := hsum
      exact Finset.sum_nonneg fun k _ => sq_nonneg _
    constructor
    · rintro r ⟨t, -, ht⟩
      have : ∃ j : Fin n, j ≠ i := by
        by_cases h : i = ⟨0, by omega⟩
        · exact ⟨⟨1, by omega⟩, by rw [h]; simp [Fin.ext_iff]⟩
        · exact ⟨⟨0, by omega⟩, fun h' => h h'.symm⟩
      obtain ⟨j, hj⟩ := this
      exact (ht j hj).trans (separation_le _ _ (position_mem x v t i) (position_mem x v t j))
    · intro b hb
      by_contra hlt
      push_neg at hlt
      have := hb (mem ((b + Real.sqrt d) / 2) (by linarith))
      linarith
  · constructor
    · rintro vol ⟨t, side, -, hs, -, rfl⟩
      positivity
    · intro b hb
      by_contra hlt
      push_neg at hlt
      set ε := min (1/2) (b/2) with hε
      have hεpos : 0 < ε := lt_min (by norm_num) (by linarith)
      have hε1 : ε ≤ 1/2 := min_le_left _ _
      have hεb : ε < b := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      obtain ⟨t, ht, hty⟩ := hvis (fun _ _ => 0) (fun i j => by simp) ε hεpos
      have hmem : ε ^ d ∈ {vol : ℝ | ∃ t side : ℝ, 0 ≤ t ∧ 0 ≤ side ∧
          FitsInSubcube (position x v t) side ∧ vol = side ^ d} := by
        refine ⟨t, ε, ht, hεpos.le, ⟨fun _ => 0, fun j => ⟨le_rfl, by linarith, fun i => ?_⟩⟩, rfl⟩
        have := hty i j
        simp only [sub_zero] at this
        refine ⟨reflect_nonneg _, ?_⟩
        have := (abs_lt.mp this).2
        simp only [zero_add]; exact this.le
      have h1 := hb hmem
      have h2 : ε ^ d ≤ ε := pow_le_of_le_one hεpos.le (by linarith) (by omega)
      linarith

lemma cover (c δ K0 : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 2/3) :
    ∃ m : ℤ, K0 ≤ m ∧ ∃ N : ℤ, |c + m * δ - 2 * N| ≤ 1/3 := by
  set N : ℤ := ⌈(K0 * δ + c + 1/3) / 2⌉
  have hN : (K0 * δ + c + 1/3) / 2 ≤ N := Int.le_ceil _
  set m : ℤ := ⌈(2 * N - 1/3 - c) / δ⌉
  have hm1 : (2 * N - 1/3 - c) / δ ≤ m := Int.le_ceil _
  have hm2 : (m : ℝ) < (2 * N - 1/3 - c) / δ + 1 := Int.ceil_lt_add_one _
  refine ⟨m, ?_, N, ?_⟩
  · refine le_trans ?_ hm1
    rw [le_div_iff₀ hδ]; linarith
  · rw [div_le_iff₀ hδ] at hm1
    have : (m : ℝ) * δ < 2 * N - 1/3 - c + δ := by
      have := mul_lt_mul_of_pos_right hm2 hδ
      rw [add_mul, div_mul_cancel₀ _ hδ.ne'] at this; linarith
    rw [abs_le]; constructor <;> linarith

lemma cover_back (c δ K0 : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 2/3) :
    ∃ m : ℤ, K0 ≤ m ∧ ∃ N : ℤ, |c - m * δ - 2 * N| ≤ 1/3 := by
  obtain ⟨m, hm, N, hN⟩ := cover (-c) δ K0 hδ hδ'
  refine ⟨m, hm, -N, ?_⟩
  rw [← abs_neg]; push_cast; convert hN using 2; ring

lemma hit_one (a b α β : ℝ) (hβ : 0 < β) (k : ℤ) (hk : (b - 1) / 2 ≤ k) (N : ℤ)
    (h : |a + α / β * (2 * k + 1 - b) - 2 * N| ≤ 1/3) :
    ∃ t : ℝ, 0 ≤ t ∧ 2/3 ≤ |reflect (a + t * α) - reflect (b + t * β)| := by
  refine ⟨(2 * k + 1 - b) / β, div_nonneg (by linarith) hβ.le, ?_⟩
  have e1 : b + (2 * k + 1 - b) / β * β = 1 + 2 * k := by field_simp; ring
  have e2 : a + (2 * k + 1 - b) / β * α = a + α / β * (2 * k + 1 - b) := by field_simp
  rw [e1, e2, reflect_periodic, reflect_self (by norm_num) le_rfl]
  have := (reflect_le (a + α / β * (2 * k + 1 - b)) N).trans h
  have := reflect_nonneg (a + α / β * (2 * k + 1 - b))
  rw [abs_of_nonpos (by linarith)]; linarith

lemma hit_zero (a b α β : ℝ) (hβ : 0 < β) (k : ℤ) (hk : b / 2 ≤ k) (N : ℤ)
    (h : |a + α / β * (2 * k - b) - (2 * N + 1)| ≤ 1/3) :
    ∃ t : ℝ, 0 ≤ t ∧ 2/3 ≤ |reflect (a + t * α) - reflect (b + t * β)| := by
  refine ⟨(2 * k - b) / β, div_nonneg (by linarith) hβ.le, ?_⟩
  have e1 : b + (2 * k - b) / β * β = 0 + 2 * k := by field_simp; ring
  have e2 : a + (2 * k - b) / β * α = a + α / β * (2 * k - b) := by field_simp
  rw [e1, e2, reflect_periodic, reflect_self le_rfl (by norm_num)]
  have h1 := reflect_lip (a + α / β * (2 * k - b)) (1 + 2 * N)
  rw [reflect_periodic, reflect_self (by norm_num) le_rfl] at h1
  rw [show a + α / β * (2 * k - b) - (1 + 2 * N) = a + α / β * (2 * k - b) - (2 * N + 1) by ring] at h1
  have h2 := (abs_le.mp (h1.trans h)).1
  have := reflect_nonneg (a + α / β * (2 * k - b))
  rw [sub_zero, abs_of_nonneg this]; linarith

lemma core3 (a b α β : ℝ) (hα : 0 < α) (hαβ : α < β) :
    ∃ t : ℝ, 0 ≤ t ∧ 2/3 ≤ |reflect (a + t * α) - reflect (b + t * β)| := by
  have hβ : 0 < β := hα.trans hαβ
  set r := α / β with hr
  have hr0 : 0 < r := div_pos hα hβ
  have hr1 : r < 1 := (div_lt_one hβ).mpr hαβ
  set c := a + r * (1 - b)
  have ec : ∀ k : ℤ, a + r * (2 * k + 1 - b) = c + k * (2 * r) := fun k => by simp only [c]; ring
  rcases le_or_gt r (1/3) with hA | hA
  · obtain ⟨m, hm, N, hN⟩ := cover c (2 * r) ((b - 1) / 2) (by linarith) (by linarith)
    exact hit_one a b α β hβ m hm N (by rw [ec]; exact hN)
  rcases le_or_gt (2/3) r with hB | hB
  · obtain ⟨m, hm, N, hN⟩ := cover_back c (2 - 2 * r) ((b - 1) / 2) (by linarith) (by linarith)
    exact hit_one a b α β hβ m hm (m + N) (by rw [ec]; push_cast; convert hN using 2; ring)
  rcases lt_trichotomy r (1/2) with hC | hC | hC
  · obtain ⟨m, hm, N, hN⟩ := cover_back c (2 - 4 * r) ((b - 1) / 4) (by linarith) (by linarith)
    exact hit_one a b α β hβ (2 * m) (by push_cast; linarith) (m + N)
      (by rw [ec]; push_cast; convert hN using 2; ring)
  · -- r = 1/2
    set M := round c
    have hM := abs_sub_round c
    rcases le_or_gt (|c - M|) (1/3) with h1 | h1
    · set N : ℤ := ⌈((b - 1) / 2 + M) / 2⌉
      have hN : ((b - 1) / 2 + M) / 2 ≤ N := Int.le_ceil _
      refine hit_one a b α β hβ (2 * N - M) (by push_cast; linarith) N ?_
      have e : a + α / β * (2 * (((2 * N - M : ℤ)) : ℝ) + 1 - b) - 2 * (N:ℝ) = c - M := by
        rw [← hr, hC, show c = a + r * (1 - b) from rfl, hC]; push_cast; ring
      rw [e]; exact h1
    · have : ∃ M' : ℤ, |c - 1/2 - M'| ≤ 1/3 := by
        rcases le_total 0 (c - M) with h2 | h2
        · rw [abs_of_nonneg h2] at h1 hM
          exact ⟨M, by rw [abs_le]; constructor <;> linarith⟩
        · rw [abs_of_nonpos h2] at h1 hM
          exact ⟨M - 1, by push_cast; rw [abs_le]; constructor <;> linarith⟩
      obtain ⟨M', hM'⟩ := this
      set N : ℤ := ⌈(b / 2 + M') / 2⌉
      have hN : (b / 2 + M') / 2 ≤ N := Int.le_ceil _
      refine hit_zero a b α β hβ (2 * N - M' + 1) (by push_cast; linarith) N ?_
      have e : a + α / β * (2 * (((2 * N - M' + 1 : ℤ)) : ℝ) - b) - (2 * (N:ℝ) + 1) = c - 1/2 - M' := by
        rw [← hr, hC, show c = a + r * (1 - b) from rfl, hC]; push_cast; ring
      rw [e]; exact hM'
  · obtain ⟨m, hm, N, hN⟩ := cover c (4 * r - 2) ((b - 1) / 4) (by linarith) (by linarith)
    exact hit_one a b α β hβ (2 * m) (by push_cast; linarith) (N + m)
      (by rw [ec]; push_cast; convert hN using 2; ring)

lemma coord_le_sep {d : ℕ} (a b : Fin d → ℝ) (j : Fin d) : |a j - b j| ≤ separation a b := by
  unfold separation; rw [← Real.sqrt_sq_eq_abs]; apply Real.sqrt_le_sqrt
  exact Finset.single_le_sum (f := fun j => (a j - b j)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ j)

lemma absify (a α : ℝ) : ∃ a' : ℝ, ∀ t : ℝ, reflect (a + t * α) = reflect (a' + t * |α|) := by
  rcases le_total 0 α with h | h
  · exact ⟨a, fun t => by rw [abs_of_nonneg h]⟩
  · exact ⟨-a, fun t => by rw [abs_of_nonpos h, ← reflect_neg]; ring_nf⟩

lemma core3' (a b α β : ℝ) (hα : α ≠ 0) (hβ : β ≠ 0) (h : |α| ≠ |β|) :
    ∃ t : ℝ, 0 ≤ t ∧ 2/3 ≤ |reflect (a + t * α) - reflect (b + t * β)| := by
  obtain ⟨a', ha⟩ := absify a α
  obtain ⟨b', hb⟩ := absify b β
  simp only [ha, hb]
  rcases lt_or_gt_of_ne h with h | h
  · exact core3 a' b' |α| |β| (abs_pos.mpr hα) h
  · obtain ⟨t, ht, h2⟩ := core3 b' a' |β| |α| (abs_pos.mpr hβ) h
    exact ⟨t, ht, by rw [abs_sub_comm]; exact h2⟩

lemma part3 (x v : Configuration 2 2) (hv : MeetsSpeedAndAngleConditions v) :
    ∃ t : ℝ, 0 ≤ t ∧ 2 / 3 ≤ separation (position x v t 0) (position x v t 1) := by
  obtain ⟨hs, -, hirr⟩ := hv
  have hne : ∀ i j, v i j ≠ 0 := by
    intro i j h0
    apply hirr i j
    refine ⟨1/2, ?_⟩
    simp only [axisAngle, h0, zero_div, Real.arccos_zero]
    have := Real.pi_pos
    push_cast; field_simp
  have : ∃ j, |v 0 j| ≠ |v 1 j| := by
    by_contra hc
    push_neg at hc
    have : separation (v 0) 0 = separation (v 1) 0 := by
      unfold separation
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      simp only [Pi.zero_apply, sub_zero]
      rw [← sq_abs, hc j, sq_abs]
    exact absurd (hs this) (by decide)
  obtain ⟨j, hj⟩ := this
  obtain ⟨t, ht, h2⟩ := core3' (x 0 j) (x 1 j) (v 0 j) (v 1 j) (hne 0 j) (hne 1 j) hj
  exact ⟨t, ht, h2.trans (coord_le_sep (position x v t 0) (position x v t 1) j)⟩

lemma angle_irr (x : ℝ) (q0 : ℚ) (hx1 : |x| ≤ 1) (hx : x ^ 2 = q0)
    (h : ((2 * q0 - 1 : ℚ) : ℝ) ∉ ({-1, -1 / 2, 0, 1 / 2, 1} : Set ℝ)) :
    Irrational (Real.arccos x / Real.pi) := by
  rintro ⟨q, hq⟩
  have hθ : Real.arccos x = q * Real.pi := by
    rw [hq]; field_simp [Real.pi_pos.ne']
  have hc : Real.cos (2 * Real.arccos x) = ((2 * q0 - 1 : ℚ) : ℝ) := by
    rw [Real.cos_two_mul, Real.cos_arccos (abs_le.mp hx1).1 (abs_le.mp hx1).2, hx]; push_cast; ring
  apply h
  rw [← hc]
  apply niven
  · exact ⟨2 * q, by rw [hθ]; push_cast; ring⟩
  · exact ⟨_, hc⟩

lemma ex_sep (i : Fin 2) : separation (exampleVelocity i) 0 =
    Real.sqrt (if i = 0 then 5 else 37) := by
  fin_cases i <;> simp [separation, exampleVelocity, Fin.sum_univ_two] <;> norm_num

lemma ex_val (i j : Fin 2) : ∃ x : ℝ, ∃ q : ℚ, axisAngle exampleVelocity i j = Real.arccos x ∧
    x ^ 2 = q ∧ |x| ≤ 1 ∧ q = (if i = 0 then (if j = 0 then 1/5 else 4/5) else
      (if j = 0 then 1/37 else 36/37)) := by
  have key : ∀ (p r : ℝ) (q : ℚ), 0 < r → p ^ 2 / r = q → q ≤ 1 →
      (p / Real.sqrt r) ^ 2 = q ∧ |p / Real.sqrt r| ≤ 1 := by
    intro p r q hr h hq
    have e : (p / Real.sqrt r) ^ 2 = q := by rw [div_pow, Real.sq_sqrt hr.le, h]
    refine ⟨e, ?_⟩
    rw [← sq_le_one_iff_abs_le_one, e]; exact_mod_cast hq
  fin_cases i <;> fin_cases j
  · obtain ⟨h1, h2⟩ := key 1 5 (1/5) (by norm_num) (by norm_num) (by norm_num)
    exact ⟨_, _, by simp only [axisAngle, ex_sep]; simp [exampleVelocity], h1, h2, by simp⟩
  · obtain ⟨h1, h2⟩ := key 2 5 (4/5) (by norm_num) (by norm_num) (by norm_num)
    exact ⟨_, _, by simp only [axisAngle, ex_sep]; simp [exampleVelocity], h1, h2, by simp⟩
  · obtain ⟨h1, h2⟩ := key 1 37 (1/37) (by norm_num) (by norm_num) (by norm_num)
    exact ⟨_, _, by simp only [axisAngle, ex_sep]; simp [exampleVelocity], h1, h2, by simp⟩
  · obtain ⟨h1, h2⟩ := key 6 37 (36/37) (by norm_num) (by norm_num) (by norm_num)
    exact ⟨_, _, by simp only [axisAngle, ex_sep]; simp [exampleVelocity], h1, h2, by simp⟩

lemma ex_cos (i j : Fin 2) : Real.cos (axisAngle exampleVelocity i j) ^ 2 =
    ((if i = 0 then (if j = 0 then 1/5 else 4/5) else (if j = 0 then 1/37 else 36/37) : ℚ) : ℝ) := by
  obtain ⟨x, q, h1, h2, h3, h4⟩ := ex_val i j
  rw [h1, Real.cos_arccos (abs_le.mp h3).1 (abs_le.mp h3).2, h2, h4]

lemma ex_meets : MeetsSpeedAndAngleConditions exampleVelocity := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j h
    simp only [ex_sep] at h
    fin_cases i <;> fin_cases j <;> simp at h ⊢ <;>
      rw [Real.sqrt_inj (by norm_num) (by norm_num)] at h <;> norm_num at h
  · rintro ⟨i, j⟩ ⟨k, l⟩ h
    have h' := congrArg (fun θ => Real.cos θ ^ 2) h
    simp only [ex_cos] at h'
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> (try rfl) <;> norm_num at h'
  · intro i j
    obtain ⟨x, q, h1, h2, h3, h4⟩ := ex_val i j
    rw [h1]
    apply angle_irr x q h3 h2
    fin_cases i <;> fin_cases j <;> simp at h4 <;> subst h4 <;> norm_num

lemma near (u δ : ℝ) (k : ℤ) : |reflect (u + δ + 2 * k) - reflect u| ≤ |δ| := by
  rw [reflect_periodic]; simpa using reflect_lip (u + δ) u

lemma key (a b c e t η : ℝ) (h : |reflect (a + t) - reflect (b + t)| ≤ η)
    (hab : ∀ j : ℤ, η < |a - b - 2 * j|) :
    |reflect (c - (a + b)) - reflect (e - 3 * (a + b))| - 4 * η ≤
      |reflect (c + 2 * t) - reflect (e + 6 * t)| := by
  obtain ⟨k, hk⟩ := reflect_repr (a + t)
  obtain ⟨m, hm⟩ := reflect_repr (b + t)
  set p := reflect (a + t)
  set q := reflect (b + t)
  have hex : ∃ δ : ℝ, |δ| ≤ η ∧ ∃ N : ℤ, 2 * t = -(a + b) + δ + 2 * N := by
    rcases hk with hk | hk <;> rcases hm with hm | hm
    · exfalso; have := hab (k - m); push_cast at this
      rw [show a - b - 2 * ((k:ℝ) - m) = p - q by linarith] at this; linarith
    · exact ⟨p - q, h, k + m, by push_cast; linarith⟩
    · exact ⟨q - p, by rw [abs_sub_comm]; exact h, k + m, by push_cast; linarith⟩
    · exfalso; have := hab (k - m); push_cast at this
      rw [show a - b - 2 * ((k:ℝ) - m) = -(p - q) by linarith, abs_neg] at this; linarith
  obtain ⟨δ, hδ, N, hN⟩ := hex
  have h1 := near (c - (a + b)) δ N
  have h2 := near (e - 3 * (a + b)) (3 * δ) (3 * N)
  rw [show c - (a + b) + δ + 2 * (N:ℝ) = c + 2 * t by linarith] at h1
  push_cast at h2
  rw [show e - 3 * (a + b) + 3 * δ + 2 * (3 * (N:ℝ)) = e + 6 * t by linarith, abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 3)] at h2
  have t1 := abs_sub_le (reflect (c - (a + b))) (reflect (c + 2 * t)) (reflect (e - 3 * (a + b)))
  have t2 := abs_sub_le (reflect (c + 2 * t)) (reflect (e + 6 * t)) (reflect (e - 3 * (a + b)))
  rw [abs_sub_comm] at h1
  linarith

lemma three_bound (s : ℝ) : |reflect s - reflect (3 * s)| ≤ 2 / 3 := by
  obtain ⟨k, hk⟩ := reflect_repr s
  have r0 := reflect_nonneg s
  have r1 := reflect_le_one s
  set r := reflect s
  have e3 : reflect (3 * s) = reflect (3 * r) := by
    rcases hk with hk | hk
    · rw [hk, show 3 * (r + 2 * (k:ℝ)) = 3 * r + 2 * ((3 * k : ℤ) : ℝ) by push_cast; ring,
        reflect_periodic]
    · rw [hk, show 3 * (-r + 2 * (k:ℝ)) = -(3 * r) + 2 * ((3 * k : ℤ) : ℝ) by push_cast; ring,
        reflect_periodic, reflect_neg]
  rw [e3]
  rcases le_or_gt r (1/3) with h | h
  · rw [reflect_self (by linarith) (by linarith), abs_le]; constructor <;> linarith
  rcases le_or_gt r (2/3) with h' | h'
  · rw [show 3 * r = -(2 - 3 * r) + 2 * ((1:ℤ):ℝ) by push_cast; ring, reflect_periodic, reflect_neg,
      reflect_self (by linarith) (by linarith), abs_le]; constructor <;> linarith
  · rw [show 3 * r = (3 * r - 2) + 2 * ((1:ℤ):ℝ) by push_cast; ring, reflect_periodic,
      reflect_self (by linarith) (by linarith), abs_le]; constructor <;> linarith

lemma pos_ex (x : Configuration 2 2) (t : ℝ) :
    position x exampleVelocity t 0 0 = reflect (x 0 0 + t) ∧
    position x exampleVelocity t 1 0 = reflect (x 1 0 + t) ∧
    position x exampleVelocity t 0 1 = reflect (x 0 1 + 2 * t) ∧
    position x exampleVelocity t 1 1 = reflect (x 1 1 + 6 * t) := by
  simp [position, exampleVelocity, mul_comm]

lemma sep_two (a b : Fin 2 → ℝ) : separation a b = Real.sqrt ((a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2) := by
  simp [separation, Fin.sum_univ_two]

lemma fits_diff {y : Configuration 2 2} {s : ℝ} (h : FitsInSubcube y s) (j : Fin 2) :
    |y 0 j - y 1 j| ≤ s := by
  obtain ⟨cr, hc⟩ := h
  obtain ⟨-, -, h3⟩ := hc j
  have := h3 0; have := h3 1
  rw [abs_le]; constructor <;> linarith [(h3 0).1, (h3 0).2, (h3 1).1, (h3 1).2]

open MeasureTheory in
lemma box_pos (a1 b1 a2 b2 a3 b3 a4 b4 : ℝ) (h1 : a1 < b1) (h2 : a2 < b2) (h3 : a3 < b3)
    (h4 : a4 < b4) : 0 < volume {x : Configuration 2 2 | x 0 0 ∈ Set.Ioo a1 b1 ∧
      x 1 0 ∈ Set.Ioo a2 b2 ∧ x 0 1 ∈ Set.Ioo a3 b3 ∧ x 1 1 ∈ Set.Ioo a4 b4} := by
  apply IsOpen.measure_pos
  · refine IsOpen.inter ?_ (IsOpen.inter ?_ (IsOpen.inter ?_ ?_)) <;>
      exact isOpen_Ioo.preimage (by fun_prop)
  · refine ⟨fun i j => if i = 0 then (if j = 0 then (a1 + b1) / 2 else (a3 + b3) / 2)
      else (if j = 0 then (a2 + b2) / 2 else (a4 + b4) / 2), ?_⟩
    simp only [Set.mem_setOf_eq, Set.mem_Ioo]
    simp
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

lemma cube_of_box {x : Configuration 2 2} {a1 b1 a2 b2 a3 b3 a4 b4 : ℝ}
    (hb : 0 ≤ a1 ∧ b1 ≤ 1 ∧ 0 ≤ a2 ∧ b2 ≤ 1 ∧ 0 ≤ a3 ∧ b3 ≤ 1 ∧ 0 ≤ a4 ∧ b4 ≤ 1)
    (hx : x 0 0 ∈ Set.Ioo a1 b1 ∧ x 1 0 ∈ Set.Ioo a2 b2 ∧ x 0 1 ∈ Set.Ioo a3 b3 ∧
      x 1 1 ∈ Set.Ioo a4 b4) : x ∈ unitCube 2 2 := by
  obtain ⟨⟨p1, q1⟩, ⟨p2, q2⟩, ⟨p3, q3⟩, ⟨p4, q4⟩⟩ := hx
  obtain ⟨c1, d1, c2, d2, c3, d3, c4, d4⟩ := hb
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> constructor <;> linarith

lemma int_cases_abs (D η : ℝ) (j : ℤ) (h0 : η < |D|) (hD : |D| ≤ 1) (hη : η < 1) :
    η < |D - 2 * j| := by
  rw [abs_le] at hD
  rcases lt_trichotomy j 0 with hj | hj | hj
  · have : (j:ℝ) ≤ -1 := by exact_mod_cast (by omega : j ≤ -1)
    rw [abs_of_pos (by linarith)]; linarith
  · subst hj; simpa using h0
  · have : (1:ℝ) ≤ j := by exact_mod_cast hj
    rw [abs_of_neg (by linarith)]; linarith

lemma collision_of_core (x : Configuration 2 2)
    (core : (∀ t, ¬ (|reflect (x 0 0 + t) - reflect (x 1 0 + t)| ≤ 1/20 ∧
      |reflect (x 0 1 + 2 * t) - reflect (x 1 1 + 6 * t)| ≤ 1/20)) ∨
      (∀ t, ¬ (|reflect (x 0 0 + t) - reflect (x 1 0 + t)| ≤ 0 ∧
      |reflect (x 0 1 + 2 * t) - reflect (x 1 1 + 6 * t)| ≤ 0))) :
    CollisionFree x exampleVelocity := by
  intro t _ i j hij heq
  have heq' : position x exampleVelocity t 0 = position x exampleVelocity t 1 := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact heq
    · exact heq.symm
    · exact absurd rfl hij
  obtain ⟨e1, e2, e3, e4⟩ := pos_ex x t
  have c0 := congrFun heq' 0
  have c1 := congrFun heq' 1
  rw [e1, e2] at c0; rw [e3, e4] at c1
  rcases core with h | h
  · exact h t ⟨by rw [c0, sub_self, abs_zero]; norm_num, by rw [c1, sub_self, abs_zero]; norm_num⟩
  · exact h t ⟨by rw [c0, sub_self, abs_zero], by rw [c1, sub_self, abs_zero]⟩

open MeasureTheory in
lemma part4c : 0 < volume {x : Configuration 2 2 | x ∈ unitCube 2 2 ∧
        CollisionFree x exampleVelocity ∧ ∀ t : ℝ, 0 ≤ t →
          ¬ FitsInSubcube (position x exampleVelocity t) (1 / 20)} := by
  refine lt_of_lt_of_le (box_pos 0 (1/100) (1/2) (51/100) (1/2) (51/100) (99/100) 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (measure_mono ?_)
  intro x hx
  have core : ∀ t, ¬ (|reflect (x 0 0 + t) - reflect (x 1 0 + t)| ≤ 1/20 ∧
      |reflect (x 0 1 + 2 * t) - reflect (x 1 1 + 6 * t)| ≤ 1/20) := by
    rintro t ⟨h1, h2⟩
    obtain ⟨⟨p1, q1⟩, ⟨p2, q2⟩, ⟨p3, q3⟩, ⟨p4, q4⟩⟩ := hx
    have hab : ∀ j : ℤ, (1/20:ℝ) < |x 0 0 - x 1 0 - 2 * j| := by
      intro j
      apply int_cases_abs _ _ j
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_le]; constructor <;> linarith
      · norm_num
    have hk := key (x 0 0) (x 1 0) (x 0 1) (x 1 1) t (1/20) h1 hab
    have r1 : reflect (x 0 1 - (x 0 0 + x 1 0)) ≤ 1/50 := by
      refine (reflect_le _ 0).trans ?_
      simp only [Int.cast_zero, mul_zero, sub_zero]
      rw [abs_le]; constructor <;> linarith
    have r2 : reflect (x 1 1 - 3 * (x 0 0 + x 1 0)) = 3 * (x 0 0 + x 1 0) - x 1 1 := by
      rw [← reflect_neg, neg_sub]; exact reflect_self (by linarith) (by linarith)
    have r0 := reflect_nonneg (x 0 1 - (x 0 0 + x 1 0))
    rw [r2, abs_of_neg (by linarith)] at hk
    linarith
  refine ⟨cube_of_box (by norm_num) hx, collision_of_core x (Or.inl core), ?_⟩
  intro t _ hfit
  apply core t
  have d0 := fits_diff hfit 0
  have d1 := fits_diff hfit 1
  obtain ⟨e1, e2, e3, e4⟩ := pos_ex x t
  rw [e1, e2] at d0; rw [e3, e4] at d1
  exact ⟨d0, d1⟩

open MeasureTheory in
lemma part4b (ε : ℝ) (hε : 0 < ε) : 0 < volume {x : Configuration 2 2 | x ∈ unitCube 2 2 ∧
        CollisionFree x exampleVelocity ∧ ∀ t : ℝ, 0 ≤ t →
          separation (position x exampleVelocity t 0) (position x exampleVelocity t 1) <
            2 / 3 + ε} := by
  set δ := min (1/100) (ε/10) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ1 : δ ≤ 1/100 := min_le_left _ _
  have hδ2 : δ ≤ ε/10 := min_le_right _ _
  refine lt_of_lt_of_le (box_pos (1/10) (1/10 + δ) (1/10 + 2 * δ) (1/10 + 3 * δ) 0 δ 0 δ
    (by linarith) (by linarith) (by linarith) (by linarith)) (measure_mono ?_)
  intro x hx
  obtain ⟨⟨p1, q1⟩, ⟨p2, q2⟩, ⟨p3, q3⟩, ⟨p4, q4⟩⟩ := hx
  have core : ∀ t, ¬ (|reflect (x 0 0 + t) - reflect (x 1 0 + t)| ≤ 0 ∧
      |reflect (x 0 1 + 2 * t) - reflect (x 1 1 + 6 * t)| ≤ 0) := by
    rintro t ⟨h1, h2⟩
    have hab : ∀ j : ℤ, (0:ℝ) < |x 0 0 - x 1 0 - 2 * j| := by
      intro j
      apply int_cases_abs _ _ j
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_le]; constructor <;> linarith
      · norm_num
    have hk := key (x 0 0) (x 1 0) (x 0 1) (x 1 1) t 0 h1 hab
    have r1 : reflect (x 0 1 - (x 0 0 + x 1 0)) = (x 0 0 + x 1 0) - x 0 1 := by
      rw [← reflect_neg, neg_sub]; exact reflect_self (by linarith) (by linarith)
    have r2 : reflect (x 1 1 - 3 * (x 0 0 + x 1 0)) = 3 * (x 0 0 + x 1 0) - x 1 1 := by
      rw [← reflect_neg, neg_sub]; exact reflect_self (by linarith) (by linarith)
    rw [r1, r2, abs_of_neg (by linarith)] at hk
    linarith
  refine ⟨cube_of_box ⟨by norm_num, by linarith, by linarith, by linarith, le_rfl, by linarith,
    le_rfl, by linarith⟩ ⟨⟨p1, q1⟩, ⟨p2, q2⟩, ⟨p3, q3⟩, ⟨p4, q4⟩⟩,
    collision_of_core x (Or.inr core), ?_⟩
  intro t _
  rw [sep_two]
  obtain ⟨e1, e2, e3, e4⟩ := pos_ex x t
  rw [e1, e2, e3, e4]
  set A := reflect (x 0 0 + t) - reflect (x 1 0 + t)
  set B := reflect (x 0 1 + 2 * t) - reflect (x 1 1 + 6 * t)
  have hA : |A| < 3 * δ := by
    have := reflect_lip (x 0 0 + t) (x 1 0 + t)
    have h' : |x 0 0 + t - (x 1 0 + t)| < 3 * δ := by
      rw [show x 0 0 + t - (x 1 0 + t) = x 0 0 - x 1 0 by ring, abs_lt]
      constructor <;> linarith
    exact lt_of_le_of_lt this h'
  have hB : |B| < 2 / 3 + 2 * δ := by
    have l1 := reflect_lip (x 0 1 + 2 * t) (2 * t)
    have l2 := three_bound (2 * t)
    have l3 := reflect_lip (6 * t) (x 1 1 + 6 * t)
    rw [show x 0 1 + 2 * t - 2 * t = x 0 1 by ring, abs_of_pos p3] at l1
    rw [show 6 * t - (x 1 1 + 6 * t) = -x 1 1 by ring, abs_neg, abs_of_pos p4] at l3
    rw [show 3 * (2 * t) = 6 * t by ring] at l2
    have t1 := abs_sub_le (reflect (x 0 1 + 2 * t)) (reflect (2 * t)) (reflect (x 1 1 + 6 * t))
    have t2 := abs_sub_le (reflect (2 * t)) (reflect (6 * t)) (reflect (x 1 1 + 6 * t))
    linarith
  have hs : Real.sqrt (A ^ 2 + B ^ 2) ≤ |A| + |B| := by
    rw [Real.sqrt_le_left]
    · nlinarith [sq_abs A, sq_abs B, abs_nonneg A, abs_nonneg B]
    · positivity
  linarith

end OMA.S_mo_177018

theorem OMA.solution : type_of% @OMA.S_mo_177018.main := by
  refine ⟨fun n d x v _ => ⟨OMA.S_mo_177018.noRel_of_visits x v,
    OMA.S_mo_177018.visits_of_noRel x v⟩,
    fun n d hn hd x v _ hv => OMA.S_mo_177018.part2 n d hn hd x v hv,
    fun x v _ hv => OMA.S_mo_177018.part3 x v hv,
    OMA.S_mo_177018.ex_meets, OMA.S_mo_177018.part4b, OMA.S_mo_177018.part4c⟩
