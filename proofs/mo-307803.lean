import OMAStatements.S_mo_307803
open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace OMA.X_mo_307803

noncomputable def cl (u : ℝ) : ℝ := min (max u 0) 1

lemma cl_cont : Continuous cl := by unfold cl; fun_prop

lemma cl_mono : Monotone cl := fun a b h => min_le_min_right _ (max_le_max_right _ h)

lemma cl_nonneg (u : ℝ) : 0 ≤ cl u := le_min (le_max_right _ _) zero_le_one

lemma cl_le_one (u : ℝ) : cl u ≤ 1 := min_le_right _ _

noncomputable def psi (s : ℝ) : ℝ := ∫ u in (0:ℝ)..s, cl u

lemma psi_deriv (s : ℝ) : HasDerivAt psi (cl s) s :=
  (cl_cont.integral_hasStrictDerivAt 0 s).hasDerivAt

lemma psi_diff : Differentiable ℝ psi := fun s => (psi_deriv s).differentiableAt

lemma psi_deriv_eq : deriv psi = cl := funext fun s => (psi_deriv s).deriv

lemma psi_c1 : ContDiff ℝ 1 psi :=
  contDiff_one_iff_deriv.2 ⟨psi_diff, by rw [psi_deriv_eq]; exact cl_cont⟩

lemma psi_convex : ConvexOn ℝ univ psi :=
  MonotoneOn.convexOn_of_deriv convex_univ psi_c1.continuous.continuousOn psi_diff.differentiableOn
    (by rw [psi_deriv_eq]; exact cl_mono.monotoneOn _)

lemma psi_mono : Monotone psi :=
  monotone_of_deriv_nonneg psi_diff (fun s => by rw [psi_deriv_eq]; exact cl_nonneg s)

lemma psi_zero_of_nonpos (s : ℝ) (hs : s ≤ 0) : psi s = 0 := by
  unfold psi
  rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) (fun u hu => ?_)]
  · simp
  · rw [uIcc_of_ge hs] at hu
    simp only [cl, max_eq_right hu.2, min_eq_left zero_le_one]

lemma psi_nonneg (s : ℝ) : 0 ≤ psi s := by
  rcases le_total s 0 with h | h
  · rw [psi_zero_of_nonpos s h]
  · rw [← psi_zero_of_nonpos 0 le_rfl]; exact psi_mono h

lemma psi_le (s : ℝ) (hs : 0 ≤ s) : psi s ≤ s := by
  unfold psi
  calc (∫ u in (0:ℝ)..s, cl u) ≤ ∫ u in (0:ℝ)..s, (1:ℝ) :=
        intervalIntegral.integral_mono_on hs (cl_cont.intervalIntegrable _ _)
          intervalIntegrable_const (fun u _ => cl_le_one u)
    _ = s := by simp

lemma psi_ge (s : ℝ) (hs : 1 ≤ s) : s - 1 ≤ psi s := by
  unfold psi
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1) (cl_cont.intervalIntegrable _ _)
    (cl_cont.intervalIntegrable _ _)]
  have h0 : 0 ≤ ∫ u in (0:ℝ)..1, cl u := intervalIntegral.integral_nonneg zero_le_one (fun u _ => cl_nonneg u)
  have h1 : (∫ u in (1:ℝ)..s, cl u) = s - 1 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1:ℝ)) (fun u hu => ?_)]
    · simp
    · rw [uIcc_of_le hs] at hu
      simp only [cl, max_eq_left (zero_le_one.trans hu.1), min_eq_right hu.1]
  linarith

lemma psi_shift_le (t c : ℝ) (ht : 0 ≤ t) (hc : 0 ≤ c) : psi (t - c) ≤ if c ≤ t then t else 0 := by
  split_ifs with h
  · exact (psi_le _ (by linarith)).trans (by linarith)
  · rw [psi_zero_of_nonpos _ (by linarith)]

lemma psi_shift_le' (t c : ℝ) (ht : 0 ≤ t) (hc : 0 ≤ c) : psi (t - c) ≤ t := by
  have := psi_shift_le t c ht hc
  split_ifs at this <;> linarith

lemma psi_shift_convex (c : ℝ) : ConvexOn ℝ univ (fun t => psi (t - c)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have := psi_convex.2 (mem_univ (x - c)) (mem_univ (y - c)) ha hb hab
  have e : a • (x - c) + b • (y - c) = a • x + b • y - c := by
    simp only [smul_eq_mul]; rw [← sub_eq_zero]; linear_combination (-c) * hab
  rw [e] at this
  exact this


noncomputable def Sm (C : ℕ → ℝ≥0) (M : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range M, (2:ℝ) ^ k * psi (t - C k)

noncomputable def Phi (C : ℕ → ℝ≥0) (t : ℝ) : ℝ := t + Sm C (⌊t⌋₊ + 1) t

lemma Sm_stable (C : ℕ → ℝ≥0) (hC : ∀ k : ℕ, (k:ℝ) ≤ (C k : ℝ)) (t : ℝ) (M : ℕ) (hM : ⌊t⌋₊ + 1 ≤ M) :
    Sm C M t = Sm C (⌊t⌋₊ + 1) t := by
  unfold Sm
  symm
  refine Finset.sum_subset (Finset.range_mono hM) (fun k _ hk => ?_)
  simp only [Finset.mem_range, not_lt] at hk
  have h1 : t < (⌊t⌋₊ + 1 : ℕ) := by push_cast; exact Nat.lt_floor_add_one t
  have h2 : ((⌊t⌋₊ + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
  rw [psi_zero_of_nonpos _ (by linarith [hC k]), mul_zero]

lemma Phi_eq (C : ℕ → ℝ≥0) (hC : ∀ k : ℕ, (k:ℝ) ≤ (C k : ℝ)) (t : ℝ) (M : ℕ) (hM : ⌊t⌋₊ + 1 ≤ M) :
    Phi C t = t + Sm C M t := by
  rw [Phi, Sm_stable C hC t M hM]

lemma Sm_c1 (C : ℕ → ℝ≥0) (M : ℕ) : ContDiff ℝ 1 (Sm C M) := by
  unfold Sm
  refine ContDiff.sum fun k _ => contDiff_const.mul (psi_c1.comp (contDiff_id.sub contDiff_const))

lemma Sm_convex (C : ℕ → ℝ≥0) (M : ℕ) : ConvexOn ℝ univ (Sm C M) := by
  induction M with
  | zero =>
    have e : Sm C 0 = fun _ => (0:ℝ) := by funext t; simp [Sm]
    rw [e]; exact convexOn_const (0:ℝ) convex_univ
  | succ M ih =>
    have e : Sm C (M + 1) = fun t => Sm C M t + (2:ℝ) ^ M * psi (t - C M) := by
      funext t; simp [Sm, Finset.sum_range_succ]
    rw [e]
    exact ih.add ((psi_shift_convex _).smul (by positivity))

lemma Sm_mono (C : ℕ → ℝ≥0) (M : ℕ) : Monotone (Sm C M) := fun x y h =>
  Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (psi_mono (by linarith)) (by positivity)

lemma Sm_nonneg (C : ℕ → ℝ≥0) (M : ℕ) (t : ℝ) : 0 ≤ Sm C M t :=
  Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (psi_nonneg _)

lemma Phi_c1 (C : ℕ → ℝ≥0) (hC : ∀ k : ℕ, (k:ℝ) ≤ (C k : ℝ)) : ContDiff ℝ 1 (Phi C) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have hev : (fun t => t + Sm C (⌊x + 1⌋₊ + 1) t) =ᶠ[nhds x] Phi C := by
    filter_upwards [Iio_mem_nhds (lt_add_one x)] with t ht
    rw [Phi_eq C hC t (⌊x + 1⌋₊ + 1) (by have := Nat.floor_le_floor (show t ≤ x + 1 from le_of_lt ht); omega)]
  exact (contDiff_id.add (Sm_c1 C _)).contDiffAt.congr_of_eventuallyEq hev.symm

lemma Phi_convex (C : ℕ → ℝ≥0) (hC : ∀ k : ℕ, (k:ℝ) ≤ (C k : ℝ)) : ConvexOn ℝ (Ici 0) (Phi C) := by
  refine ⟨convex_Ici 0, fun x _ y _ a b ha hb hab => ?_⟩
  set M := ⌊max x y⌋₊ + 1
  have hx : ⌊x⌋₊ + 1 ≤ M := by have := Nat.floor_le_floor (le_max_left x y); omega
  have hy : ⌊y⌋₊ + 1 ≤ M := by have := Nat.floor_le_floor (le_max_right x y); omega
  have hz : ⌊a • x + b • y⌋₊ + 1 ≤ M := by
    have : a • x + b • y ≤ max x y := by
      simp only [smul_eq_mul]
      have h1 := mul_le_mul_of_nonneg_left (le_max_left x y) ha
      have h2 := mul_le_mul_of_nonneg_left (le_max_right x y) hb
      have h3 : a * max x y + b * max x y = max x y := by rw [← add_mul, hab, one_mul]
      linarith
    have := Nat.floor_le_floor this; omega
  rw [Phi_eq C hC _ M hx, Phi_eq C hC _ M hy, Phi_eq C hC _ M hz]
  have := (Sm_convex C M).2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [smul_eq_mul] at this ⊢
  nlinarith

lemma Phi_strictMono (C : ℕ → ℝ≥0) (hC : ∀ k : ℕ, (k:ℝ) ≤ (C k : ℝ)) : StrictMonoOn (Phi C) (Ici 0) := by
  intro x _ y _ hxy
  set M := ⌊y⌋₊ + 1
  rw [Phi_eq C hC x M (by have := Nat.floor_le_floor hxy.le; omega), Phi_eq C hC y M le_rfl]
  linarith [Sm_mono C M hxy.le]

lemma Phi_nonneg (C : ℕ → ℝ≥0) (t : ℝ) (ht : 0 ≤ t) : 0 ≤ Phi C t := by
  unfold Phi; linarith [Sm_nonneg C (⌊t⌋₊ + 1) t]

lemma Phi_ge (C : ℕ → ℝ≥0) (hC : ∀ k : ℕ, (k:ℝ) ≤ (C k : ℝ)) (k : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    (2:ℝ) ^ k * psi (t - C k) ≤ Phi C t := by
  rw [Phi_eq C hC t (max (k + 1) (⌊t⌋₊ + 1)) (le_max_right _ _)]
  have : (2:ℝ) ^ k * psi (t - C k) ≤ Sm C (max (k + 1) (⌊t⌋₊ + 1)) t := by
    unfold Sm
    refine Finset.single_le_sum (f := fun k => (2:ℝ) ^ k * psi (t - C k))
      (fun j _ => mul_nonneg (by positivity) (psi_nonneg _)) ?_
    simp only [Finset.mem_range]; omega
  linarith

lemma Phi_superlinear (C : ℕ → ℝ≥0) (hC : ∀ k : ℕ, (k:ℝ) ≤ (C k : ℝ)) :
    Tendsto (fun t => Phi C t / t) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 * b) (by norm_num : (1:ℝ) < 2)
  refine ⟨2 * ((C k : ℝ) + 1) + 1, fun t ht => ?_⟩
  have hC0 : (0:ℝ) ≤ C k := (C k).2
  have ht0 : 0 < t := by linarith
  have h1 := Phi_ge C hC k t ht0.le
  have h2 := psi_ge (t - C k) (by linarith)
  rw [le_div_iff₀ ht0]
  have h3 : (2:ℝ) ^ k * (t - C k - 1) ≤ Phi C t :=
    (mul_le_mul_of_nonneg_left h2 (by positivity)).trans h1
  have h4 : t / 2 ≤ t - C k - 1 := by linarith
  have h5 : 0 ≤ (2:ℝ) ^ k := by positivity
  nlinarith


lemma Phi_bound (C : ℕ → ℝ≥0) (hC : ∀ k : ℕ, (k:ℝ) ≤ (C k : ℝ)) (m : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    Phi C t ≤ (1 + m * 2 ^ m) * t + ∑ j ∈ Finset.range (⌊t⌋₊ + 1),
      (2:ℝ) ^ (m + j) * (if (C (m + j) : ℝ) ≤ t then t else 0) := by
  rw [Phi_eq C hC t (m + (⌊t⌋₊ + 1)) (by omega), Sm, Finset.sum_range_add]
  have h1 : ∑ k ∈ Finset.range m, (2:ℝ) ^ k * psi (t - C k) ≤ m * 2 ^ m * t := by
    calc ∑ k ∈ Finset.range m, (2:ℝ) ^ k * psi (t - C k)
        ≤ ∑ k ∈ Finset.range m, (2:ℝ) ^ m * t := by
          refine Finset.sum_le_sum fun k hk => ?_
          simp only [Finset.mem_range] at hk
          exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hk.le)
            (psi_shift_le' t _ ht (C k).2) (psi_nonneg _) (by positivity)
      _ = m * 2 ^ m * t := by simp; ring
  have h2 : ∑ j ∈ Finset.range (⌊t⌋₊ + 1), (2:ℝ) ^ (m + j) * psi (t - C (m + j)) ≤
      ∑ j ∈ Finset.range (⌊t⌋₊ + 1), (2:ℝ) ^ (m + j) * (if (C (m + j) : ℝ) ≤ t then t else 0) :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (psi_shift_le t _ ht (C _).2) (by positivity)
  nlinarith

lemma key_eps (n : ℕ) :
    (2:ℝ≥0∞) ^ n * ENNReal.ofReal (((2:ℝ) ^ n)⁻¹ * ((2:ℝ) ^ n)⁻¹) = 2⁻¹ ^ n := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, ← mul_assoc,
    ENNReal.mul_inv_cancel (by simp) (by simp), one_mul, ENNReal.inv_pow]

lemma geom_tail (m : ℕ) : ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ (m + j) = 2⁻¹ ^ m * 2 := by
  simp_rw [pow_add]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]

lemma int_bound {Ω ι : Type} [MeasurableSpace Ω] (μ : Measure Ω) (g : ι → Ω → ℝ)
    (hgm : ∀ i, StronglyMeasurable (g i)) (C C0 : ℕ → ℝ≥0)
    (hC : ∀ k : ℕ, (k:ℝ) ≤ (C k : ℝ)) (hCC : ∀ k, C0 k ≤ C k)
    (htail : ∀ k i, eLpNorm ({x | C0 k ≤ ‖g i x‖₊}.indicator (g i)) 1 μ ≤
      ENNReal.ofReal (((2:ℝ) ^ k)⁻¹ * ((2:ℝ) ^ k)⁻¹))
    (m : ℕ) (i : ι) (s : Set Ω) :
    ∫⁻ x in s, ENNReal.ofReal (Phi C |g i x|) ∂μ ≤
      ENNReal.ofReal (1 + m * 2 ^ m) * ∫⁻ x in s, ‖g i x‖ₑ ∂μ + 2⁻¹ ^ m * 2 := by
  set T : ℕ → Ω → ℝ≥0∞ := fun k => {x | C k ≤ ‖g i x‖₊}.indicator (fun x => ‖g i x‖ₑ) with hT
  have hTm : ∀ k, Measurable (T k) := fun k =>
    (measurable_enorm.comp (hgm i).measurable).indicator
      (measurableSet_le measurable_const (hgm i).measurable.nnnorm)
  have hpt : ∀ x, ENNReal.ofReal (Phi C |g i x|) ≤
      ENNReal.ofReal (1 + m * 2 ^ m) * ‖g i x‖ₑ + ∑' j, (2:ℝ≥0∞) ^ (m + j) * T (m + j) x := by
    intro x
    have hb := Phi_bound C hC m |g i x| (abs_nonneg _)
    refine (ENNReal.ofReal_le_ofReal hb).trans ?_
    refine (ENNReal.ofReal_add_le).trans (add_le_add ?_ ?_)
    · rw [ENNReal.ofReal_mul (by positivity), Real.enorm_eq_ofReal_abs]
    · rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity)]
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) (ENNReal.sum_le_tsum _)
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
      congr 1
      simp only [hT, Set.indicator, Set.mem_setOf_eq]
      have e : ((C (m + j) : ℝ) ≤ |g i x|) ↔ C (m + j) ≤ ‖g i x‖₊ := by
        rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs]
      by_cases hc : C (m + j) ≤ ‖g i x‖₊
      · rw [if_pos (e.2 hc), if_pos hc, Real.enorm_eq_ofReal_abs]
      · rw [if_neg (fun h => hc (e.1 h)), if_neg hc, ENNReal.ofReal_zero]
  have hTk : ∀ k, ∫⁻ x, T k x ∂μ ≤ ENNReal.ofReal (((2:ℝ) ^ k)⁻¹ * ((2:ℝ) ^ k)⁻¹) := by
    intro k
    refine le_trans ?_ (htail k i)
    rw [eLpNorm_one_eq_lintegral_enorm]
    refine lintegral_mono fun x => ?_
    rw [enorm_indicator_eq_indicator_enorm]
    exact Set.indicator_le_indicator_of_subset (fun y hy => (hCC k).trans hy) (fun _ => bot_le) x
  calc ∫⁻ x in s, ENNReal.ofReal (Phi C |g i x|) ∂μ
      ≤ ∫⁻ x in s, (ENNReal.ofReal (1 + m * 2 ^ m) * ‖g i x‖ₑ +
          ∑' j, (2:ℝ≥0∞) ^ (m + j) * T (m + j) x) ∂μ := lintegral_mono hpt
    _ = ENNReal.ofReal (1 + m * 2 ^ m) * ∫⁻ x in s, ‖g i x‖ₑ ∂μ +
          ∑' j, (2:ℝ≥0∞) ^ (m + j) * ∫⁻ x in s, T (m + j) x ∂μ := by
        have hm0 : Measurable fun x => ‖g i x‖ₑ := (hgm i).measurable.enorm
        have hm : Measurable fun x => ENNReal.ofReal (1 + m * 2 ^ m) * ‖g i x‖ₑ := hm0.const_mul _
        rw [lintegral_add_left hm, lintegral_const_mul _ hm0,
          lintegral_tsum (fun j => ((hTm _).const_mul _).aemeasurable)]
        congr 1
        exact tsum_congr fun j => lintegral_const_mul _ (hTm _)
    _ ≤ ENNReal.ofReal (1 + m * 2 ^ m) * ∫⁻ x in s, ‖g i x‖ₑ ∂μ + ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ (m + j) := by
        gcongr with j
        rw [← key_eps]
        gcongr
        exact (setLIntegral_le_lintegral _ _).trans (hTk _)
    _ = _ := by rw [geom_tail]


lemma eLp_eq {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (C : ℕ → ℝ≥0) (u : Ω → ℝ) (s : Set Ω)
    (hs : MeasurableSet s) :
    eLpNorm (s.indicator (fun x => Phi C |u x|)) 1 μ = ∫⁻ x in s, ENNReal.ofReal (Phi C |u x|) ∂μ := by
  rw [eLpNorm_one_eq_lintegral_enorm]
  simp_rw [enorm_indicator_eq_indicator_enorm]
  rw [lintegral_indicator hs]
  refine lintegral_congr fun x => ?_
  exact Real.enorm_eq_ofReal (Phi_nonneg C _ (abs_nonneg _))

lemma eLp_eq' {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (u : Ω → ℝ) (s : Set Ω)
    (hs : MeasurableSet s) :
    eLpNorm (s.indicator u) 1 μ = ∫⁻ x in s, ‖u x‖ₑ ∂μ := by
  rw [eLpNorm_one_eq_lintegral_enorm]
  simp_rw [enorm_indicator_eq_indicator_enorm]
  rw [lintegral_indicator hs]

lemma main_sm {Ω ι : Type} [MeasurableSpace Ω] (μ : Measure Ω) (g : ι → Ω → ℝ)
    (hgm : ∀ i, StronglyMeasurable (g i)) (hgu : UniformIntegrable g 1 μ) :
    ∃ C : ℕ → ℝ≥0, (∀ k : ℕ, (k:ℝ) ≤ (C k : ℝ)) ∧
      UniformIntegrable (fun i x => Phi C |g i x|) 1 μ := by
  have hspec : ∀ k : ℕ, ∃ c : ℝ≥0, ∀ i, eLpNorm ({x | c ≤ ‖g i x‖₊}.indicator (g i)) 1 μ ≤
      ENNReal.ofReal (((2:ℝ) ^ k)⁻¹ * ((2:ℝ) ^ k)⁻¹) := fun k =>
    hgu.spec one_ne_zero ENNReal.one_ne_top (by positivity)
  choose C0 hC0 using hspec
  set C : ℕ → ℝ≥0 := fun k => k + C0 k with hCdef
  have hC : ∀ k : ℕ, (k:ℝ) ≤ (C k : ℝ) := fun k => by simp [C]
  have hCC : ∀ k, C0 k ≤ C k := fun k => by simp [C]
  refine ⟨C, hC, ?_, ?_, ?_⟩
  · intro i
    exact ((Phi_c1 C hC).continuous.comp continuous_abs).comp_aestronglyMeasurable
      (hgm i).aestronglyMeasurable
  · intro ε hε
    obtain ⟨m, hm⟩ := ENNReal.exists_inv_two_pow_lt (ENNReal.ofReal_pos.2 (by positivity : 0 < ε / 4)).ne'
    set A : ℝ := 1 + m * 2 ^ m with hA
    have hA0 : 0 < A := by positivity
    obtain ⟨δ, hδ, hδs⟩ := hgu.2.1 (by positivity : 0 < ε / (2 * A))
    refine ⟨δ, hδ, fun i s hs hμs => ?_⟩
    rw [eLp_eq μ C (g i) s hs]
    have h1 := hδs i s hs hμs
    rw [eLp_eq' μ (g i) s hs] at h1
    refine (int_bound μ g hgm C C0 hC hCC hC0 m i s).trans ?_
    calc ENNReal.ofReal A * ∫⁻ x in s, ‖g i x‖ₑ ∂μ + 2⁻¹ ^ m * 2
        ≤ ENNReal.ofReal A * ENNReal.ofReal (ε / (2 * A)) + ENNReal.ofReal (ε / 4) * 2 := by
          gcongr
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_mul hA0.le, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          field_simp
          ring
  · obtain ⟨Cg, hCg⟩ := hgu.2.2
    refine ⟨Cg + 2, fun i => ?_⟩
    have e := eLp_eq μ C (g i) univ MeasurableSet.univ
    simp only [Set.indicator_univ, Measure.restrict_univ] at e
    rw [e]
    have hb := int_bound μ g hgm C C0 hC hCC hC0 0 i univ
    simp only [Measure.restrict_univ, CharP.cast_eq_zero, zero_mul, add_zero, ENNReal.ofReal_one,
      one_mul, pow_zero] at hb
    refine hb.trans ?_
    have hg1 := hCg i
    rw [eLpNorm_one_eq_lintegral_enorm] at hg1
    rw [ENNReal.coe_add]
    gcongr
    simp

end OMA.X_mo_307803

open OMA.X_mo_307803

theorem OMA.solution : type_of% @OMA.S_mo_307803.main := by
  intro Ω ι _ μ f hf
  set g : ι → Ω → ℝ := fun i => (hf.1 i).mk (f i) with hg
  have hgm : ∀ i, StronglyMeasurable (g i) := fun i => (hf.1 i).stronglyMeasurable_mk
  have hfg : ∀ i, f i =ᵐ[μ] g i := fun i => (hf.1 i).ae_eq_mk
  have hgu : UniformIntegrable g 1 μ := hf.ae_eq hfg
  obtain ⟨C, hC, hUI⟩ := main_sm μ g hgm hgu
  refine ⟨Phi C, Phi_nonneg C, Phi_strictMono C hC, Phi_convex C hC, Phi_c1 C hC,
    Phi_superlinear C hC, ?_⟩
  refine hUI.ae_eq fun i => ?_
  filter_upwards [hfg i] with x hx
  rw [hx]
