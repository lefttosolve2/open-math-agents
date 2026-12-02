import OMAStatements.S_mo_478387
import Mathlib

namespace OMA.MO478387

open MeasureTheory Set Filter Topology

noncomputable section

/-- Lebesgue measure on the unit interval. -/
abbrev lam : Measure ℝ := volume.restrict (Ioc (0:ℝ) 1)

/-- A dense sequence in `L¹`. -/
def dseq : ℕ → Lp ℝ 1 lam :=
  haveI : Fact ((1 : ENNReal) ≠ ⊤) := ⟨ENNReal.one_ne_top⟩
  TopologicalSpace.denseSeq (Lp ℝ 1 lam)

lemma dseq_dense : DenseRange dseq :=
  haveI : Fact ((1 : ENNReal) ≠ ⊤) := ⟨ENNReal.one_ne_top⟩
  TopologicalSpace.denseRange_denseSeq (Lp ℝ 1 lam)

/-- The dense sequence, rescaled into the unit ball and shifted by one index. -/
def fL (m : ℕ) : Lp ℝ 1 lam := (‖dseq (m - 1)‖ + 1)⁻¹ • dseq (m - 1)

lemma fL_norm_le (m : ℕ) : ‖fL m‖ ≤ 1 := by
  have h0 := norm_nonneg (dseq (m - 1))
  rw [fL, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity),
    inv_mul_le_iff₀ (by positivity)]
  linarith

/-- The index of the piece containing `y`. -/
def idx (y : ℝ) : ℕ := ⌊1 / y⌋₊

lemma measurable_idx : Measurable idx :=
  Nat.measurable_floor.comp (measurable_const.div measurable_id)

/-- The kernel. -/
def ker (p : ℝ × ℝ) : ℝ := fL (idx p.2) p.1

lemma measurable_fLn (n : ℕ) : Measurable (fun x : ℝ => (fL n : ℝ → ℝ) x) :=
  (Lp.stronglyMeasurable (fL n)).measurable

lemma measurable_aux : Measurable (fun q : ℝ × ℕ => (fL q.2 : ℝ → ℝ) q.1) :=
  measurable_from_prod_countable_left measurable_fLn

lemma measurable_aux2 : Measurable (fun p : ℝ × ℝ => (p.1, idx p.2)) :=
  measurable_fst.prodMk (measurable_idx.comp measurable_snd)

lemma measurable_ker : Measurable ker := by
  have h := measurable_aux.comp measurable_aux2
  exact h

lemma normint (φ : ℝ → ℝ) :
    (fun y => ∫ x, ‖φ y * ker (x, y)‖ ∂lam) = fun y => ‖φ y‖ * ‖fL (idx y)‖ := by
  funext y
  simp only [norm_mul, ker]
  rw [integral_const_mul, ← L1.norm_eq_integral_norm]

lemma integrable_normint {φ : ℝ → ℝ} (hm : Measurable φ) (hφ : Integrable φ lam) :
    Integrable (fun y => ‖φ y‖ * ‖fL (idx y)‖) lam := by
  refine Integrable.mono' hφ.norm ?_ ?_
  · have : Measurable (fun y => ‖fL (idx y)‖) :=
      (Measurable.of_discrete (f := fun n : ℕ => ‖fL n‖)).comp measurable_idx
    exact (hm.norm.mul this).aestronglyMeasurable
  · filter_upwards with y
    rw [norm_mul, norm_norm, norm_norm]
    nlinarith [norm_nonneg (φ y), fL_norm_le (idx y), norm_nonneg (fL (idx y))]

lemma integrable_G {φ : ℝ → ℝ} (hm : Measurable φ) (hφ : Integrable φ lam) :
    Integrable (fun p : ℝ × ℝ => φ p.2 * ker p) (lam.prod lam) := by
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => φ p.2 * ker p) (lam.prod lam) :=
    ((hm.comp measurable_snd).mul measurable_ker).aestronglyMeasurable
  rw [integrable_prod_iff' hmeas]
  constructor
  · filter_upwards with y
    exact (L1.integrable_coeFn (fL (idx y))).const_mul (φ y)
  · rw [normint φ]
    exact integrable_normint hm hφ

lemma integrable_Gg (g : Lp ℝ 1 lam) :
    Integrable (fun p : ℝ × ℝ => g p.2 * ker p) (lam.prod lam) :=
  integrable_G (Lp.stronglyMeasurable g).measurable (L1.integrable_coeFn g)

/-- The operator, as a function. -/
def Tfun (g : Lp ℝ 1 lam) : Lp ℝ 1 lam :=
  (integrable_Gg g).integral_prod_left.toL1 _

lemma Tfun_ae (g : Lp ℝ 1 lam) :
    (Tfun g : ℝ → ℝ) =ᵐ[lam] fun x => ∫ y, g y * ker (x, y) ∂lam :=
  Integrable.coeFn_toL1 _

lemma Tfun_add (g1 g2 : Lp ℝ 1 lam) : Tfun (g1 + g2) = Tfun g1 + Tfun g2 := by
  apply Lp.ext
  filter_upwards [Tfun_ae (g1 + g2), Tfun_ae g1, Tfun_ae g2, Lp.coeFn_add (Tfun g1) (Tfun g2),
    (integrable_Gg g1).prod_right_ae, (integrable_Gg g2).prod_right_ae] with x e e1 e2 e4 i1 i2
  rw [e4, Pi.add_apply, e, e1, e2, ← integral_add i1 i2]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add g1 g2] with y hy
  rw [hy, Pi.add_apply, add_mul]

lemma Tfun_smul (c : ℝ) (g : Lp ℝ 1 lam) : Tfun (c • g) = c • Tfun g := by
  apply Lp.ext
  filter_upwards [Tfun_ae (c • g), Tfun_ae g, Lp.coeFn_smul c (Tfun g)] with x e e1 e4
  rw [e4, Pi.smul_apply, e, e1, smul_eq_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul c g] with y hy
  rw [hy, Pi.smul_apply, smul_eq_mul, mul_assoc]

lemma Tfun_norm_le (g : Lp ℝ 1 lam) : ‖Tfun g‖ ≤ ‖g‖ := by
  have hG := integrable_Gg g
  have hm := (Lp.stronglyMeasurable g).measurable
  have hi := L1.integrable_coeFn g
  have hn := normint (g : ℝ → ℝ)
  rw [L1.norm_eq_integral_norm, L1.norm_eq_integral_norm]
  calc ∫ x, ‖Tfun g x‖ ∂lam = ∫ x, ‖∫ y, g y * ker (x, y) ∂lam‖ ∂lam := by
        apply integral_congr_ae
        filter_upwards [Tfun_ae g] with x hx
        rw [hx]
    _ ≤ ∫ x, ∫ y, ‖g y * ker (x, y)‖ ∂lam ∂lam := by
        apply integral_mono_ae hG.integral_prod_left.norm hG.integral_norm_prod_left
        filter_upwards with x
        exact norm_integral_le_integral_norm _
    _ = ∫ y, ∫ x, ‖g y * ker (x, y)‖ ∂lam ∂lam := integral_integral_swap hG.norm
    _ = ∫ y, ‖g y‖ * ‖fL (idx y)‖ ∂lam := by rw [hn]
    _ ≤ ∫ y, ‖g y‖ ∂lam := by
        apply integral_mono_ae (integrable_normint hm hi) hi.norm
        filter_upwards with y
        nlinarith [norm_nonneg (g y), fL_norm_le (idx y), norm_nonneg (fL (idx y))]

/-- The operator. -/
def T : Lp ℝ 1 lam →L[ℝ] Lp ℝ 1 lam :=
  LinearMap.mkContinuous
    { toFun := Tfun, map_add' := Tfun_add, map_smul' := fun c g => Tfun_smul c g } 1
    (fun g => by simpa using Tfun_norm_le g)

lemma T_apply (g : Lp ℝ 1 lam) : T g = Tfun g := rfl

/-- The pieces of the unit interval. -/
def A (n : ℕ) : Set ℝ := Ioc (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1))

lemma measurableSet_A (n : ℕ) : MeasurableSet (A n) := measurableSet_Ioc

lemma idx_eq {n : ℕ} {y : ℝ} (hy : y ∈ A n) : idx y = n + 1 := by
  obtain ⟨h1, h2⟩ := hy
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hy0 : 0 < y := lt_trans (by positivity) h1
  rw [div_lt_iff₀ hn2] at h1
  rw [le_div_iff₀ hn1] at h2
  rw [idx, Nat.floor_eq_iff (by positivity)]
  constructor
  · rw [le_div_iff₀ hy0]; push_cast; linarith
  · rw [div_lt_iff₀ hy0]; push_cast; linarith

lemma A_subset (n : ℕ) : A n ⊆ Ioc (0 : ℝ) 1 := by
  rintro y ⟨h1, h2⟩
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  refine ⟨lt_trans (by positivity) h1, h2.trans ?_⟩
  rw [div_le_iff₀ hn1]; linarith

lemma lam_A_pos (n : ℕ) : 0 < lam.real (A n) := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  rw [measureReal_def, Measure.restrict_apply (measurableSet_A n),
    inter_eq_left.mpr (A_subset n), A, Real.volume_Ioc, ENNReal.toReal_ofReal]
  · rw [sub_pos]; exact one_div_lt_one_div_of_lt hn1 (by linarith)
  · rw [sub_nonneg]; exact one_div_le_one_div_of_le hn1 (by linarith)

/-- The indicator function of a piece. -/
def ind (n : ℕ) : Lp ℝ 1 lam :=
  indicatorConstLp 1 (measurableSet_A n) (measure_ne_top lam (A n)) (1 : ℝ)

lemma ind_ae (n : ℕ) : (ind n : ℝ → ℝ) =ᵐ[lam] (A n).indicator fun _ => (1 : ℝ) :=
  indicatorConstLp_coeFn

lemma norm_ind (n : ℕ) : ‖ind n‖ = lam.real (A n) := by
  exact (norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top).trans (by simp)

lemma T_ind (n : ℕ) : T (ind n) = lam.real (A n) • fL (n + 1) := by
  apply Lp.ext
  filter_upwards [Tfun_ae (ind n), Lp.coeFn_smul (lam.real (A n)) (fL (n + 1))] with x hx hs
  rw [hs, Pi.smul_apply, T_apply, hx]
  have h : ∀ᵐ y ∂lam, ind n y * ker (x, y)
      = (A n).indicator (fun _ => (fL (n + 1) : ℝ → ℝ) x) y := by
    filter_upwards [ind_ae n] with y hy
    rw [hy]
    by_cases hyA : y ∈ A n
    · simp [hyA, ker, idx_eq hyA]
    · simp [hyA]
  rw [integral_congr_ae h, integral_indicator (measurableSet_A n), setIntegral_const]

lemma fL_succ (n : ℕ) : fL (n + 1) = (‖dseq n‖ + 1)⁻¹ • dseq n := by
  simp [fL]

lemma approx (h : Lp ℝ 1 lam) :
    ∃ g : Lp ℝ 1 lam, ‖T g - h‖ ≤ 1 / 2 * ‖h‖ ∧ ‖g‖ ≤ 5 / 2 * ‖h‖ := by
  by_cases h0 : h = 0
  · exact ⟨0, by simp [h0], by simp [h0]⟩
  have hpos : 0 < ‖h‖ := norm_pos_iff.mpr h0
  obtain ⟨n, hn⟩ := dseq_dense.exists_dist_lt (‖h‖⁻¹ • h) (by norm_num : (0 : ℝ) < 1 / 2)
  rw [dist_eq_norm] at hn
  have ha : 0 < lam.real (A n) := lam_A_pos n
  have hd : 0 ≤ ‖dseq n‖ := norm_nonneg _
  have hh' : ‖‖h‖⁻¹ • h‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
  have hdn : ‖dseq n‖ ≤ 3 / 2 := by
    have := norm_sub_norm_le (dseq n) (‖h‖⁻¹ • h)
    rw [norm_sub_rev] at hn
    linarith
  refine ⟨(‖h‖ * (‖dseq n‖ + 1) * (lam.real (A n))⁻¹) • ind n, ?_, ?_⟩
  · rw [map_smul, T_ind, fL_succ, smul_smul, smul_smul]
    have e1 : ‖h‖ * (‖dseq n‖ + 1) * (lam.real (A n))⁻¹ * lam.real (A n) * (‖dseq n‖ + 1)⁻¹
        = ‖h‖ := by
      field_simp
    have e2 : ‖h‖ • dseq n - h = ‖h‖ • (dseq n - ‖h‖⁻¹ • h) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    rw [e1, e2, norm_smul, norm_norm, mul_comm, norm_sub_rev]
    gcongr
  · rw [norm_smul, norm_ind, Real.norm_of_nonneg (by positivity)]
    have e3 : ‖h‖ * (‖dseq n‖ + 1) * (lam.real (A n))⁻¹ * lam.real (A n)
        = ‖h‖ * (‖dseq n‖ + 1) := by
      field_simp
    rw [e3]
    nlinarith

lemma T_surj : Function.Surjective T := by
  choose g hg using approx
  let h : Lp ℝ 1 lam → Lp ℝ 1 lam := fun y => y - T (g y)
  have hle : ∀ y, ‖h y‖ ≤ 1 / 2 * ‖y‖ := by
    intro y
    have := (hg y).1
    rwa [norm_sub_rev] at this
  intro y
  have hnle : ∀ n : ℕ, ‖h^[n] y‖ ≤ (1 / 2) ^ n * ‖y‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n IH =>
      rw [Function.iterate_succ']
      apply le_trans (hle _) _
      rw [pow_succ', mul_assoc]
      gcongr
  let u : ℕ → Lp ℝ 1 lam := fun n => g (h^[n] y)
  have ule : ∀ n, ‖u n‖ ≤ (1 / 2) ^ n * (5 / 2 * ‖y‖) := fun n ↦ by
    apply le_trans (hg _).2
    calc
      5 / 2 * ‖h^[n] y‖ ≤ 5 / 2 * ((1 / 2) ^ n * ‖y‖) := by gcongr; exact hnle n
      _ = (1 / 2) ^ n * (5 / 2 * ‖y‖) := by ring
  have sNu : Summable fun n => ‖u n‖ := by
    refine .of_nonneg_of_le (fun n => norm_nonneg _) ule ?_
    exact Summable.mul_right _ (summable_geometric_of_lt_one (by simp) (by norm_num))
  have su : Summable u := sNu.of_norm
  have fsumeq : ∀ n : ℕ, T (∑ i ∈ Finset.range n, u i) = y - h^[n] y := by
    intro n
    induction n with
    | zero => simp
    | succ n IH =>
      rw [Finset.sum_range_succ, T.map_add, IH, Function.iterate_succ_apply', sub_add]
  have ht : Tendsto (fun n => ∑ i ∈ Finset.range n, u i) atTop (𝓝 (∑' n, u n)) :=
    su.hasSum.tendsto_sum_nat
  have L₁ : Tendsto (fun n => T (∑ i ∈ Finset.range n, u i)) atTop (𝓝 (T (∑' n, u n))) :=
    (T.continuous.tendsto _).comp ht
  simp only [fsumeq] at L₁
  have L₂ : Tendsto (fun n => y - h^[n] y) atTop (𝓝 (y - 0)) := by
    refine tendsto_const_nhds.sub ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) hnle ?_
    rw [← zero_mul ‖y‖]
    refine (tendsto_pow_atTop_nhds_zero_of_lt_one ?_ ?_).mul tendsto_const_nhds <;> norm_num
  have feq : T (∑' n, u n) = y - 0 := tendsto_nhds_unique L₁ L₂
  rw [sub_zero] at feq
  exact ⟨_, feq⟩

lemma lam_ne_zero : lam ≠ 0 := by
  intro h
  have h1 : lam univ = 0 := by rw [h]; rfl
  rw [Measure.restrict_apply_univ, Real.volume_Ioc] at h1
  simp at h1

lemma atomless_lam : OMA.S_mo_478387.Atomless lam := by
  intro s hs hpos
  have hfin : lam s ≠ ⊤ := measure_ne_top _ _
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos hpos.ne' hfin)
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  by_contra hcon
  simp only [not_exists, not_and, not_lt] at hcon
  have key : ∀ i : ℕ, lam (s ∩ Ioc ((i : ℝ) / ((N : ℝ) + 1)) (((i : ℝ) + 1) / ((N : ℝ) + 1))) = 0 := by
    intro i
    by_contra hne
    have h1 := hcon _ (hs.inter measurableSet_Ioc) inter_subset_left (pos_iff_ne_zero.mpr hne)
    have h2 : lam (s ∩ Ioc ((i : ℝ) / ((N : ℝ) + 1)) (((i : ℝ) + 1) / ((N : ℝ) + 1)))
        ≤ ENNReal.ofReal (1 / ((N : ℝ) + 1)) := by
      calc lam (s ∩ Ioc ((i : ℝ) / ((N : ℝ) + 1)) (((i : ℝ) + 1) / ((N : ℝ) + 1)))
          ≤ lam (Ioc ((i : ℝ) / ((N : ℝ) + 1)) (((i : ℝ) + 1) / ((N : ℝ) + 1))) :=
            measure_mono inter_subset_right
        _ ≤ volume (Ioc ((i : ℝ) / ((N : ℝ) + 1)) (((i : ℝ) + 1) / ((N : ℝ) + 1))) :=
            Measure.restrict_apply_le _ _
        _ = ENNReal.ofReal (1 / ((N : ℝ) + 1)) := by
            rw [Real.volume_Ioc]; congr 1; ring
    have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h1.trans h2)
    rw [ENNReal.toReal_ofReal (by positivity)] at h3
    linarith
  have hcover : lam s ≤ lam (⋃ i : ℕ,
      s ∩ Ioc ((i : ℝ) / ((N : ℝ) + 1)) (((i : ℝ) + 1) / ((N : ℝ) + 1))) := by
    rw [Measure.restrict_apply hs,
      Measure.restrict_apply (MeasurableSet.iUnion fun i => hs.inter measurableSet_Ioc)]
    apply measure_mono
    rintro y ⟨hys, hy0, hy1⟩
    refine ⟨?_, hy0, hy1⟩
    rw [mem_iUnion]
    have hpos' : 0 < y * ((N : ℝ) + 1) := by positivity
    have hc1 : 0 < ⌈y * ((N : ℝ) + 1)⌉₊ := Nat.ceil_pos.mpr hpos'
    have hc2 := Nat.ceil_lt_add_one hpos'.le
    have hc3 := Nat.le_ceil (y * ((N : ℝ) + 1))
    have hcast : ((⌈y * ((N : ℝ) + 1)⌉₊ - 1 : ℕ) : ℝ) = (⌈y * ((N : ℝ) + 1)⌉₊ : ℝ) - 1 := by
      rw [Nat.cast_sub hc1]; simp
    refine ⟨⌈y * ((N : ℝ) + 1)⌉₊ - 1, hys, ?_, ?_⟩
    · rw [hcast, div_lt_iff₀ hN1]; linarith
    · rw [hcast, le_div_iff₀ hN1]; linarith
  have hz : lam s = 0 :=
    nonpos_iff_eq_zero.mp (hcover.trans (le_of_eq (measure_iUnion_null key)))
  exact hpos.ne' hz

lemma integrable_ker : Integrable ker (lam.prod lam) := by
  simpa using integrable_G (φ := fun _ => (1 : ℝ)) measurable_const (integrable_const _)

end

end OMA.MO478387

theorem OMA.solution : type_of% @OMA.S_mo_478387.main :=
  ⟨ℝ, ℝ, inferInstance, inferInstance, OMA.MO478387.lam, OMA.MO478387.lam, inferInstance,
    inferInstance, OMA.MO478387.ker, OMA.MO478387.lam_ne_zero, OMA.MO478387.lam_ne_zero,
    OMA.MO478387.atomless_lam, OMA.MO478387.atomless_lam, OMA.MO478387.integrable_ker,
    OMA.MO478387.T,
    fun g => ⟨(OMA.MO478387.integrable_Gg g).prod_right_ae, OMA.MO478387.Tfun_ae g⟩,
    OMA.MO478387.T_surj⟩
