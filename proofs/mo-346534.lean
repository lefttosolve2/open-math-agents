import OMAStatements.S_mo_346534
import Mathlib

namespace OMA.MO346534
open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable def xs (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

def Xs : Set ℝ := insert 0 (Set.range xs)

abbrev X : Type := ↥Xs

noncomputable def z : X := ⟨0, Set.mem_insert _ _⟩

noncomputable def pt (n : ℕ) : X :=
  ⟨xs n, Set.mem_insert_of_mem _ (Set.mem_range_self n)⟩

lemma xs_pos (n : ℕ) : 0 < xs n := by unfold xs; positivity

lemma xs_le_one (n : ℕ) : xs n ≤ 1 := by
  unfold xs; exact pow_le_one₀ (by norm_num) (by norm_num)

lemma xs_succ (n : ℕ) : xs (n + 1) = xs n / 2 := by unfold xs; rw [pow_succ]; ring

lemma xs_anti {n m : ℕ} (h : n < m) : xs m ≤ xs n / 2 := by
  rw [← xs_succ]
  unfold xs
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h

lemma xs_inj : Function.Injective xs := by
  intro a b h
  rcases lt_trichotomy a b with hab | hab | hab
  · linarith [xs_anti hab, xs_pos a]
  · exact hab
  · linarith [xs_anti hab, xs_pos b]

lemma pt_inj : Function.Injective pt := fun a b h => xs_inj (congrArg Subtype.val h)

lemma pt_ne_z (n : ℕ) : pt n ≠ z := fun h => (xs_pos n).ne' (congrArg Subtype.val h)

lemma X_cases (p : X) : p = z ∨ ∃ n, p = pt n := by
  obtain ⟨v, hv⟩ := p
  rcases hv with h | ⟨n, hn⟩
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr ⟨n, Subtype.ext hn.symm⟩

lemma tendsto_xs : Tendsto xs atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

instance : CompactSpace X := isCompact_iff_compactSpace.mp tendsto_xs.isCompact_insert_range

lemma tendsto_pt : Tendsto pt atTop (𝓝 z) := by
  rw [tendsto_subtype_rng]
  exact tendsto_xs

noncomputable def μ : Measure X :=
  Measure.sum (fun n => (2⁻¹ : ℝ≥0∞) ^ n • Measure.dirac (pt n)) + Measure.dirac z

lemma μ_pt (k : ℕ) : μ {pt k} = (2⁻¹ : ℝ≥0∞) ^ k := by
  have hm : MeasurableSet ({pt k} : Set X) := measurableSet_singleton _
  rw [μ, Measure.add_apply, Measure.sum_apply _ hm, tsum_eq_single k]
  · simp [Measure.dirac_apply' _ hm, pt_ne_z]
  · intro n hn
    simp [Measure.dirac_apply' _ hm, pt_inj.ne hn]

lemma μ_z : μ {z} = 1 := by
  have hm : MeasurableSet ({z} : Set X) := measurableSet_singleton _
  rw [μ, Measure.add_apply, Measure.sum_apply _ hm]
  simp [Measure.dirac_apply' _ hm, pt_ne_z]

instance : IsFiniteMeasure μ := by
  refine ⟨?_⟩
  rw [μ, Measure.add_apply, Measure.sum_apply _ MeasurableSet.univ]
  simp [ENNReal.tsum_geometric]

lemma μ_singleton_ne_zero (p : X) : μ {p} ≠ 0 := by
  rcases X_cases p with rfl | ⟨n, rfl⟩
  · rw [μ_z]; exact one_ne_zero
  · rw [μ_pt]; exact pow_ne_zero _ (by simp)

instance : μ.IsOpenPosMeasure := by
  refine ⟨fun U _ hne => ?_⟩
  obtain ⟨p, hp⟩ := hne
  exact fun h => μ_singleton_ne_zero p (measure_mono_null (Set.singleton_subset_iff.mpr hp) h)

lemma ae_all {P : X → Prop} (h : ∀ᵐ p ∂μ, P p) (p : X) : P p := by
  by_contra hp
  exact μ_singleton_ne_zero p
    (measure_mono_null (Set.singleton_subset_iff.mpr hp) (ae_iff.mp h))

lemma μ_real_pt (k : ℕ) : μ.real {pt k} = xs k := by
  simp [Measure.real, μ_pt, xs]

lemma μ_real_z : μ.real {z} = 1 := by
  simp [Measure.real, μ_z]

lemma val_nonneg (p : X) : 0 ≤ (p : ℝ) := by
  rcases X_cases p with rfl | ⟨n, rfl⟩
  · exact le_rfl
  · exact (xs_pos n).le

lemma val_bound (p : X) : ‖(p : ℝ)‖ ≤ 1 := by
  rcases X_cases p with rfl | ⟨n, rfl⟩
  · simp [z]
  · show |xs n| ≤ 1
    rw [abs_of_pos (xs_pos n)]; exact xs_le_one n

lemma memLp_val : MemLp (fun p : X => (p : ℝ)) ∞ μ :=
  memLp_top_of_bound continuous_subtype_val.aestronglyMeasurable 1 (ae_of_all _ val_bound)

noncomputable def mTop : Lp ℝ ∞ μ := memLp_val.toLp

noncomputable def S : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL μ ∞ 2 2 mTop

lemma S_apply (f : Lp ℝ 2 μ) (p : X) : S f p = (p : ℝ) * f p := by
  have h1 := ae_all ((ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) mTop f) p
  have h2 := ae_all memLp_val.coeFn_toLp p
  rw [S, ContinuousLinearMap.holderL_apply_apply, h1]
  simp only [ContinuousLinearMap.mul_apply']
  rw [mTop, h2]

lemma pt_val (n : ℕ) : ((pt n : X) : ℝ) = xs n := rfl

lemma z_val : ((z : X) : ℝ) = 0 := rfl

lemma add_apply' (f g : Lp ℝ 2 μ) (p : X) : (f + g) p = f p + g p :=
  ae_all (Lp.coeFn_add f g) p

lemma sub_apply' (f g : Lp ℝ 2 μ) (p : X) : (f - g) p = f p - g p :=
  ae_all (Lp.coeFn_sub f g) p

lemma smul_apply' (c : ℝ) (f : Lp ℝ 2 μ) (p : X) : (c • f) p = c * f p :=
  ae_all (Lp.coeFn_smul c f) p

lemma zero_apply' (p : X) : (0 : Lp ℝ 2 μ) p = 0 :=
  ae_all (Lp.coeFn_zero ℝ 2 μ) p

lemma integral_single (g : X → ℝ) (a : X) (h : ∀ p, p ≠ a → g p = 0) :
    ∫ p, g p ∂μ = μ.real {a} * g a := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := {a}) (fun p hp => h p hp),
    integral_singleton, smul_eq_mul]

lemma S_symm (f g : Lp ℝ 2 μ) : inner ℝ (S f) g = inner ℝ f (S g) := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [S_apply, RCLike.inner_apply, conj_trivial]
  ring

lemma S_pos : S.IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff]
  refine ⟨S_symm, fun f => ?_⟩
  rw [L2.inner_def]
  refine integral_nonneg fun p => ?_
  simp only [S_apply, RCLike.inner_apply, conj_trivial]
  have e : f p * ((p : ℝ) * f p) = (p : ℝ) * (f p) ^ 2 := by ring
  rw [e]
  exact mul_nonneg (val_nonneg p) (sq_nonneg _)

noncomputable def T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := S ∘L S

lemma T_apply (f : Lp ℝ 2 μ) (p : X) : T f p = (p : ℝ) * ((p : ℝ) * f p) := by
  rw [T, ContinuousLinearMap.comp_apply, S_apply, S_apply]

lemma T_pos : T.IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff]
  refine ⟨fun f g => ?_, fun f => ?_⟩
  · show inner ℝ (S (S f)) g = inner ℝ f (S (S g))
    rw [S_symm, S_symm]
  · show 0 ≤ inner ℝ (S (S f)) f
    rw [S_symm]
    exact real_inner_self_nonneg

/-- the continuous kernel of `T` -/
noncomputable def Kf (a b : ℝ) : ℝ := max 0 (min a b - 2 * |a - b|)

lemma Kf_cont : Continuous (fun p : X × X => Kf p.1 p.2) := by
  unfold Kf
  fun_prop

lemma Kf_diag (p : X) : Kf p p = p := by
  simp [Kf, val_nonneg p]

lemma Kf_aux {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : b ≤ a / 2) :
    Kf a b = 0 ∧ Kf b a = 0 := by
  have h1 : min a b ≤ b := min_le_right _ _
  have h2 : min b a ≤ b := min_le_left _ _
  have h3 : a - b ≤ |a - b| := le_abs_self _
  have h4 : a - b ≤ |b - a| := by rw [abs_sub_comm]; exact le_abs_self _
  constructor
  · exact max_eq_left (by linarith)
  · exact max_eq_left (by linarith)

lemma Kf_off (p q : X) (h : p ≠ q) : Kf p q = 0 := by
  rcases X_cases p with rfl | ⟨n, rfl⟩ <;> rcases X_cases q with rfl | ⟨m, rfl⟩
  · exact absurd rfl h
  · exact (Kf_aux (xs_pos m).le le_rfl (by linarith [xs_pos m])).2
  · exact (Kf_aux (xs_pos n).le le_rfl (by linarith [xs_pos n])).1
  · rcases lt_trichotomy n m with hnm | hnm | hnm
    · exact (Kf_aux (xs_pos n).le (xs_pos m).le (xs_anti hnm)).1
    · exact absurd (by rw [hnm]) h
    · exact (Kf_aux (xs_pos m).le (xs_pos n).le (xs_anti hnm)).2

lemma T_kernel (f : Lp ℝ 2 μ) :
    (T f : X → ℝ) =ᵐ[μ] fun x => ∫ y, Kf x y * f y ∂μ := by
  refine ae_of_all _ fun p => ?_
  show T f p = ∫ y, Kf p y * f y ∂μ
  rw [integral_single _ p (fun q hq => by rw [Kf_off p q (Ne.symm hq), zero_mul]), Kf_diag, T_apply]
  rcases X_cases p with rfl | ⟨n, rfl⟩
  · simp [z_val]
  · rw [μ_real_pt, pt_val]

/-- indicator of the atom `pt n` -/
noncomputable def e (n : ℕ) : Lp ℝ 2 μ :=
  indicatorConstLp 2 (measurableSet_singleton (pt n)) (measure_ne_top μ _) (1 : ℝ)

lemma e_apply (n : ℕ) (p : X) : e n p = if p = pt n then 1 else 0 := by
  have h := ae_all (indicatorConstLp_coeFn (p := 2) (hs := measurableSet_singleton (pt n))
    (hμs := measure_ne_top μ _) (c := (1 : ℝ))) p
  rw [e, h]
  simp [Set.indicator]

lemma inner_e (n : ℕ) (f : Lp ℝ 2 μ) : inner ℝ (e n) f = xs n * f (pt n) := by
  rw [L2.inner_def, integral_single _ (pt n) (fun p hp => by simp [e_apply, hp]), μ_real_pt]
  simp [e_apply]

noncomputable def R (n : ℕ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := (innerSL ℝ (e n)).smulRight (e n)

lemma R_apply (n : ℕ) (f : Lp ℝ 2 μ) (p : X) :
    R n f p = xs n * f (pt n) * (if p = pt n then 1 else 0) := by
  rw [R, ContinuousLinearMap.smulRight_apply, smul_apply', innerSL_apply_apply, inner_e, e_apply]

lemma R_compact (n : ℕ) : IsCompactOperator (R n) := by
  have h1 : IsCompactOperator (_root_.id : ℝ → ℝ) :=
    (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℝ)).mpr inferInstance
  have h2 := (h1.comp_clm (innerSL ℝ (e n))).clm_comp
    (ContinuousLinearMap.toSpanSingleton ℝ (e n))
  have h3 : (R n : Lp ℝ 2 μ → Lp ℝ 2 μ) =
      (ContinuousLinearMap.toSpanSingleton ℝ (e n)) ∘ (_root_.id ∘ (innerSL ℝ (e n))) := by
    funext f
    simp [R]
  rw [h3]
  exact h2

noncomputable def TN : ℕ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
  | 0 => 0
  | (N + 1) => TN N + xs N • R N

lemma TN_compact (N : ℕ) : IsCompactOperator (TN N) := by
  induction N with
  | zero => exact isCompactOperator_zero
  | succ N ih =>
    have := ih.add ((R_compact N).smul (xs N))
    simpa [TN] using this

lemma TN_z (N : ℕ) (f : Lp ℝ 2 μ) : TN N f z = 0 := by
  induction N with
  | zero =>
    have h0 : TN 0 f = 0 := by simp [TN]
    rw [h0]
    exact zero_apply' z
  | succ N ih =>
    simp only [TN, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
    rw [add_apply', smul_apply', R_apply, ih, if_neg (pt_ne_z N).symm]
    ring

lemma TN_pt (N : ℕ) (f : Lp ℝ 2 μ) (k : ℕ) :
    TN N f (pt k) = if k < N then xs k * (xs k * f (pt k)) else 0 := by
  induction N with
  | zero =>
    have h0 : TN 0 f = 0 := by simp [TN]
    rw [h0, if_neg (Nat.not_lt_zero k)]
    exact zero_apply' (pt k)
  | succ N ih =>
    simp only [TN, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
    rw [add_apply', smul_apply', R_apply, ih]
    rcases lt_trichotomy k N with h | h | h
    · rw [if_pos h, if_neg (fun hh => h.ne (pt_inj hh)), if_pos (by omega)]
      ring
    · subst h
      rw [if_neg (lt_irrefl _), if_pos rfl, if_pos (by omega)]
      ring
    · rw [if_neg (by omega), if_neg (fun hh => h.ne' (pt_inj hh)), if_neg (by omega)]
      ring

lemma xs_mono {N k : ℕ} (h : N ≤ k) : xs k ≤ xs N := by
  unfold xs
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h

lemma T_sub_TN_bound (N : ℕ) : ‖TN N - T‖ ≤ xs N ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _) fun f => ?_
  refine Lp.norm_le_mul_norm_of_ae_le_mul (ae_of_all _ fun p => ?_)
  rw [ContinuousLinearMap.sub_apply, sub_apply', T_apply, Real.norm_eq_abs, Real.norm_eq_abs]
  rcases X_cases p with rfl | ⟨k, rfl⟩
  · rw [TN_z, z_val]
    simp only [zero_mul, sub_zero, abs_zero]
    positivity
  · rw [TN_pt, pt_val]
    by_cases hk : k < N
    · rw [if_pos hk, sub_self, abs_zero]
      positivity
    · rw [if_neg hk, zero_sub, abs_neg, ← mul_assoc, abs_mul]
      have h1 : xs k ≤ xs N := xs_mono (by omega)
      have h2 := xs_pos k
      have h3 : |xs k * xs k| ≤ xs N ^ 2 := by
        rw [abs_of_pos (by positivity)]
        nlinarith
      exact mul_le_mul_of_nonneg_right h3 (abs_nonneg _)

lemma T_compact : IsCompactOperator T := by
  have ht : Tendsto TN atTop (𝓝 T) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun N => xs N ^ 2) atTop (𝓝 0) := by
      simpa using tendsto_xs.pow 2
    exact squeeze_zero (fun N => norm_nonneg _) T_sub_TN_bound h0
  exact isCompactOperator_of_tendsto ht (Eventually.of_forall TN_compact)

lemma no_kernel (K' : X → X → ℝ) (hc : Continuous (fun p : X × X => K' p.1 p.2))
    (hK : ∀ f : Lp ℝ 2 μ, (S f : X → ℝ) =ᵐ[μ] fun x => ∫ y, K' x y * f y ∂μ) : False := by
  have key : ∀ (n : ℕ) (p : X), (p : ℝ) * (if p = pt n then 1 else 0) = xs n * K' p (pt n) := by
    intro n p
    have h := ae_all (hK (e n)) p
    simp only at h
    rw [S_apply, e_apply, integral_single _ (pt n) (fun q hq => by simp [e_apply, hq]),
      μ_real_pt] at h
    simpa [e_apply] using h
  have h1 : ∀ n, K' (pt n) (pt n) = 1 := by
    intro n
    have h := key n (pt n)
    rw [if_pos rfl, pt_val, mul_one] at h
    have hx := xs_pos n
    field_simp at h
    linarith
  have h0 : ∀ n, K' (pt (n + 1)) (pt n) = 0 := by
    intro n
    have h := key n (pt (n + 1))
    rw [if_neg (fun hh => by have := pt_inj hh; omega), mul_zero] at h
    have hx := xs_pos n
    rcases mul_eq_zero.mp h.symm with h' | h'
    · linarith
    · exact h'
  have t1 : Tendsto (fun n => K' (pt n) (pt n)) atTop (𝓝 (K' z z)) :=
    (hc.tendsto (z, z)).comp (tendsto_pt.prodMk_nhds tendsto_pt)
  have t0 : Tendsto (fun n => K' (pt (n + 1)) (pt n)) atTop (𝓝 (K' z z)) :=
    (hc.tendsto (z, z)).comp
      ((tendsto_pt.comp (tendsto_add_atTop_nat 1)).prodMk_nhds tendsto_pt)
  simp only [h1] at t1
  simp only [h0] at t0
  have e1 := tendsto_nhds_unique t1 tendsto_const_nhds
  have e0 := tendsto_nhds_unique t0 tendsto_const_nhds
  linarith

end OMA.MO346534

open OMA.MO346534 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_346534.main) := by
  intro h
  obtain ⟨K', hc, hK⟩ := h X μ T (fun a b : X => Kf a b) T_pos T_compact Kf_cont T_kernel S S_pos rfl
  exact no_kernel K' hc hK
