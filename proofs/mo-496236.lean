import OMAStatements.S_mo_496236
import Mathlib

namespace OMA.MO496236

open Set Filter Topology ENNReal NNReal
open OMA.S_mo_496236

noncomputable section

/-- The cube map. -/
def Φ (x : ℝ) : ℝ := x ^ 3

lemma Φ_strictMono : StrictMono Φ := Odd.strictMono_pow (by decide)

lemma Φ_continuous : Continuous Φ := continuous_pow 3

lemma Φ_surj : Function.Surjective Φ := by
  apply Φ_continuous.surjective
  · exact tendsto_pow_atTop (by norm_num)
  · have h1 : Tendsto (fun x : ℝ => (-x) ^ 3) atBot atTop :=
      (tendsto_pow_atTop (by norm_num)).comp tendsto_neg_atBot_atTop
    have h2 : Tendsto (fun x : ℝ => -((-x) ^ 3)) atBot atBot :=
      tendsto_neg_atTop_atBot.comp h1
    refine h2.congr (fun x => ?_)
    simp only [Φ]
    ring

/-- The cube map as a homeomorphism. -/
def ΦH : ℝ ≃ₜ ℝ := (Φ_strictMono.orderIsoOfSurjective Φ Φ_surj).toHomeomorph

/-- The usual metric. -/
abbrev mE : MetricSpace ℝ := Real.metricSpace

/-- The metric `|x^3 - y^3|`. -/
abbrev mC : MetricSpace ℝ := MetricSpace.induced Φ Φ_strictMono.injective inferInstance

lemma clen_mE (γ : ℝ → ℝ) (a b : ℝ) : clen mE γ a b = eVariationOn γ (Icc a b) := rfl

lemma clen_mC (γ : ℝ → ℝ) (a b : ℝ) : clen mC γ a b = eVariationOn (Φ ∘ γ) (Icc a b) := rfl

lemma compat_mE : CompatComplete inferInstance mE :=
  ⟨rfl, (inferInstance : CompleteSpace ℝ)⟩

lemma compat_mC : CompatComplete inferInstance mC := by
  refine ⟨ΦH.induced_eq, ?_⟩
  have hi : @IsUniformInducing ℝ ℝ mC.toPseudoMetricSpace.toUniformSpace
      (PseudoMetricSpace.toUniformSpace : UniformSpace ℝ) Φ :=
    @IsUniformInducing.mk ℝ ℝ mC.toPseudoMetricSpace.toUniformSpace
      (PseudoMetricSpace.toUniformSpace : UniformSpace ℝ) Φ rfl
  refine (@completeSpace_iff_isComplete_range ℝ ℝ mC.toPseudoMetricSpace.toUniformSpace
      (PseudoMetricSpace.toUniformSpace : UniformSpace ℝ) Φ hi).mpr ?_
  rw [Φ_surj.range_eq]
  exact isComplete_univ

lemma evar_mono (f : ℝ → ℝ) (hf : Monotone f) :
    eVariationOn f (Icc 0 1) = ENNReal.ofReal (f 1 - f 0) := by
  have := (hf.monotoneOn univ).eVariationOn_eq (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))
  simpa using this

lemma evar_anti (f : ℝ → ℝ) (hf : Antitone f) :
    eVariationOn f (Icc 0 1) = ENNReal.ofReal (f 0 - f 1) := by
  have hrev : AntitoneOn (fun t : ℝ => 1 - t) (Icc (0 : ℝ) 1) := by
    intro x _ y _ hxy
    show 1 - y ≤ 1 - x
    linarith
  have h1 := eVariationOn.comp_eq_of_antitoneOn (fun t : ℝ => f (1 - t)) (fun t : ℝ => 1 - t) hrev
  have himg : (fun t : ℝ => 1 - t) '' Icc (0 : ℝ) 1 = Icc 0 1 := by simp
  rw [himg] at h1
  have h2 := evar_mono (fun t : ℝ => f (1 - t)) (fun x y hxy => hf (by linarith))
  have h3 : ((fun t : ℝ => f (1 - t)) ∘ fun t : ℝ => 1 - t) = f := by
    funext t
    simp
  rw [h3] at h1
  rw [h1, h2]
  simp

lemma seg (Ψ : ℝ → ℝ) (hΨ : Monotone Ψ) (x y : ℝ) :
    ∃ γ : ℝ → ℝ, Continuous γ ∧ γ 0 = x ∧ γ 1 = y ∧ eVariationOn γ (Icc 0 1) ≠ ⊤ ∧
      eVariationOn (Ψ ∘ γ) (Icc 0 1) ≤ ENNReal.ofReal |Ψ x - Ψ y| := by
  refine ⟨fun t => x + t * (y - x), by fun_prop, by simp, by simp, ?_, ?_⟩
  · rcases le_total x y with h | h
    · rw [evar_mono _ (fun s t hst => show x + s * (y - x) ≤ x + t * (y - x) by nlinarith)]
      exact ofReal_ne_top
    · rw [evar_anti _ (fun s t hst => show x + t * (y - x) ≤ x + s * (y - x) by nlinarith)]
      exact ofReal_ne_top
  · rcases le_total x y with h | h
    · rw [evar_mono (Ψ ∘ fun t => x + t * (y - x)) (fun s t hst =>
        hΨ (show x + s * (y - x) ≤ x + t * (y - x) by nlinarith))]
      apply ENNReal.ofReal_le_ofReal
      simp only [Function.comp_apply, one_mul, zero_mul, add_zero, add_sub_cancel]
      rw [abs_sub_comm]
      exact le_abs_self _
    · rw [evar_anti (Ψ ∘ fun t => x + t * (y - x)) (fun s t hst =>
        hΨ (show x + t * (y - x) ≤ x + s * (y - x) by nlinarith))]
      apply ENNReal.ofReal_le_ofReal
      simp only [Function.comp_apply, one_mul, zero_mul, add_zero, add_sub_cancel]
      exact le_abs_self _

lemma cont_var (f : ℝ → ℝ) (a b : ℝ) (hc : ContinuousOn f (Icc a b))
    (hbv : BoundedVariationOn f (Icc a b)) :
    ContinuousOn (fun t => eVariationOn f (Icc a t)) (Icc a b) := by
  intro x hx
  have hl := hbv.tendsto_eVariationOn_Icc_zero_left (x := x) ((hc x hx).mono inter_subset_left)
  have hr := hbv.tendsto_eVariationOn_Icc_zero_right x ((hc x hx).mono inter_subset_left)
  have hvx : eVariationOn f (Icc a x) ≠ ⊤ :=
    ne_top_of_le_ne_top hbv (eVariationOn.mono f (Icc_subset_Icc_right hx.2))
  have up : ∀ y ∈ Icc a b, eVariationOn f (Icc a y)
      ≤ eVariationOn f (Icc a x) + eVariationOn f (Icc a b ∩ Icc x y) := by
    intro y hy
    rcases le_total y x with h | h
    · exact (eVariationOn.mono f (Icc_subset_Icc_right h)).trans le_self_add
    · have h1 := eVariationOn.Icc_add_Icc f (s := univ) hx.1 h (mem_univ x)
      simp only [univ_inter] at h1
      rw [← h1, inter_eq_right.mpr (Icc_subset_Icc hx.1 hy.2)]
  have lo : ∀ y ∈ Icc a b, eVariationOn f (Icc a x)
      ≤ eVariationOn f (Icc a y) + eVariationOn f (Icc a b ∩ Icc y x) := by
    intro y hy
    rcases le_total x y with h | h
    · exact (eVariationOn.mono f (Icc_subset_Icc_right h)).trans le_self_add
    · have h1 := eVariationOn.Icc_add_Icc f (s := univ) hy.1 h (mem_univ y)
      simp only [univ_inter] at h1
      rw [← h1, inter_eq_right.mpr (Icc_subset_Icc hy.1 hx.2)]
  have h1 : Tendsto (fun y => eVariationOn f (Icc a x) + eVariationOn f (Icc a b ∩ Icc x y))
      (𝓝[Icc a b] x) (𝓝 (eVariationOn f (Icc a x))) := by
    simpa using tendsto_const_nhds.add hr
  have h2 : Tendsto (fun y => eVariationOn f (Icc a x) - eVariationOn f (Icc a b ∩ Icc y x))
      (𝓝[Icc a b] x) (𝓝 (eVariationOn f (Icc a x))) := by
    simpa using ENNReal.Tendsto.sub tendsto_const_nhds hl (Or.inl hvx)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h2 h1 ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact tsub_le_iff_right.mpr (lo y hy)
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact up y hy

lemma Φ_lip (R : ℝ) : LipschitzOnWith (Real.toNNReal (3 * R ^ 2)) Φ (Metric.closedBall 0 R) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le] at hx hy
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  have h1 : Φ x - Φ y = (x ^ 2 + x * y + y ^ 2) * (x - y) := by
    simp only [Φ]
    ring
  rw [h1, abs_mul]
  gcongr
  rw [abs_le]
  have e1 := mul_nonneg (sub_nonneg.2 hx.2) (sub_nonneg.2 hy.2)
  have e2 := mul_nonneg (sub_nonneg.2 hx.1) (sub_nonneg.2 hy.1)
  have e3 := mul_nonneg (sub_nonneg.2 hx.2) (sub_nonneg.2 hy.1)
  have e4 := mul_nonneg (sub_nonneg.2 hx.1) (sub_nonneg.2 hy.2)
  constructor <;> nlinarith [sq_nonneg (x + y), sq_nonneg x, sq_nonneg y]

lemma bv_comp {γ : ℝ → ℝ} {a b : ℝ} (h : Rect inferInstance mE γ a b) :
    BoundedVariationOn (Φ ∘ γ) (Icc a b) := by
  obtain ⟨_, hc, hv⟩ := h
  obtain ⟨R, hR⟩ := (isCompact_Icc.image_of_continuousOn hc).isBounded.subset_closedBall 0
  exact (Φ_lip R).comp_boundedVariationOn (mapsTo_iff_image_subset.mpr hR) hv

lemma lengthStructure : IsLengthStructure inferInstance mE (clen mC) where
  congr γ γ' a b h := by
    rw [clen_mC, clen_mC]
    exact eVariationOn.eq_of_eqOn (fun t ht => by simp [h ht])
  additive γ a b c _ hc := by
    rw [clen_mC, clen_mC, clen_mC]
    have := eVariationOn.Icc_add_Icc (Φ ∘ γ) (s := univ) hc.1 hc.2 (mem_univ c)
    simpa using this.symm
  cont γ a b h := by
    simp only [clen_mC]
    exact cont_var (Φ ∘ γ) a b (Φ_continuous.comp_continuousOn h.2.1) (bv_comp h)
  reparam γ a b φ a' b' _ hab' hφ hcase := by
    rw [clen_mC, clen_mC]
    rcases hcase with ⟨hm, ha, hb⟩ | ⟨hm, ha, hb⟩
    · have himg : φ '' Icc a' b' = Icc a b := by
        apply Subset.antisymm
        · rintro _ ⟨s, hs, rfl⟩
          exact ⟨ha ▸ hm.monotoneOn (left_mem_Icc.2 hab') hs hs.1,
            hb ▸ hm.monotoneOn hs (right_mem_Icc.2 hab') hs.2⟩
        · have := intermediate_value_Icc hab' hφ
          rwa [ha, hb] at this
      have := eVariationOn.comp_eq_of_monotoneOn (Φ ∘ γ) φ hm.monotoneOn
      rw [himg] at this
      exact this
    · have himg : φ '' Icc a' b' = Icc a b := by
        apply Subset.antisymm
        · rintro _ ⟨s, hs, rfl⟩
          exact ⟨hb ▸ hm.antitoneOn hs (right_mem_Icc.2 hab') hs.2,
            ha ▸ hm.antitoneOn (left_mem_Icc.2 hab') hs hs.1⟩
        · have := intermediate_value_Icc' hab' hφ
          rwa [ha, hb] at this
      have := eVariationOn.comp_eq_of_antitoneOn (Φ ∘ γ) φ hm.antitoneOn
      rw [himg] at this
      exact this
  nhds_sep x U hU := by
    obtain ⟨hC, _⟩ := compat_mC
    have hU' : U ∈ @nhds ℝ mC.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace x := by
      rw [hC]
      exact hU
    obtain ⟨ε, hε, hball⟩ := (@Metric.mem_nhds_iff ℝ mC.toPseudoMetricSpace x U).mp hU'
    refine ⟨ENNReal.ofReal ε, ENNReal.ofReal_pos.mpr hε, ?_⟩
    intro γ a b hR hx hy
    rw [clen_mC]
    have h1 := eVariationOn.edist_le (Φ ∘ γ) (left_mem_Icc.2 hR.1) (right_mem_Icc.2 hR.1)
    refine le_trans ?_ h1
    rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    by_contra hlt
    rw [not_le] at hlt
    apply hy
    apply hball
    show dist (Φ (γ b)) (Φ x) < ε
    rw [dist_comm, ← hx]
    exact hlt

lemma pathDist_eq (Ψ : ℝ → ℝ) (hΨ : Monotone Ψ) (x y : ℝ) :
    ENNReal.ofReal |Ψ x - Ψ y|
      = pathDist inferInstance mE (fun γ a b => eVariationOn (Ψ ∘ γ) (Icc a b)) x y := by
  apply le_antisymm
  · refine le_iInf fun γ => le_iInf fun a => le_iInf fun b => le_iInf fun h => ?_
    obtain ⟨hR, hx, hy⟩ := h
    have h1 := eVariationOn.edist_le (Ψ ∘ γ) (left_mem_Icc.2 hR.1) (right_mem_Icc.2 hR.1)
    rw [edist_dist, Real.dist_eq] at h1
    simpa [hx, hy] using h1
  · obtain ⟨γ, hc, h0, h1, hfin, hle⟩ := seg Ψ hΨ x y
    exact iInf_le_of_le γ (iInf_le_of_le 0 (iInf_le_of_le 1
      (iInf_le_of_le ⟨⟨zero_le_one, hc.continuousOn, hfin⟩, h0, h1⟩ hle)))

lemma intrinsic_mE : Intrinsic inferInstance mE := by
  intro x y
  exact pathDist_eq id monotone_id x y

lemma dist_mC_eq (x y : ℝ) :
    ENNReal.ofReal (@dist ℝ mC.toPseudoMetricSpace.toDist x y)
      = pathDist inferInstance mE (clen mC) x y :=
  pathDist_eq Φ Φ_strictMono.monotone x y

/-- An oscillating function near `0`. -/
def c0 (w : ℝ) : ℝ := w * Real.cos (Real.pi / w)

/-- The curve: it oscillates near `t = 1`. -/
def cur (t : ℝ) : ℝ := c0 (1 - t)

lemma c0_continuous : Continuous c0 := by
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hw : w = 0
  · subst hw
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun x hx => ?_⟩
    rw [Real.dist_eq, sub_zero] at hx
    simp only [c0, Real.dist_eq, zero_mul, sub_zero, abs_mul]
    calc |x| * |Real.cos (Real.pi / x)| ≤ |x| * 1 := by
          gcongr
          exact Real.abs_cos_le_one _
      _ < ε := by linarith
  · show ContinuousAt (fun w : ℝ => w * Real.cos (Real.pi / w)) w
    exact ContinuousAt.mul continuousAt_id (ContinuousAt.comp (g := Real.cos)
      Real.continuous_cos.continuousAt (ContinuousAt.div continuousAt_const continuousAt_id hw))

lemma h0_key {s t : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) (hs : s ≤ 1) :
    |Φ (c0 s) - Φ (c0 t)| ≤ (3 + 3 * Real.pi) * (s - t) := by
  have hpi := Real.pi_pos
  have hs0 : 0 ≤ s := ht.trans hts
  rcases ht.eq_or_lt with h0 | h0
  · subst h0
    have h00 : Φ (c0 0) = 0 := by simp [Φ, c0]
    have hA := Real.abs_cos_le_one (Real.pi / s)
    rw [h00, sub_zero]
    show |(s * Real.cos (Real.pi / s)) ^ 3| ≤ (3 + 3 * Real.pi) * (s - 0)
    rw [abs_pow, abs_mul, abs_of_nonneg hs0]
    have h1 : s * |Real.cos (Real.pi / s)| ≤ s := by
      nlinarith [abs_nonneg (Real.cos (Real.pi / s))]
    have h2 : 0 ≤ s * |Real.cos (Real.pi / s)| := by positivity
    calc (s * |Real.cos (Real.pi / s)|) ^ 3 ≤ s ^ 3 := by gcongr
      _ ≤ s := by nlinarith [mul_nonneg hs0 hs0, mul_nonneg hs0 (sub_nonneg.2 hs)]
      _ ≤ (3 + 3 * Real.pi) * (s - 0) := by nlinarith
  · have hs1 : 0 < s := lt_of_lt_of_le h0 hts
    have hA1 := Real.abs_cos_le_one (Real.pi / s)
    have hB1 := Real.abs_cos_le_one (Real.pi / t)
    have hAB0 := Real.abs_cos_sub_cos_le (Real.pi / s) (Real.pi / t)
    have e0 : Real.pi / s - Real.pi / t = -(Real.pi * (s - t) / (s * t)) := by
      field_simp
      ring
    rw [e0, abs_neg, abs_of_nonneg (div_nonneg (mul_nonneg hpi.le (sub_nonneg.2 hts))
      (mul_pos hs1 h0).le)] at hAB0
    show |(s * Real.cos (Real.pi / s)) ^ 3 - (t * Real.cos (Real.pi / t)) ^ 3|
      ≤ (3 + 3 * Real.pi) * (s - t)
    generalize Real.cos (Real.pi / s) = A at *
    generalize Real.cos (Real.pi / t) = B at *
    have hT : t ^ 3 * |A - B| ≤ Real.pi * (s - t) := by
      calc t ^ 3 * |A - B| ≤ t ^ 3 * (Real.pi * (s - t) / (s * t)) := by gcongr
        _ = Real.pi * (s - t) * (t ^ 2 / s) := by
            field_simp
        _ ≤ Real.pi * (s - t) * 1 := by
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg hpi.le (sub_nonneg.2 hts))
            rw [div_le_one hs1]
            nlinarith
        _ = Real.pi * (s - t) := mul_one _
    have e : (s * A) ^ 3 - (t * B) ^ 3
        = (s ^ 3 - t ^ 3) * A ^ 3 + t ^ 3 * ((A - B) * (A ^ 2 + A * B + B ^ 2)) := by
      ring
    have hA3 : |A ^ 3| ≤ 1 := by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) hA1
    have hQ : |A ^ 2 + A * B + B ^ 2| ≤ 3 := by
      rw [abs_le] at hA1 hB1 ⊢
      have e1 := mul_nonneg (sub_nonneg.2 hA1.2) (sub_nonneg.2 hB1.2)
      have e2 := mul_nonneg (sub_nonneg.2 hA1.1) (sub_nonneg.2 hB1.1)
      have e3 := mul_nonneg (sub_nonneg.2 hA1.2) (sub_nonneg.2 hB1.1)
      have e4 := mul_nonneg (sub_nonneg.2 hA1.1) (sub_nonneg.2 hB1.2)
      constructor <;> nlinarith [sq_nonneg (A + B), sq_nonneg A, sq_nonneg B]
    have hq1 : 0 ≤ s ^ 2 + s * t + t ^ 2 := by positivity
    have hq2 : 0 ≤ 3 - s ^ 2 - s * t - t ^ 2 := by nlinarith
    have hS0 : 0 ≤ s ^ 3 - t ^ 3 := by nlinarith [mul_nonneg (sub_nonneg.2 hts) hq1]
    have hS : |s ^ 3 - t ^ 3| ≤ 3 * (s - t) := by
      rw [abs_of_nonneg hS0]
      nlinarith [mul_nonneg (sub_nonneg.2 hts) hq2]
    have ht3 : (0 : ℝ) ≤ t ^ 3 := by positivity
    calc |(s * A) ^ 3 - (t * B) ^ 3|
        = |(s ^ 3 - t ^ 3) * A ^ 3 + t ^ 3 * ((A - B) * (A ^ 2 + A * B + B ^ 2))| := by rw [e]
      _ ≤ |(s ^ 3 - t ^ 3) * A ^ 3| + |t ^ 3 * ((A - B) * (A ^ 2 + A * B + B ^ 2))| :=
          abs_add_le _ _
      _ = |s ^ 3 - t ^ 3| * |A ^ 3| + t ^ 3 * |A - B| * |A ^ 2 + A * B + B ^ 2| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg ht3]
          ring
      _ ≤ 3 * (s - t) * 1 + Real.pi * (s - t) * 3 :=
          add_le_add (mul_le_mul hS hA3 (abs_nonneg _) (by linarith))
            (mul_le_mul hT hQ (abs_nonneg _) (mul_nonneg hpi.le (sub_nonneg.2 hts)))
      _ = (3 + 3 * Real.pi) * (s - t) := by ring

lemma h0_lip : LipschitzOnWith (Real.toNNReal (3 + 3 * Real.pi)) (Φ ∘ c0) (Icc 0 1) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  rcases le_total x y with h | h
  · rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 h)]
    exact h0_key hx.1 h hy.2
  · rw [abs_of_nonneg (sub_nonneg.2 h)]
    exact h0_key hy.1 h hx.2

lemma rect_cur : Rect inferInstance mC cur 0 1 := by
  refine ⟨zero_le_one, (c0_continuous.comp (continuous_const.sub continuous_id)).continuousOn, ?_⟩
  rw [clen_mC]
  have h1 := h0_lip.comp_eVariationOn_le (g := fun t : ℝ => 1 - t) (s := Icc 0 1)
    (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  rw [evar_anti (fun t : ℝ => 1 - t) (fun x y h => show 1 - y ≤ 1 - x by linarith)] at h1
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ofReal_ne_top) h1

lemma cur_val (k : ℕ) : cur (1 - 1 / ((k : ℝ) + 1)) = (-1) ^ (k + 1) / ((k : ℝ) + 1) := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have e1 : (1 : ℝ) - (1 - 1 / ((k : ℝ) + 1)) = 1 / ((k : ℝ) + 1) := by ring
  simp only [cur, c0]
  rw [e1]
  have e : Real.pi / (1 / ((k : ℝ) + 1)) = ((k + 1 : ℕ) : ℝ) * Real.pi := by
    push_cast
    field_simp
  rw [e, Real.cos_nat_mul_pi]
  ring

lemma not_rect_cur : ¬ Rect inferInstance mE cur 0 1 := by
  rintro ⟨_, _, hfin⟩
  rw [clen_mE] at hfin
  obtain ⟨N, hN⟩ := (tendsto_atTop.mp Real.tendsto_sum_range_one_div_nat_succ_atTop
    ((eVariationOn cur (Icc 0 1)).toReal + 1)).exists
  let u : ℕ → ℝ := fun k => 1 - 1 / ((k : ℝ) + 1)
  have hu : Monotone u := by
    intro i j hij
    have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
    show 1 - 1 / ((i : ℝ) + 1) ≤ 1 - 1 / ((j : ℝ) + 1)
    have := one_div_le_one_div_of_le hi (by linarith : (i : ℝ) + 1 ≤ (j : ℝ) + 1)
    linarith
  have hus : ∀ k, u k ∈ Icc (0 : ℝ) 1 := by
    intro k
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h1 : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hk]
      linarith
    have h2 : 0 < 1 / ((k : ℝ) + 1) := by positivity
    constructor
    · show 0 ≤ 1 - 1 / ((k : ℝ) + 1)
      linarith
    · show 1 - 1 / ((k : ℝ) + 1) ≤ 1
      linarith
  have hsum := eVariationOn.sum_le (f := cur) (s := Icc 0 1) (n := N) hu hus
  have hterm : ∀ k : ℕ, 1 / ((k : ℝ) + 1) ≤ dist (cur (u (k + 1))) (cur (u k)) := by
    intro k
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < (k : ℝ) + 1 + 1 := by positivity
    show 1 / ((k : ℝ) + 1)
      ≤ dist (cur (1 - 1 / (((k + 1 : ℕ) : ℝ) + 1))) (cur (1 - 1 / ((k : ℝ) + 1)))
    rw [cur_val, cur_val, Real.dist_eq]
    push_cast
    have e : (-1 : ℝ) ^ (k + 1 + 1) / ((k : ℝ) + 1 + 1) - (-1) ^ (k + 1) / ((k : ℝ) + 1)
        = (-1) ^ k * (1 / ((k : ℝ) + 1 + 1) + 1 / ((k : ℝ) + 1)) := by
      rw [pow_succ, pow_succ]
      ring
    rw [e, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (by positivity)]
    have : 0 < 1 / ((k : ℝ) + 1 + 1) := by positivity
    linarith
  have h3 : ENNReal.ofReal (∑ k ∈ Finset.range N, 1 / ((k : ℝ) + 1))
      ≤ eVariationOn cur (Icc 0 1) := by
    refine le_trans ?_ hsum
    rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity)]
    apply Finset.sum_le_sum
    intro k _
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (hterm k)
  have h4 := ENNReal.toReal_mono hfin h3
  rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun k _ => by positivity)] at h4
  linarith

/-- The real line is homeomorphic to the one-dimensional Euclidean space. -/
def eH : ℝ ≃ₜ EuclideanSpace ℝ (Fin 1) :=
  ((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans (Homeomorph.funUnique (Fin 1) ℝ)).symm

end

end OMA.MO496236

theorem OMA.solution : type_of% @OMA.S_mo_496236.main :=
  ⟨1, ℝ, inferInstance, inferInstance, inferInstance,
    OMA.MO496236.eH.isOpenEmbedding.singletonChartedSpace,
    OMA.MO496236.eH.isOpenEmbedding.isManifold_singleton,
    OMA.MO496236.mE, OMA.MO496236.mC, OMA.S_mo_496236.clen OMA.MO496236.mC,
    OMA.MO496236.compat_mE, OMA.MO496236.intrinsic_mE, OMA.MO496236.lengthStructure,
    OMA.MO496236.dist_mC_eq, OMA.MO496236.compat_mC, OMA.MO496236.cur,
    OMA.MO496236.rect_cur, OMA.MO496236.not_rect_cur⟩
