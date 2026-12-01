import OMAStatements.S_mo_72473
import Mathlib

namespace OMA.MO72473P

open MeasureTheory Set OMA.S_mo_72473

noncomputable def gfun {X : Type} (f : X → ℝ) (c a : ℝ) (x : X) : ℝ :=
  max (f x - a) 0 - c * max (a - f x) 0

lemma g_int {X : Type} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) (hf : Integrable f μ)
    [IsFiniteMeasure μ] (c a : ℝ) : Integrable (gfun f c a) μ := by
  have h1 : Integrable (fun x => max (f x - a) 0) μ := (hf.sub (integrable_const a)).pos_part
  have h2 : Integrable (fun x => max (a - f x) 0) μ := ((integrable_const a).sub hf).pos_part
  exact h1.sub (h2.const_mul c)

lemma phi_diff (c t1 t2 : ℝ) (hc : 0 < c) (h : t2 ≤ t1) :
    min 1 c * (t1 - t2) ≤ (max t1 0 - c * max (-t1) 0) - (max t2 0 - c * max (-t2) 0) := by
  have hm1 : min 1 c ≤ 1 := min_le_left _ _
  have hmc : min 1 c ≤ c := min_le_right _ _
  have hm0 : 0 < min 1 c := lt_min one_pos hc
  rcases le_total 0 t1 with h1 | h1 <;> rcases le_total 0 t2 with h2 | h2
  · rw [max_eq_left h1, max_eq_left h2, max_eq_right (by linarith : -t1 ≤ 0),
      max_eq_right (by linarith : -t2 ≤ 0)]
    nlinarith
  · rw [max_eq_left h1, max_eq_right h2, max_eq_right (by linarith : -t1 ≤ 0),
      max_eq_left (by linarith : 0 ≤ -t2)]
    nlinarith
  · have e1 : t1 = 0 := by linarith
    have e2 : t2 = 0 := by linarith
    subst e1 e2
    simp
  · rw [max_eq_right h1, max_eq_right h2, max_eq_left (by linarith : 0 ≤ -t1),
      max_eq_left (by linarith : 0 ≤ -t2)]
    nlinarith

theorem solved :
    ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      (f : X → ℝ) (c : ℝ), Measurable f → Integrable f μ → 0 < c →
      (∃! a, balance μ f c a = 0) ∧
      ∀ a, balance μ f c a = 0 →
        (1 ≤ c → IsLeast (weightedMean μ f c '' {s | MeasurableSet s}) a) ∧
        (c ≤ 1 → IsGreatest (weightedMean μ f c '' {s | MeasurableSet s}) a) := by
  intro X _ μ _ f c hfm hf hc
  have hm0 : 0 < min 1 c := lt_min one_pos hc
  have hbal : ∀ a, balance μ f c a = ∫ x, gfun f c a x ∂μ := fun a => rfl
  have hdiff : ∀ a b, a ≤ b → min 1 c * (b - a) ≤ balance μ f c a - balance μ f c b := by
    intro a b hab
    rw [hbal, hbal, ← integral_sub (g_int μ f hf c a) (g_int μ f hf c b)]
    calc min 1 c * (b - a) = ∫ _x, min 1 c * (b - a) ∂μ := by simp
      _ ≤ ∫ x, (gfun f c a x - gfun f c b x) ∂μ := by
          apply integral_mono (integrable_const _) ((g_int μ f hf c a).sub (g_int μ f hf c b))
          intro x
          have h := phi_diff c (f x - a) (f x - b) hc (by linarith)
          have e1 : -(f x - a) = a - f x := by ring
          have e2 : -(f x - b) = b - f x := by ring
          rw [e1, e2] at h
          show min 1 c * (b - a) ≤ gfun f c a x - gfun f c b x
          simp only [gfun]
          linarith
  have hlip : ∀ a b, |balance μ f c a - balance μ f c b| ≤ (1 + c) * |a - b| := by
    intro a b
    rw [hbal, hbal, ← integral_sub (g_int μ f hf c a) (g_int μ f hf c b)]
    calc |∫ x, (gfun f c a x - gfun f c b x) ∂μ|
        ≤ ∫ x, |gfun f c a x - gfun f c b x| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _x, (1 + c) * |a - b| ∂μ := by
          apply integral_mono ((g_int μ f hf c a).sub (g_int μ f hf c b)).abs (integrable_const _)
          intro x
          show |gfun f c a x - gfun f c b x| ≤ (1 + c) * |a - b|
          simp only [gfun]
          have h1 := abs_max_sub_max_le_abs (f x - a) (f x - b) 0
          have h2 := abs_max_sub_max_le_abs (a - f x) (b - f x) 0
          have e1 : f x - a - (f x - b) = -(a - b) := by ring
          have e2 : a - f x - (b - f x) = a - b := by ring
          rw [e1, abs_neg] at h1
          rw [e2] at h2
          have k1 := abs_le.mp h1
          have k2 := abs_le.mp h2
          have hab := abs_nonneg (a - b)
          rw [abs_le]
          constructor <;> nlinarith
      _ = (1 + c) * |a - b| := by simp
  have hcont : Continuous (balance μ f c) := by
    refine Metric.continuous_iff.mpr (fun a ε hε => ⟨ε / (1 + c), by positivity, fun b hb => ?_⟩)
    rw [Real.dist_eq] at hb ⊢
    have h1 := hlip b a
    have h2 : (1 + c) * |b - a| < (1 + c) * (ε / (1 + c)) :=
      mul_lt_mul_of_pos_left hb (by linarith)
    have h3 : (1 + c) * (ε / (1 + c)) = ε := by field_simp
    linarith
  refine ⟨?_, ?_⟩
  · set B0 := balance μ f c 0
    set R := (|B0| + 1) / min 1 c with hR
    have hRpos : 0 < R := by positivity
    have hmR : min 1 c * R = |B0| + 1 := by rw [hR]; field_simp
    have h1 := hdiff (-R) 0 (by linarith)
    have h2 := hdiff 0 R hRpos.le
    have hB := le_abs_self B0
    have hB' := neg_abs_le B0
    have hlo : balance μ f c R ≤ 0 := by nlinarith
    have hhi : 0 ≤ balance μ f c (-R) := by nlinarith
    obtain ⟨a, _, ha⟩ := intermediate_value_Icc' (by linarith : -R ≤ R) hcont.continuousOn
      ⟨hlo, hhi⟩
    refine ⟨a, ha, fun b hb => ?_⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := hdiff b a hlt.le
      rw [ha, hb] at this
      nlinarith
    · have := hdiff a b hlt.le
      rw [ha, hb] at this
      nlinarith
  · intro a ha
    have hbal0 : ∫ x, gfun f c a x ∂μ = 0 := ha
    have hwm : ∀ s : Set X, MeasurableSet s → Measurable (weight c s) := by
      intro s hs
      unfold weight
      exact Measurable.ite hs measurable_const measurable_const
    have hwb : ∀ (s : Set X) x, min 1 c ≤ weight c s x ∧ weight c s x ≤ max 1 c := by
      intro s x
      unfold weight
      split_ifs
      · exact ⟨min_le_right _ _, le_max_right _ _⟩
      · exact ⟨min_le_left _ _, le_max_left _ _⟩
    have hwint : ∀ s : Set X, MeasurableSet s → Integrable (weight c s) μ := by
      intro s hs
      refine Integrable.of_bound (hwm s hs).aestronglyMeasurable (max 1 c) (ae_of_all _ (fun x => ?_))
      rw [Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hm0 (hwb s x).1)]
      exact (hwb s x).2
    have hwfa : ∀ s : Set X, MeasurableSet s →
        Integrable (fun x => weight c s x * (f x - a)) μ := by
      intro s hs
      refine (hf.sub (integrable_const a)).bdd_mul (c := max 1 c) (hwm s hs).aestronglyMeasurable
        (ae_of_all _ (fun x => ?_))
      rw [Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hm0 (hwb s x).1)]
      exact (hwb s x).2
    have hwf : ∀ s : Set X, MeasurableSet s → Integrable (fun x => weight c s x * f x) μ := by
      intro s hs
      refine hf.bdd_mul (c := max 1 c) (hwm s hs).aestronglyMeasurable (ae_of_all _ (fun x => ?_))
      rw [Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hm0 (hwb s x).1)]
      exact (hwb s x).2
    have hwpos : ∀ s : Set X, MeasurableSet s → 0 < ∫ x, weight c s x ∂μ := by
      intro s hs
      calc (0 : ℝ) < min 1 c := hm0
        _ = ∫ _x, min 1 c ∂μ := by simp
        _ ≤ ∫ x, weight c s x ∂μ :=
          integral_mono (integrable_const _) (hwint s hs) (fun x => (hwb s x).1)
    have hkey : ∀ s : Set X, MeasurableSet s →
        ∫ x, weight c s x * (f x - a) ∂μ =
          ∫ x, weight c s x * f x ∂μ - a * ∫ x, weight c s x ∂μ := by
      intro s hs
      rw [← integral_const_mul, ← integral_sub (hwf s hs) ((hwint s hs).const_mul a)]
      congr 1
      funext x
      ring
    have hmean : ∀ s : Set X, MeasurableSet s →
        weightedMean μ f c s - a = (∫ x, weight c s x * (f x - a) ∂μ) / ∫ x, weight c s x ∂μ := by
      intro s hs
      rw [hkey s hs]
      unfold weightedMean
      field_simp [(hwpos s hs).ne']
    set s0 : Set X := {x | f x < a} with hs0def
    have hs0 : MeasurableSet s0 := measurableSet_lt hfm measurable_const
    have heq0 : ∫ x, weight c s0 x * (f x - a) ∂μ = 0 := by
      rw [← hbal0]
      congr 1
      funext x
      simp only [gfun, weight]
      split_ifs with hx
      · have hx' : f x < a := hx
        rw [max_eq_right (by linarith), max_eq_left (by linarith)]
        ring
      · have hx' : a ≤ f x := not_lt.mp hx
        rw [max_eq_left (by linarith), max_eq_right (by linarith)]
        ring
    have hmem : a ∈ weightedMean μ f c '' {s | MeasurableSet s} := by
      refine ⟨s0, hs0, ?_⟩
      have := hmean s0 hs0
      rw [heq0, zero_div] at this
      linarith
    refine ⟨fun h1 => ⟨hmem, ?_⟩, fun h1 => ⟨hmem, ?_⟩⟩
    · rintro y ⟨s, hs, rfl⟩
      have hnn : 0 ≤ ∫ x, weight c s x * (f x - a) ∂μ := by
        rw [← hbal0]
        apply integral_mono (g_int μ f hf c a) (hwfa s hs)
        intro x
        simp only [gfun, weight]
        split_ifs
        · rcases le_total a (f x) with h | h
          · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; nlinarith
          · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; nlinarith
        · rcases le_total a (f x) with h | h
          · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; nlinarith
          · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; nlinarith
      have := hmean s hs
      have hd : 0 ≤ (∫ x, weight c s x * (f x - a) ∂μ) / ∫ x, weight c s x ∂μ :=
        div_nonneg hnn (hwpos s hs).le
      linarith
    · rintro y ⟨s, hs, rfl⟩
      have hnp : ∫ x, weight c s x * (f x - a) ∂μ ≤ 0 := by
        rw [← hbal0]
        apply integral_mono (hwfa s hs) (g_int μ f hf c a)
        intro x
        simp only [gfun, weight]
        split_ifs
        · rcases le_total a (f x) with h | h
          · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; nlinarith
          · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; nlinarith
        · rcases le_total a (f x) with h | h
          · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; nlinarith
          · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; nlinarith
      have := hmean s hs
      have hd : (∫ x, weight c s x * (f x - a) ∂μ) / ∫ x, weight c s x ∂μ ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hnp (hwpos s hs).le
      linarith

end OMA.MO72473P

theorem OMA.solution : type_of% @OMA.S_mo_72473.main := OMA.MO72473P.solved
