import OMAStatements.S_mo_72473

open MeasureTheory Set OMA.S_mo_72473
open scoped NNReal

private noncomputable def score (c a x : ℝ) : ℝ :=
  max (x - a) 0 - c * max (a - x) 0

private theorem score_eq (c a x : ℝ) :
    score c a x = if x < a then c * (x - a) else x - a := by
  unfold score
  split_ifs with h
  · rw [max_eq_right (sub_nonpos.mpr h.le), max_eq_left (sub_nonneg.mpr h.le)]
    ring
  · rw [max_eq_left (sub_nonneg.mpr (le_of_not_gt h)),
      max_eq_right (sub_nonpos.mpr (le_of_not_gt h)), mul_zero, sub_zero]

private theorem score_bounds (c a b x : ℝ) (hab : a ≤ b) :
    min c 1 * (b - a) ≤ score c a x - score c b x ∧
      score c a x - score c b x ≤ max c 1 * (b - a) := by
  have hc₁ := min_le_left c (1 : ℝ)
  have h₁ := min_le_right c (1 : ℝ)
  have hc₂ := le_max_left c (1 : ℝ)
  have h₂ := le_max_right c (1 : ℝ)
  rw [score_eq, score_eq]
  by_cases ha : x < a
  · rw [if_pos ha, if_pos (ha.trans_le hab)]
    constructor <;> nlinarith only [
      mul_le_mul_of_nonneg_right hc₁ (sub_nonneg.mpr hab),
      mul_le_mul_of_nonneg_right hc₂ (sub_nonneg.mpr hab)]
  · rw [if_neg ha]
    by_cases hb : x < b
    · rw [if_pos hb]
      constructor <;> nlinarith only [
        mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr (le_of_not_gt ha)),
        mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr (le_of_not_gt ha)),
        mul_le_mul_of_nonneg_right hc₁ (sub_nonneg.mpr hb.le),
        mul_le_mul_of_nonneg_right hc₂ (sub_nonneg.mpr hb.le)]
    · rw [if_neg hb]
      constructor <;> nlinarith only [
        mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hab),
        mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr hab)]

theorem OMA.solution : type_of% @OMA.S_mo_72473.main := by
  intro X _ μ _ f c hfm hfi hc
  classical
  let F := balance μ f c
  let k := min c 1
  let K : ℝ≥0 := ⟨max c 1, zero_le_one.trans (le_max_right _ _)⟩
  have hk : 0 < k := lt_min hc zero_lt_one
  have scoreInt (a : ℝ) : Integrable (fun x => score c a (f x)) μ :=
    ((hfi.sub (integrable_const a)).sup (integrable_const 0)).sub
      ((((integrable_const a).sub hfi).sup (integrable_const 0)).const_mul c)
  have bounds (a b : ℝ) (hab : a ≤ b) :
      k * (b - a) ≤ F a - F b ∧ F a - F b ≤ (K : ℝ) * (b - a) := by
    change k * (b - a) ≤ (∫ x, score c a (f x) ∂μ) -
        (∫ x, score c b (f x) ∂μ) ∧
      (∫ x, score c a (f x) ∂μ) - (∫ x, score c b (f x) ∂μ) ≤ (K : ℝ) * (b - a)
    rw [← integral_sub (scoreInt a) (scoreInt b)]
    have hI := (scoreInt a).sub (scoreInt b)
    constructor
    · simpa using integral_mono (integrable_const (k * (b - a))) hI
        (fun x => (score_bounds c a b (f x) hab).1)
    · simpa using integral_mono hI (integrable_const ((K : ℝ) * (b - a)))
        (fun x => (score_bounds c a b (f x) hab).2)
  have haF : StrictAnti F := fun a b hab => by
    have hpos := mul_pos hk (sub_pos.mpr hab)
    linarith [(bounds a b hab.le).1]
  have hcont : Continuous F := by
    have ordered (a b : ℝ) (hab : a ≤ b) :
        dist (F a) (F b) ≤ (K : ℝ) * dist a b := by
      rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (haF.antitone hab)),
        abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
      exact (bounds a b hab).2
    have hLip : LipschitzWith K F := LipschitzWith.of_dist_le_mul fun a b =>
      (le_total a b).elim (ordered a b) (fun h => by
        simpa only [dist_comm (F b) (F a), dist_comm b a] using ordered b a h)
    exact hLip.continuous
  let B := (|F 0| + 1) / k
  have hB : 0 ≤ B := div_nonneg (by positivity) hk.le
  have heqB : k * B = |F 0| + 1 := by
    dsimp [B]
    field_simp
  have hlow : 0 ≤ F (-B) := by
    have h := (bounds (-B) 0 (by linarith)).1
    simp only [zero_sub, neg_neg, heqB] at h
    linarith [neg_abs_le (F 0)]
  have hupp : F B ≤ 0 := by
    have h := (bounds 0 B hB).1
    simp only [sub_zero, heqB] at h
    linarith [le_abs_self (F 0)]
  obtain ⟨a, _, ha⟩ := intermediate_value_Icc' (show -B ≤ B by linarith)
    hcont.continuousOn (show (0 : ℝ) ∈ Icc (F B) (F (-B)) from ⟨hupp, hlow⟩)
  refine ⟨⟨a, ha, fun b hb => haF.injective (hb.trans ha.symm)⟩, ?_⟩
  intro a ha
  change F a = 0 at ha
  have wInt (s : Set X) (hs : MeasurableSet s) (g : X → ℝ) (hg : Integrable g μ) :
      Integrable (fun x => weight c s x * g x) μ := by
    refine (Integrable.piecewise hs (hg.const_mul c).integrableOn hg.integrableOn).congr ?_
    exact Filter.Eventually.of_forall fun x => by
      by_cases hx : x ∈ s <;> simp [weight, Set.piecewise, hx]
  have weighted (s : Set X) (hs : MeasurableSet s) :
      let D := ∫ x, weight c s x ∂μ
      0 < D ∧
      (∫ x, weight c s x * (f x - a) ∂μ) = (weightedMean μ f c s - a) * D := by
    have hdI : Integrable (fun x => weight c s x) μ := by
      simpa using wInt s hs (fun _ => 1) (integrable_const 1)
    have hD : k ≤ ∫ x, weight c s x ∂μ := by
      simpa using integral_mono (integrable_const k) hdI (fun x => by
        by_cases hx : x ∈ s
        · rw [weight, if_pos hx]
          exact min_le_left c (1 : ℝ)
        · rw [weight, if_neg hx]
          exact min_le_right c (1 : ℝ))
    refine ⟨hk.trans_le hD, ?_⟩
    have hmul (x : X) : weight c s x * (f x - a) =
        weight c s x * f x - a * weight c s x := by ring
    simp only [hmul, integral_sub (wInt s hs f hfi) (hdI.const_mul a), integral_const_mul,
      weightedMean, sub_mul]
    rw [div_mul_cancel₀ _ (hk.trans_le hD).ne']
  let S : Set X := {x | f x < a}
  have hS : MeasurableSet S := measurableSet_lt hfm measurable_const
  have hR : weightedMean μ f c S = a := by
    have hEq (x : X) : weight c S x * (f x - a) = score c a (f x) := by
      rw [score_eq]
      by_cases hx : f x < a <;> simp [weight, S, hx]
    have h := (weighted S hS).2
    simp only [hEq] at h
    change F a = _ at h
    rw [ha] at h
    rcases mul_eq_zero.mp h.symm with hdiff | hden
    · exact sub_eq_zero.mp hdiff
    · exact False.elim ((weighted S hS).1.ne' hden)
  have waMem : a ∈ weightedMean μ f c '' {s | MeasurableSet s} := ⟨S, hS, hR⟩
  constructor
  · intro hc'
    refine ⟨waMem, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    have hcomp := integral_mono (scoreInt a)
      (wInt s hs _ (hfi.sub (integrable_const a))) (fun x => by
        rw [score_eq]
        by_cases hx : x ∈ s <;> by_cases ha' : f x < a <;>
          simp only [weight, if_pos, if_false, hx, ha', Pi.sub_apply, one_mul, le_refl]
        · simpa only [one_mul] using mul_le_mul_of_nonneg_right hc' (sub_nonneg.mpr (le_of_not_gt ha'))
        · simpa only [one_mul] using mul_le_mul_of_nonpos_right hc' (sub_nonpos.mpr ha'.le))
    change F a ≤ (∫ x, weight c s x * (f x - a) ∂μ) at hcomp
    rw [ha, (weighted s hs).2] at hcomp
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hcomp (weighted s hs).1)
  · intro hc'
    refine ⟨waMem, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    have hcomp := integral_mono
      (wInt s hs _ (hfi.sub (integrable_const a))) (scoreInt a) (fun x => by
        rw [score_eq]
        by_cases hx : x ∈ s <;> by_cases ha' : f x < a <;>
          simp only [weight, if_pos, if_false, hx, ha', Pi.sub_apply, one_mul, le_refl]
        · simpa only [one_mul] using mul_le_mul_of_nonneg_right hc' (sub_nonneg.mpr (le_of_not_gt ha'))
        · simpa only [one_mul] using mul_le_mul_of_nonpos_right hc' (sub_nonpos.mpr ha'.le))
    change (∫ x, weight c s x * (f x - a) ∂μ) ≤ F a at hcomp
    rw [ha, (weighted s hs).2] at hcomp
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_left hcomp (weighted s hs).1)
