import OMAStatements.S_mo_72473

-- Problem: the c-balance point of a distribution and weighted means (MathOverflow 72473).
-- h_a = (f-a)^+ - c (a-f)^+ is pointwise strictly decreasing in a (slope at most -min(1,c)) and
-- (1+c)-Lipschitz, so its mean has a unique zero (IVT between -(1+c)E|f| and (1+c)E|f|/c).
-- With w = c on s and 1 off s: w (f - a) ≥ h_a when c ≥ 1 (≤ when c ≤ 1), with equality for
-- s = {f < a}; integrating gives the extremal weighted mean.

namespace OMA.P72473

open MeasureTheory Set OMA.S_mo_72473

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℝ}
  {c : ℝ}

noncomputable def h (f : X → ℝ) (c a : ℝ) (x : X) : ℝ := max (f x - a) 0 - c * max (a - f x) 0

theorem h_int (hf : Integrable f μ) (a : ℝ) : Integrable (h f c a) μ :=
  (hf.sub (integrable_const a)).pos_part.sub
    (((integrable_const a).sub hf).pos_part.const_mul c)

theorem balance_eq (a : ℝ) : balance μ f c a = ∫ x, h f c a x ∂μ := rfl

theorem integral_le_of_le {g k : X → ℝ} (hg : Integrable g μ) (hk : Integrable k μ)
    (hle : ∀ x, g x ≤ k x) : ∫ x, g x ∂μ ≤ ∫ x, k x ∂μ :=
  integral_mono hg hk hle

theorem strict (hf : Integrable f μ) (hc : 0 < c) {a b : ℝ} (hab : a < b) :
    balance μ f c b + min 1 c * (b - a) ≤ balance μ f c a := by
  rw [balance_eq, balance_eq]
  have hpt : ∀ x, h f c b x + min 1 c * (b - a) ≤ h f c a x := by
    intro x
    simp only [h]
    have h1 := min_le_left 1 c
    have h2 := min_le_right 1 c
    have h0 : 0 ≤ min 1 c := le_min zero_le_one hc.le
    rcases le_total (f x) a with hxa | hxa <;> rcases le_total (f x) b with hxb | hxb <;>
      simp only [max_def] <;> split_ifs <;> nlinarith
  have := integral_mono (f := fun x => h f c b x + min 1 c * (b - a))
    ((h_int hf b).add (integrable_const (min 1 c * (b - a)))) (h_int hf a) hpt
  rw [integral_add (h_int hf b) (integrable_const _)] at this
  simpa using this

theorem lip (hf : Integrable f μ) (hc : 0 < c) (a b : ℝ) :
    |balance μ f c a - balance μ f c b| ≤ (1 + c) * |a - b| := by
  rw [balance_eq, balance_eq, ← integral_sub (h_int hf a) (h_int hf b)]
  have hpt : ∀ x, |h f c a x - h f c b x| ≤ (1 + c) * |a - b| := by
    intro x
    simp only [h]
    have e1 := abs_max_sub_max_le_abs (f x - a) (f x - b) 0
    have e2 := abs_max_sub_max_le_abs (a - f x) (b - f x) 0
    have e3 : |f x - a - (f x - b)| = |a - b| := by rw [← abs_neg]; congr 1; ring
    have e4 : |a - f x - (b - f x)| = |a - b| := by congr 1; ring
    rw [e3] at e1
    rw [e4] at e2
    calc |max (f x - a) 0 - c * max (a - f x) 0 - (max (f x - b) 0 - c * max (b - f x) 0)|
        = |(max (f x - a) 0 - max (f x - b) 0) - c * (max (a - f x) 0 - max (b - f x) 0)| := by
          congr 1; ring
      _ ≤ |max (f x - a) 0 - max (f x - b) 0| + |c * (max (a - f x) 0 - max (b - f x) 0)| :=
          abs_sub _ _
      _ ≤ |a - b| + c * |a - b| := by
          rw [abs_mul, abs_of_pos hc]
          gcongr
      _ = (1 + c) * |a - b| := by ring
  calc |∫ x, (h f c a x - h f c b x) ∂μ| = ‖∫ x, (h f c a x - h f c b x) ∂μ‖ := rfl
    _ ≤ (1 + c) * |a - b| * μ.real univ :=
      norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]; exact hpt x)
    _ = (1 + c) * |a - b| := by simp

theorem low_bound (hf : Integrable f μ) (hc : 0 < c) :
    0 ≤ balance μ f c (-(1 + c) * ∫ x, |f x| ∂μ) := by
  set a := -(1 + c) * ∫ x, |f x| ∂μ
  have ha : a ≤ 0 := by
    have : 0 ≤ ∫ x, |f x| ∂μ := integral_nonneg fun x => abs_nonneg _
    simp only [a]; nlinarith
  rw [balance_eq]
  have hpt : ∀ x, -(1 + c) * |f x| - a ≤ h f c a x := by
    intro x
    simp only [h]
    have := abs_nonneg (f x)
    rcases abs_cases (f x) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;>
      simp only [max_def] <;> split_ifs <;> nlinarith
  have hi : Integrable (fun x => -(1 + c) * |f x| - a) μ :=
    (hf.abs.const_mul _).sub (integrable_const a)
  have := integral_mono hi (h_int hf a) hpt
  rw [integral_sub (hf.abs.const_mul _) (integrable_const a), integral_const_mul] at this
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at this
  simp only [a] at this ⊢
  linarith

theorem up_bound (hf : Integrable f μ) (hc : 0 < c) :
    balance μ f c ((1 + c) * (∫ x, |f x| ∂μ) / c) ≤ 0 := by
  set a := (1 + c) * (∫ x, |f x| ∂μ) / c
  have ha : 0 ≤ a := by
    have : 0 ≤ ∫ x, |f x| ∂μ := integral_nonneg fun x => abs_nonneg _
    positivity
  rw [balance_eq]
  have hpt : ∀ x, h f c a x ≤ (1 + c) * |f x| - c * a := by
    intro x
    simp only [h]
    have := abs_nonneg (f x)
    rcases abs_cases (f x) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;>
      simp only [max_def] <;> split_ifs <;> nlinarith
  have hi : Integrable (fun x => (1 + c) * |f x| - c * a) μ :=
    (hf.abs.const_mul _).sub (integrable_const _)
  have := integral_mono (h_int hf a) hi hpt
  rw [integral_sub (hf.abs.const_mul _) (integrable_const _), integral_const_mul] at this
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at this
  have e : c * a = (1 + c) * ∫ x, |f x| ∂μ := by simp only [a]; field_simp
  linarith

theorem weight_eq (s : Set X) (x : X) :
    weight c s x = 1 + s.indicator (fun _ => c - 1) x := by
  by_cases hx : x ∈ s <;> simp [weight, hx]

theorem w_int {s : Set X} (hs : MeasurableSet s) : Integrable (weight c s) μ := by
  have : weight c s = fun x => 1 + s.indicator (fun _ => c - 1) x := funext (weight_eq s)
  rw [this]
  exact (integrable_const 1).add ((integrable_const (c - 1)).indicator hs)

theorem wf_int (hf : Integrable f μ) {s : Set X} (hs : MeasurableSet s) :
    Integrable (fun x => weight c s x * f x) μ := by
  have : (fun x => weight c s x * f x) = fun x => f x + s.indicator (fun x => (c - 1) * f x) x := by
    funext x; rw [weight_eq]; by_cases hx : x ∈ s <;> simp [hx]; ring
  rw [this]
  exact hf.add ((hf.const_mul (c - 1)).indicator hs)

theorem w_pos (hc : 0 < c) {s : Set X} (hs : MeasurableSet s) : 0 < ∫ x, weight c s x ∂μ := by
  have hpt : ∀ x, min 1 c ≤ weight c s x := by
    intro x; by_cases hx : x ∈ s <;> simp [weight, hx]
  have := integral_mono (integrable_const (min 1 c)) (w_int (c := c) (μ := μ) hs) hpt
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at this
  have : 0 < min 1 c := lt_min one_pos hc
  linarith

/-- `∫ w f - a ∫ w = ∫ w (f - a)`. -/
theorem wdiff (hf : Integrable f μ) {s : Set X} (hs : MeasurableSet s) (a : ℝ) :
    (∫ x, weight c s x * f x ∂μ) - a * ∫ x, weight c s x ∂μ =
      ∫ x, weight c s x * (f x - a) ∂μ := by
  rw [← integral_const_mul, ← integral_sub (wf_int hf hs) ((w_int hs).const_mul a)]
  congr 1; funext x; ring

end OMA.P72473

open OMA.P72473 OMA.S_mo_72473 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_72473.main := by
  intro X _ μ _ f c hfm hf hc
  have hlip : Continuous (fun a => balance μ f c a) := by
    refine Metric.continuous_iff.2 fun b ε hε => ⟨ε / (1 + c), by positivity, fun a ha => ?_⟩
    rw [Real.dist_eq] at ha ⊢
    have := lip hf hc a b
    rw [lt_div_iff₀ (by linarith)] at ha
    nlinarith [abs_nonneg (a - b)]
  have hmono : StrictAnti (fun a => balance μ f c a) := by
    intro a b hab
    have := strict hf hc hab
    have : 0 < min 1 c * (b - a) := mul_pos (lt_min one_pos hc) (by linarith)
    simp only
    linarith
  refine ⟨?_, fun a ha => ⟨fun hc1 => ?_, fun hc1 => ?_⟩⟩
  · have hle : -(1 + c) * ∫ x, |f x| ∂μ ≤ (1 + c) * (∫ x, |f x| ∂μ) / c := by
      have : 0 ≤ ∫ x, |f x| ∂μ := integral_nonneg fun x => abs_nonneg _
      have : 0 ≤ (1 + c) * (∫ x, |f x| ∂μ) / c := by positivity
      nlinarith
    obtain ⟨a, _, ha⟩ := intermediate_value_Icc' hle hlip.continuousOn
      ⟨up_bound hf hc, low_bound hf hc⟩
    exact ⟨a, ha, fun b hb => hmono.injective (hb.trans ha.symm)⟩
  · have hs0 : MeasurableSet {x | f x < a} := measurableSet_lt hfm measurable_const
    refine ⟨⟨{x | f x < a}, hs0, ?_⟩, ?_⟩
    · have hw := w_pos (μ := μ) hc hs0
      unfold weightedMean
      rw [div_eq_iff hw.ne']
      have e := wdiff (c := c) hf hs0 a
      have : ∫ x, weight c {x | f x < a} x * (f x - a) ∂μ = 0 := by
        rw [← ha, balance_eq]
        congr 1; funext x
        by_cases hx : f x < a
        · simp only [weight, Set.mem_ofPred_eq, hx, if_true, h]
          rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
        · simp only [weight, Set.mem_ofPred_eq, hx, if_false, h]
          rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
      linarith
    · rintro y ⟨s, hs, rfl⟩
      have hw := w_pos (μ := μ) hc hs
      unfold weightedMean
      rw [le_div_iff₀ hw]
      have e := wdiff (c := c) hf hs a
      have : 0 ≤ ∫ x, weight c s x * (f x - a) ∂μ := by
        rw [← ha, balance_eq]
        refine integral_mono (h_int hf a) ((wf_int hf hs).sub ((w_int hs).const_mul a) |>.congr
          (Filter.Eventually.of_forall fun x => by simp only [Pi.sub_apply]; ring)) fun x => ?_
        by_cases hx : x ∈ s <;> simp only [weight, hx, if_true, if_false, h] <;>
          simp only [max_def] <;> split_ifs <;> nlinarith
      linarith
  · have hs0 : MeasurableSet {x | f x < a} := measurableSet_lt hfm measurable_const
    refine ⟨⟨{x | f x < a}, hs0, ?_⟩, ?_⟩
    · have hw := w_pos (μ := μ) hc hs0
      unfold weightedMean
      rw [div_eq_iff hw.ne']
      have e := wdiff (c := c) hf hs0 a
      have : ∫ x, weight c {x | f x < a} x * (f x - a) ∂μ = 0 := by
        rw [← ha, balance_eq]
        congr 1; funext x
        by_cases hx : f x < a
        · simp only [weight, Set.mem_ofPred_eq, hx, if_true, h]
          rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
        · simp only [weight, Set.mem_ofPred_eq, hx, if_false, h]
          rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
      linarith
    · rintro y ⟨s, hs, rfl⟩
      have hw := w_pos (μ := μ) hc hs
      unfold weightedMean
      rw [div_le_iff₀ hw]
      have e := wdiff (c := c) hf hs a
      have : ∫ x, weight c s x * (f x - a) ∂μ ≤ 0 := by
        rw [← ha, balance_eq]
        refine integral_mono ((wf_int hf hs).sub ((w_int hs).const_mul a) |>.congr
          (Filter.Eventually.of_forall fun x => by simp only [Pi.sub_apply]; ring))
          (h_int hf a) fun x => ?_
        by_cases hx : x ∈ s <;> simp only [weight, hx, if_true, if_false, h] <;>
          simp only [max_def] <;> split_ifs <;> nlinarith
      linarith
