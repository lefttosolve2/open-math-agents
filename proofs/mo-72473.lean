import OMAStatements.S_mo_72473

namespace MO72473Proof

open MeasureTheory Set
open OMA.S_mo_72473 (balance weight weightedMean)

private def phi (c u : ℝ) : ℝ :=
  max u 0 - c * max (-u) 0

private lemma balance_eq_integral_phi {X : Type} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (c a : ℝ) :
    balance μ f c a = ∫ x, phi c (f x - a) ∂μ := by
  simp only [balance, phi, neg_sub]

private lemma phi_sub_ge {c u v : ℝ} (hvu : v ≤ u) :
    min 1 c * (u - v) ≤ phi c u - phi c v := by
  unfold phi
  have hm1 : min 1 c ≤ 1 := min_le_left 1 c
  have hmc : min 1 c ≤ c := min_le_right 1 c
  rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv
  · rw [max_eq_left hu, max_eq_right (by linarith), max_eq_left hv, max_eq_right (by linarith)]
    nlinarith
  · rw [max_eq_left hu, max_eq_right (by linarith), max_eq_right hv, max_eq_left (by linarith)]
    nlinarith
  · have hu0 : u = 0 := by linarith
    have hv0 : v = 0 := by linarith
    subst hu0; subst hv0; simp
  · rw [max_eq_right hu, max_eq_left (by linarith), max_eq_right hv, max_eq_left (by linarith)]
    nlinarith

private lemma phi_sub_le {c u v : ℝ} (hvu : v ≤ u) :
    phi c u - phi c v ≤ max 1 c * (u - v) := by
  unfold phi
  have hM1 : 1 ≤ max 1 c := le_max_left 1 c
  have hMc : c ≤ max 1 c := le_max_right 1 c
  rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv
  · rw [max_eq_left hu, max_eq_right (by linarith), max_eq_left hv, max_eq_right (by linarith)]
    nlinarith
  · rw [max_eq_left hu, max_eq_right (by linarith), max_eq_right hv, max_eq_left (by linarith)]
    nlinarith
  · have hu0 : u = 0 := by linarith
    have hv0 : v = 0 := by linarith
    subst hu0; subst hv0; simp
  · rw [max_eq_right hu, max_eq_left (by linarith), max_eq_right hv, max_eq_left (by linarith)]
    nlinarith

private lemma abs_phi_le {c u : ℝ} (hc : 0 < c) :
    |phi c u| ≤ max 1 c * |u| := by
  unfold phi
  have hM1 : 1 ≤ max 1 c := le_max_left 1 c
  have hMc : c ≤ max 1 c := le_max_right 1 c
  rcases le_total 0 u with hu | hu
  · rw [max_eq_left hu, max_eq_right (by linarith), mul_zero, sub_zero, abs_of_nonneg hu]
    nlinarith
  · rw [max_eq_right hu, max_eq_left (by linarith), zero_sub, abs_neg,
        abs_of_nonneg (by nlinarith), abs_of_nonpos hu]
    nlinarith

private lemma weight_mul_eq_phi {X : Type} {c a : ℝ} {f : X → ℝ} (x : X) :
    weight c {y | f y < a} x * (f x - a) = phi c (f x - a) := by
  unfold weight phi
  simp only [Set.mem_setOf_eq]
  split_ifs with h
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    ring
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
    ring

private lemma phi_le_weight_mul {X : Type} {c a : ℝ} {f : X → ℝ}
    (hc : 1 ≤ c) (s : Set X) (x : X) :
    phi c (f x - a) ≤ weight c s x * (f x - a) := by
  unfold weight phi
  split_ifs
  · rcases le_total 0 (f x - a) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; nlinarith
    · rw [max_eq_right h, max_eq_left (by linarith)]; nlinarith
  · rcases le_total 0 (f x - a) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; nlinarith
    · rw [max_eq_right h, max_eq_left (by linarith)]; nlinarith

private lemma weight_mul_le_phi {X : Type} {c a : ℝ} {f : X → ℝ}
    (hc : c ≤ 1) (s : Set X) (x : X) :
    weight c s x * (f x - a) ≤ phi c (f x - a) := by
  unfold weight phi
  split_ifs
  · rcases le_total 0 (f x - a) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; nlinarith
    · rw [max_eq_right h, max_eq_left (by linarith)]; nlinarith
  · rcases le_total 0 (f x - a) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; nlinarith
    · rw [max_eq_right h, max_eq_left (by linarith)]; nlinarith

private lemma measurable_phi_sub {X : Type} [MeasurableSpace X]
    {f : X → ℝ} (hf : Measurable f) (c a : ℝ) :
    Measurable (fun x => phi c (f x - a)) := by
  unfold phi
  exact ((hf.sub measurable_const).max measurable_const).sub
    (measurable_const.mul ((hf.sub measurable_const).neg.max measurable_const))

private lemma integrable_phi_sub {X : Type} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℝ}
    (hf : Measurable f) (hf_int : Integrable f μ) {c : ℝ} (hc : 0 < c) (a : ℝ) :
    Integrable (fun x => phi c (f x - a)) μ := by
  have hsub : Integrable (fun x => f x - a) μ := hf_int.sub (integrable_const a)
  refine Integrable.mono' (hsub.norm.const_mul (max 1 c))
    (measurable_phi_sub hf c a).aestronglyMeasurable ?_
  filter_upwards with x
  simpa [Real.norm_eq_abs] using abs_phi_le hc (u := f x - a)

private lemma balance_sub_ge {X : Type} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℝ}
    (hf : Measurable f) (hf_int : Integrable f μ) {c : ℝ} (hc : 0 < c)
    {a b : ℝ} (hab : a ≤ b) :
    min 1 c * (b - a) ≤ balance μ f c a - balance μ f c b := by
  rw [balance_eq_integral_phi, balance_eq_integral_phi,
      ← integral_sub (integrable_phi_sub hf hf_int hc a) (integrable_phi_sub hf hf_int hc b)]
  have hle : ∫ _ : X, min 1 c * (b - a) ∂μ ≤
      ∫ x, (phi c (f x - a) - phi c (f x - b)) ∂μ := by
    refine integral_mono (integrable_const _)
      ((integrable_phi_sub hf hf_int hc a).sub (integrable_phi_sub hf hf_int hc b))
      (fun x => ?_)
    have h := phi_sub_ge (c := c) (u := f x - a) (v := f x - b) (by linarith)
    linarith
  simpa [integral_const] using hle

private lemma balance_sub_le {X : Type} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℝ}
    (hf : Measurable f) (hf_int : Integrable f μ) {c : ℝ} (hc : 0 < c)
    {a b : ℝ} (hab : a ≤ b) :
    balance μ f c a - balance μ f c b ≤ max 1 c * (b - a) := by
  rw [balance_eq_integral_phi, balance_eq_integral_phi,
      ← integral_sub (integrable_phi_sub hf hf_int hc a) (integrable_phi_sub hf hf_int hc b)]
  have hle : ∫ x, (phi c (f x - a) - phi c (f x - b)) ∂μ ≤
      ∫ _ : X, max 1 c * (b - a) ∂μ := by
    refine integral_mono
      ((integrable_phi_sub hf hf_int hc a).sub (integrable_phi_sub hf hf_int hc b))
      (integrable_const _)
      (fun x => ?_)
    have h := phi_sub_le (c := c) (u := f x - a) (v := f x - b) (by linarith)
    linarith
  simpa [integral_const] using hle

private lemma abs_balance_sub_le {X : Type} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℝ}
    (hf : Measurable f) (hf_int : Integrable f μ) {c : ℝ} (hc : 0 < c)
    (a b : ℝ) :
    |balance μ f c a - balance μ f c b| ≤ max 1 c * |a - b| := by
  have hm_nonneg : 0 ≤ min 1 c := le_of_lt (lt_min zero_lt_one hc)
  rcases le_total a b with hab | hba
  · have h1 := balance_sub_ge hf hf_int hc hab
    have h2 := balance_sub_le hf hf_int hc hab
    rw [abs_of_nonneg (by nlinarith), abs_of_nonpos (by linarith)]
    linarith
  · have h1 := balance_sub_ge hf hf_int hc hba
    have h2 := balance_sub_le hf hf_int hc hba
    rw [abs_of_nonpos (by nlinarith), abs_of_nonneg (by linarith)]
    linarith

private lemma continuous_balance {X : Type} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℝ}
    (hf : Measurable f) (hf_int : Integrable f μ) {c : ℝ} (hc : 0 < c) :
    Continuous (balance μ f c) := by
  rw [Metric.continuous_iff]
  intro a ε hε
  have hMpos : 0 < max 1 c := lt_of_lt_of_le zero_lt_one (le_max_left 1 c)
  refine ⟨ε / max 1 c, div_pos hε hMpos, fun b hb => ?_⟩
  rw [Real.dist_eq] at hb ⊢
  calc |balance μ f c b - balance μ f c a|
      ≤ max 1 c * |b - a| := abs_balance_sub_le hf hf_int hc b a
    _ < max 1 c * (ε / max 1 c) := mul_lt_mul_of_pos_left hb hMpos
    _ = ε := mul_div_cancel₀ ε (ne_of_gt hMpos)

private lemma existsUnique_balance_eq_zero {X : Type} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℝ}
    (hf : Measurable f) (hf_int : Integrable f μ) {c : ℝ} (hc : 0 < c) :
    ∃! a, balance μ f c a = 0 := by
  set m := min 1 c
  have hm : 0 < m := lt_min zero_lt_one hc
  set B0 := balance μ f c 0
  set R := |B0| / m + 1
  have hRpos : 0 < R := by
    have : 0 ≤ |B0| / m := div_nonneg (abs_nonneg B0) (le_of_lt hm)
    linarith
  have hmR : m * R = |B0| + m := by
    dsimp only [R]
    rw [mul_add, mul_div_cancel₀ _ (ne_of_gt hm), mul_one]
  have hnegR : 0 ≤ balance μ f c (-R) := by
    have h := balance_sub_ge hf hf_int hc (show -R ≤ 0 by linarith)
    have habs : -B0 ≤ |B0| := neg_le_abs B0
    linarith
  have hposR : balance μ f c R ≤ 0 := by
    have h := balance_sub_ge hf hf_int hc (show (0 : ℝ) ≤ R by linarith)
    have habs : B0 ≤ |B0| := le_abs_self B0
    linarith
  have hmem : (0 : ℝ) ∈ balance μ f c '' Icc (-R) R :=
    intermediate_value_Icc' (show -R ≤ R by linarith)
      (continuous_balance hf hf_int hc).continuousOn ⟨hposR, hnegR⟩
  rcases hmem with ⟨a, _, ha⟩
  refine ⟨a, ha, fun b hb => ?_⟩
  rcases lt_trichotomy a b with hab | rfl | hba
  · have h := balance_sub_ge hf hf_int hc (le_of_lt hab)
    have : 0 < m * (b - a) := mul_pos hm (sub_pos.mpr hab)
    linarith
  · rfl
  · have h := balance_sub_ge hf hf_int hc (le_of_lt hba)
    have : 0 < m * (a - b) := mul_pos hm (sub_pos.mpr hba)
    linarith

private lemma measurable_weight {X : Type} [MeasurableSpace X]
    {c : ℝ} {s : Set X} (hs : MeasurableSet s) :
    Measurable (weight c s) := by
  classical
  have h : weight c s = fun x => if x ∈ s then c else 1 := by
    ext x; rfl
  rw [h]
  exact Measurable.ite hs measurable_const measurable_const

private lemma integrable_weight {X : Type} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {c : ℝ} (hc : 0 < c)
    {s : Set X} (hs : MeasurableSet s) :
    Integrable (weight c s) μ := by
  refine Integrable.mono' (integrable_const (max 1 c))
    (measurable_weight hs).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs]
  unfold weight
  split_ifs
  · rw [abs_of_pos hc]; exact le_max_right 1 c
  · rw [abs_of_pos zero_lt_one]; exact le_max_left 1 c

private lemma integrable_weight_mul_f {X : Type} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℝ}
    (hf : Measurable f) (hf_int : Integrable f μ) {c : ℝ} (hc : 0 < c)
    {s : Set X} (hs : MeasurableSet s) :
    Integrable (fun x => weight c s x * f x) μ := by
  refine Integrable.mono' (hf_int.norm.const_mul (max 1 c))
    ((measurable_weight hs).mul hf).aestronglyMeasurable ?_
  filter_upwards with x
  rw [norm_mul, Real.norm_eq_abs]
  have hw : |weight c s x| ≤ max 1 c := by
    unfold weight
    split_ifs
    · rw [abs_of_pos hc]; exact le_max_right 1 c
    · rw [abs_of_pos zero_lt_one]; exact le_max_left 1 c
  exact mul_le_mul_of_nonneg_right hw (norm_nonneg (f x))

private lemma integral_weight_pos {X : Type} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {c : ℝ} (hc : 0 < c)
    {s : Set X} (hs : MeasurableSet s) :
    0 < ∫ x, weight c s x ∂μ := by
  have hm : 0 < min 1 c := lt_min zero_lt_one hc
  have hle : ∫ _ : X, min 1 c ∂μ ≤ ∫ x, weight c s x ∂μ := by
    refine integral_mono (integrable_const _) (integrable_weight hc hs) (fun x => ?_)
    unfold weight
    split_ifs
    · exact min_le_right 1 c
    · exact min_le_left 1 c
  have hconst : ∫ _ : X, min 1 c ∂μ = min 1 c := by simp [integral_const]
  linarith

private lemma integral_weight_mul_sub {X : Type} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℝ}
    (hf : Measurable f) (hf_int : Integrable f μ) {c : ℝ} (hc : 0 < c)
    {s : Set X} (hs : MeasurableSet s) (a : ℝ) :
    ∫ x, weight c s x * (f x - a) ∂μ =
      (∫ x, weight c s x * f x ∂μ) - (∫ x, weight c s x ∂μ) * a := by
  have hfun : (fun x => weight c s x * (f x - a)) =
      fun x => weight c s x * f x - weight c s x * a := by
    ext x; ring
  rw [hfun,
      integral_sub (integrable_weight_mul_f hf hf_int hc hs) ((integrable_weight hc hs).mul_const a),
      integral_mul_const]

private lemma integrable_weight_mul_sub {X : Type} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℝ}
    (hf : Measurable f) (hf_int : Integrable f μ) {c : ℝ} (hc : 0 < c)
    {s : Set X} (hs : MeasurableSet s) (a : ℝ) :
    Integrable (fun x => weight c s x * (f x - a)) μ := by
  have hfun : (fun x => weight c s x * (f x - a)) =
      fun x => weight c s x * f x - weight c s x * a := by
    ext x; ring
  rw [hfun]
  exact (integrable_weight_mul_f hf hf_int hc hs).sub ((integrable_weight hc hs).mul_const a)

private lemma mem_weightedMean_image {X : Type} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℝ}
    (hf : Measurable f) (hf_int : Integrable f μ) {c : ℝ} (hc : 0 < c)
    {a : ℝ} (ha : balance μ f c a = 0) :
    a ∈ weightedMean μ f c '' {s | MeasurableSet s} := by
  set s₀ : Set X := {x | f x < a}
  have hs₀ : MeasurableSet s₀ := measurableSet_lt hf measurable_const
  refine ⟨s₀, hs₀, ?_⟩
  have hWpos : 0 < ∫ x, weight c s₀ x ∂μ := integral_weight_pos hc hs₀
  have heq : ∫ x, weight c s₀ x * (f x - a) ∂μ = 0 := by
    have hfun : (fun x => weight c s₀ x * (f x - a)) = fun x => phi c (f x - a) := by
      ext x; exact weight_mul_eq_phi x
    rw [hfun, ← balance_eq_integral_phi, ha]
  rw [integral_weight_mul_sub hf hf_int hc hs₀ a] at heq
  rw [weightedMean, div_eq_iff (ne_of_gt hWpos)]
  linarith

private lemma main_proof :
    ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      (f : X → ℝ) (c : ℝ), Measurable f → Integrable f μ → 0 < c →
      (∃! a, balance μ f c a = 0) ∧
      ∀ a, balance μ f c a = 0 →
        (1 ≤ c → IsLeast (weightedMean μ f c '' {s | MeasurableSet s}) a) ∧
        (c ≤ 1 → IsGreatest (weightedMean μ f c '' {s | MeasurableSet s}) a) := by
  intro X _ μ _ f c hf hf_int hc
  refine ⟨existsUnique_balance_eq_zero hf hf_int hc, fun a ha => ⟨fun hc1 => ?_, fun hc1 => ?_⟩⟩
  · refine ⟨mem_weightedMean_image hf hf_int hc ha, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    have hWpos : 0 < ∫ x, weight c s x ∂μ := integral_weight_pos hc hs
    have hle : balance μ f c a ≤ ∫ x, weight c s x * (f x - a) ∂μ := by
      rw [balance_eq_integral_phi]
      exact integral_mono (integrable_phi_sub hf hf_int hc a)
        (integrable_weight_mul_sub hf hf_int hc hs a)
        (fun x => phi_le_weight_mul hc1 s x)
    rw [ha, integral_weight_mul_sub hf hf_int hc hs a] at hle
    rw [weightedMean, le_div_iff₀ hWpos]
    linarith
  · refine ⟨mem_weightedMean_image hf hf_int hc ha, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    have hWpos : 0 < ∫ x, weight c s x ∂μ := integral_weight_pos hc hs
    have hle : ∫ x, weight c s x * (f x - a) ∂μ ≤ balance μ f c a := by
      rw [balance_eq_integral_phi]
      exact integral_mono (integrable_weight_mul_sub hf hf_int hc hs a)
        (integrable_phi_sub hf hf_int hc a)
        (fun x => weight_mul_le_phi hc1 s x)
    rw [ha, integral_weight_mul_sub hf hf_int hc hs a] at hle
    rw [weightedMean, div_le_iff₀ hWpos]
    linarith

end MO72473Proof

theorem OMA.solution : type_of% @OMA.S_mo_72473.main := MO72473Proof.main_proof
