import OMAStatements.S_mo_395400

namespace MO395400Proof

open OMA.S_mo_395400 MeasureTheory Set Filter
open scoped Topology

private theorem box_indicator {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {s : Set Ω} (hs : MeasurableSet s) :
    Box μ (s.indicator fun _ => (1 : ℝ)) := by
  refine ⟨measurable_const.indicator hs, Eventually.of_forall fun ω => ?_⟩
  by_cases h : ω ∈ s <;> simp [h]

private theorem box_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Q : Ω → ℝ} (hQ : Box μ Q) : Integrable Q μ := by
  refine (integrable_const (1 : ℝ)).mono' hQ.1.aestronglyMeasurable ?_
  filter_upwards [hQ.2] with ω hω
  exact (Real.norm_of_nonneg hω.1).trans_le hω.2

private theorem moment_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (hX : Integrable X μ) {Q : Ω → ℝ} (hQ : Box μ Q) :
    Integrable (fun ω => X ω * Q ω) μ := by
  refine hX.mono (hX.aestronglyMeasurable.mul hQ.1.aestronglyMeasurable) ?_
  filter_upwards [hQ.2] with ω hω
  rw [norm_mul, Real.norm_of_nonneg hω.1]
  exact mul_le_of_le_one_right (norm_nonneg _) hω.2

private theorem hinge_measurable {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ}
    (hX : Measurable X) (ℓ : ℝ) : Measurable (hinge X ℓ) :=
  measurable_const.max (measurable_const.add (measurable_const.mul hX))

private theorem hinge_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Integrable X μ) (ℓ : ℝ) :
    Integrable (hinge X ℓ) μ :=
  (integrable_const (0 : ℝ)).sup ((integrable_const (1 : ℝ)).add (hX.const_mul ℓ))

private theorem lagrangian_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Integrable X μ)
    {Q : Ω → ℝ} (hQ : Box μ Q) (ℓ : ℝ) :
    (∫ ω, Q ω * (1 + ℓ * X ω) ∂μ) = objective μ Q + ℓ * moment μ X Q := by
  calc
    (∫ ω, Q ω * (1 + ℓ * X ω) ∂μ) = ∫ ω, Q ω + ℓ * (X ω * Q ω) ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun ω => by ring
    _ = objective μ Q + ℓ * moment μ X Q := by
      rw [integral_add (box_integrable hQ) ((moment_integrable hX hQ).const_mul ℓ),
        integral_const_mul]
      rfl

private theorem weak_duality {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Integrable X μ)
    {Q : Ω → ℝ} (hQ : Box μ Q) (hm : 0 ≤ moment μ X Q) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    objective μ Q ≤ scalarDual μ X ℓ := by
  calc
    objective μ Q ≤ objective μ Q + ℓ * moment μ X Q :=
      le_add_of_nonneg_right (mul_nonneg hℓ hm)
    _ = ∫ ω, Q ω * (1 + ℓ * X ω) ∂μ := (lagrangian_integral hX hQ ℓ).symm
    _ ≤ scalarDual μ X ℓ := by
      have hi : Integrable (fun ω => Q ω * (1 + ℓ * X ω)) μ :=
        ((box_integrable hQ).add ((moment_integrable hX hQ).const_mul ℓ)).congr
          (Eventually.of_forall fun ω => by
            dsimp only [Pi.add_apply]
            ring)
      refine integral_mono_ae hi (hinge_integrable hX ℓ) ?_
      filter_upwards [hQ.2] with ω hω
      by_cases h : 0 ≤ 1 + ℓ * X ω
      · exact (mul_le_of_le_one_left h hω.2).trans (le_max_right _ _)
      · exact (mul_nonpos_of_nonneg_of_nonpos hω.1 (le_of_not_ge h)).trans (le_max_left _ _)

private theorem primal_isLUB {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Integrable X μ) :
    IsLUB (primalValues μ X) (primalValue μ X) := by
  refine isLUB_csSup ⟨0, fun _ => 0, ?_, ?_, ?_⟩ ⟨scalarDual μ X 0, ?_⟩
  · exact ⟨measurable_const, Eventually.of_forall fun _ => by simp⟩
  · simp [moment]
  · simp [objective]
  · rintro _ ⟨Q, hQ, hm, rfl⟩
    exact weak_duality hX hQ hm le_rfl

private theorem scalar_lower_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Integrable X μ)
    (hp : IsLUB (primalValues μ X) (primalValue μ X)) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    primalValue μ X ≤ scalarDual μ X ℓ := by
  apply hp.2
  rintro _ ⟨Q, hQ, hm, rfl⟩
  exact weak_duality hX hQ hm hℓ

private theorem pointwise_isGLB {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hmX : Measurable X) (hX : Integrable X μ)
    (hp : IsLUB (primalValues μ X) (primalValue μ X))
    (hd : IsGLB (scalarDualValues μ X) (primalValue μ X)) :
    IsGLB (pointwiseDualValues μ X) (primalValue μ X) := by
  constructor
  · rintro _ ⟨ℓ, Λ, hℓ, _, hΛ, hbound, rfl⟩
    refine (scalar_lower_bound hX hp hℓ).trans (integral_mono_ae (hinge_integrable hX ℓ) hΛ ?_)
    filter_upwards [hbound] with ω hω
    exact max_le hω.1 hω.2
  · intro a ha
    apply hd.2
    rintro _ ⟨ℓ, hℓ, rfl⟩
    exact ha ⟨ℓ, hinge X ℓ, hℓ, hinge_measurable hmX ℓ, hinge_integrable hX ℓ,
      Eventually.of_forall fun _ => ⟨le_max_left _ _, le_max_right _ _⟩, rfl⟩

-- A zero-moment convex combination compares the slopes from either side.
private theorem slope_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Integrable X μ)
    (hp : IsLUB (primalValues μ X) (primalValue μ X))
    {Q R : Ω → ℝ} (hQ : Box μ Q) (hR : Box μ R)
    (hq : moment μ X Q < 0) (hr : 0 < moment μ X R) :
    (objective μ Q - primalValue μ X) / (-moment μ X Q) ≤
      (primalValue μ X - objective μ R) / moment μ X R := by
  let a := moment μ X R
  let b := -moment μ X Q
  have ha : 0 < a := hr
  have hb : 0 < b := neg_pos.mpr hq
  have hab : 0 < a + b := add_pos ha hb
  let c := a / (a + b)
  let d := b / (a + b)
  have hc : 0 ≤ c := div_nonneg ha.le hab.le
  have hd : 0 ≤ d := div_nonneg hb.le hab.le
  have hcd : c + d = 1 := by
    dsimp [c, d]
    rw [← add_div, div_self hab.ne']
  let S : Ω → ℝ := fun ω => c * Q ω + d * R ω
  have hS : Box μ S := by
    refine ⟨(measurable_const.mul hQ.1).add (measurable_const.mul hR.1), ?_⟩
    filter_upwards [hQ.2, hR.2] with ω hqω hrω
    exact ⟨add_nonneg (mul_nonneg hc hqω.1) (mul_nonneg hd hrω.1),
      calc
        S ω ≤ c * 1 + d * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hqω.2 hc) (mul_le_mul_of_nonneg_left hrω.2 hd)
        _ = 1 := by simpa only [mul_one] using hcd⟩
  have hSm : moment μ X S = 0 := by
    calc
      moment μ X S = ∫ ω, c * (X ω * Q ω) + d * (X ω * R ω) ∂μ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun ω => by dsimp [S]; ring
      _ = c * (-b) + d * a := by
        rw [integral_add ((moment_integrable hX hQ).const_mul c)
          ((moment_integrable hX hR).const_mul d), integral_const_mul, integral_const_mul]
        simp only [a, b, neg_neg, moment]
      _ = 0 := by
        dsimp [c, d]
        field_simp [hab.ne']
        ring
  have hSo : objective μ S = c * objective μ Q + d * objective μ R := by
    unfold objective S
    rw [integral_add ((box_integrable hQ).const_mul c) ((box_integrable hR).const_mul d),
      integral_const_mul, integral_const_mul]
  have hSp : objective μ S ≤ primalValue μ X := hp.1 ⟨S, hS, hSm.ge, rfl⟩
  rw [hSo] at hSp
  have hscaled := mul_le_mul_of_nonneg_right hSp hab.le
  have hleft : (c * objective μ Q + d * objective μ R) * (a + b) =
      a * objective μ Q + b * objective μ R := by
    dsimp [c, d]
    field_simp [hab.ne']
  have hcleared : a * objective μ Q + b * objective μ R ≤ primalValue μ X * (a + b) := by
    linarith only [hscaled, hleft]
  change (objective μ Q - primalValue μ X) / b ≤ (primalValue μ X - objective μ R) / a
  apply (div_le_div_iff₀ hb ha).2
  linarith only [hcleared]

private theorem attained_of_strict {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hmX : Measurable X) (hX : Integrable X μ)
    (hp : IsLUB (primalValues μ X) (primalValue μ X))
    (hstrict : ∃ R : Ω → ℝ, Box μ R ∧ 0 < moment μ X R) :
    ∃ ℓ : ℝ, 0 ≤ ℓ ∧ scalarDual μ X ℓ = primalValue μ X := by
  let slopes : Set ℝ := {z | z = 0 ∨ ∃ Q : Ω → ℝ, Box μ Q ∧ moment μ X Q < 0 ∧
    z = (objective μ Q - primalValue μ X) / (-moment μ X Q)}
  have hzero : 0 ∈ slopes := Or.inl rfl
  have hupper {R : Ω → ℝ} (hR : Box μ R) (hr : 0 < moment μ X R) :
      (primalValue μ X - objective μ R) / moment μ X R ∈ upperBounds slopes := by
    intro z hz
    rcases hz with hz | ⟨Q, hQ, hq, rfl⟩
    · rw [hz]
      exact div_nonneg (sub_nonneg.mpr (hp.1 ⟨R, hR, hr.le, rfl⟩)) hr.le
    · exact slope_le hX hp hQ hR hq hr
  have hbounded : BddAbove slopes := by
    obtain ⟨R, hR, hr⟩ := hstrict
    exact ⟨_, hupper hR hr⟩
  let ℓ := sSup slopes
  have hℓ : 0 ≤ ℓ := le_csSup hbounded hzero
  have hlag {Q : Ω → ℝ} (hQ : Box μ Q) :
      objective μ Q + ℓ * moment μ X Q ≤ primalValue μ X := by
    rcases lt_trichotomy (moment μ X Q) 0 with hq | hq | hq
    · have hslope : (objective μ Q - primalValue μ X) / (-moment μ X Q) ≤ ℓ :=
        le_csSup hbounded (Or.inr ⟨Q, hQ, hq, rfl⟩)
      have h := (div_le_iff₀ (neg_pos.mpr hq)).mp hslope
      linarith only [h]
    · simpa only [hq, mul_zero, add_zero] using hp.1 ⟨Q, hQ, hq.ge, rfl⟩
    · have hslope : ℓ ≤ (primalValue μ X - objective μ Q) / moment μ X Q :=
        csSup_le ⟨0, hzero⟩ (hupper hQ hq)
      have h := (le_div_iff₀ hq).mp hslope
      linarith only [h]
  let s : Set Ω := {ω | 0 < 1 + ℓ * X ω}
  have hs : MeasurableSet s :=
    measurableSet_lt measurable_const (measurable_const.add (measurable_const.mul hmX))
  let Q : Ω → ℝ := s.indicator fun _ => 1
  have hQ : Box μ Q := box_indicator μ hs
  refine ⟨ℓ, hℓ, le_antisymm ?_ (scalar_lower_bound hX hp hℓ)⟩
  calc
    scalarDual μ X ℓ = ∫ ω, Q ω * (1 + ℓ * X ω) ∂μ := by
      apply integral_congr_ae
      refine Eventually.of_forall fun ω => ?_
      by_cases h : 0 < 1 + ℓ * X ω
      · have hw : ω ∈ s := h
        simp [hinge, max_eq_right h.le, Q, hw]
      · have hw : ω ∉ s := h
        simp [hinge, max_eq_left (le_of_not_gt h), Q, hw]
    _ = objective μ Q + ℓ * moment μ X Q := lagrangian_integral hX hQ ℓ
    _ ≤ primalValue μ X := hlag hQ

private theorem strict_of_not_nonpos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (hmX : Measurable X) (hX : Integrable X μ) (hnot : ¬ (X ≤ᵐ[μ] 0)) :
    ∃ R : Ω → ℝ, Box μ R ∧ 0 < moment μ X R := by
  let p : Set Ω := {ω | 0 < X ω}
  have hpSet : MeasurableSet p := measurableSet_lt measurable_const hmX
  let R : Ω → ℝ := p.indicator fun _ => (1 : ℝ)
  have hR : Box μ R := box_indicator μ hpSet
  refine ⟨R, hR, lt_of_le_of_ne ?_ ?_⟩
  · refine integral_nonneg fun ω => ?_
    by_cases h : 0 < X ω
    · have hw : ω ∈ p := h
      simp [R, hw, h.le]
    · have hw : ω ∉ p := h
      simp [R, hw]
  · intro heq
    have hnn : 0 ≤ᵐ[μ] fun ω => X ω * R ω := Eventually.of_forall fun ω => by
      by_cases h : 0 < X ω
      · have hw : ω ∈ p := h
        simp [R, hw, h.le]
      · have hw : ω ∉ p := h
        simp [R, hw]
    have hae : ∀ᵐ ω ∂μ, X ω * R ω = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnn (moment_integrable hX hR)).mp heq.symm
    apply hnot
    filter_upwards [hae] with ω hω
    by_contra hlt
    have hgt : 0 < X ω := lt_of_not_ge hlt
    have hw : ω ∈ p := hgt
    have hmul : X ω * R ω = X ω := by simp [R, hw]
    rw [hmul] at hω
    exact hgt.ne' hω

private theorem nonpos_case {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hmX : Measurable X) (hX : Integrable X μ)
    (hp : IsLUB (primalValues μ X) (primalValue μ X)) (hnonpos : X ≤ᵐ[μ] 0) :
    IsGLB (scalarDualValues μ X) (primalValue μ X) ∧
    ((∃ Q : Ω → ℝ, Box μ Q ∧ 0 < moment μ X Q) →
      ∃ ℓ : ℝ, 0 ≤ ℓ ∧ scalarDual μ X ℓ = primalValue μ X) ∧
    (∀ ℓ : ℝ, scalarDual μ X ℓ = primalValue μ X ↔ ∀ᵐ ω ∂μ, X ω = 0 ∨ 1 + ℓ * X ω ≤ 0) := by
  let Z : Set Ω := {ω | X ω = 0}
  have hZ : MeasurableSet Z := hmX (measurableSet_singleton (0 : ℝ))
  let N : Set Ω := {ω | X ω < 0}
  have hN : MeasurableSet N := measurableSet_lt hmX measurable_const
  let Q0 : Ω → ℝ := Z.indicator fun _ => (1 : ℝ)
  have hQ0 : Box μ Q0 := box_indicator μ hZ
  have hQ0m : moment μ X Q0 = 0 := by
    have hz : (fun ω => X ω * Q0 ω) = 0 := by
      funext ω
      by_cases h : X ω = 0
      · simp [h]
      · have hw : ω ∉ Z := h
        simp [Q0, hw]
    simp [moment, hz]
  have hval : primalValue μ X = objective μ Q0 := by
    refine le_antisymm ?_ (hp.1 ⟨Q0, hQ0, hQ0m.ge, rfl⟩)
    apply hp.2
    rintro _ ⟨Q, hQ, hm, rfl⟩
    have hneg_ae : 0 ≤ᵐ[μ] fun ω => -(X ω * Q ω) := by
      filter_upwards [hnonpos, hQ.2] with ω hωx hωq
      exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hωx hωq.1)
    have hint_neg : (∫ ω, -(X ω * Q ω) ∂μ) = 0 := by
      have hle : (∫ ω, -(X ω * Q ω) ∂μ) ≤ 0 := by
        rw [integral_neg]
        exact neg_nonpos.mpr hm
      exact le_antisymm hle (integral_nonneg_of_ae hneg_ae)
    have hmul_zero : ∀ᵐ ω ∂μ, X ω * Q ω = 0 := by
      have h := (integral_eq_zero_iff_of_nonneg_ae hneg_ae (moment_integrable hX hQ).neg).mp hint_neg
      filter_upwards [h] with ω hω
      exact neg_eq_zero.mp hω
    refine integral_mono_ae (box_integrable hQ) (box_integrable hQ0) ?_
    filter_upwards [hmul_zero, hQ.2] with ω hωm hωq
    rcases mul_eq_zero.mp hωm with hx0 | hq0
    · have hw : ω ∈ Z := hx0
      simpa [Q0, hw] using hωq.2
    · rw [hq0]
      by_cases hw : ω ∈ Z <;> simp [Q0, hw]
  have hdecomp (ℓ : ℝ) :
      scalarDual μ X ℓ = primalValue μ X + ∫ ω, N.indicator (hinge X ℓ) ω ∂μ := by
    have hae : ∀ᵐ ω ∂μ, hinge X ℓ ω = Q0 ω + N.indicator (hinge X ℓ) ω := by
      filter_upwards [hnonpos] with ω hω
      rcases lt_or_eq_of_le hω with hlt | heq
      · have hnz : ω ∉ Z := ne_of_lt hlt
        have hn : ω ∈ N := hlt
        simp [Q0, hnz, hn]
      · have hz : ω ∈ Z := heq
        have hnn : ω ∉ N := by simp [N, heq]
        simp [Q0, hz, hnn, hinge, heq]
    calc
      scalarDual μ X ℓ = ∫ ω, Q0 ω + N.indicator (hinge X ℓ) ω ∂μ :=
        integral_congr_ae hae
      _ = objective μ Q0 + ∫ ω, N.indicator (hinge X ℓ) ω ∂μ :=
        integral_add (box_integrable hQ0) ((hinge_integrable hX ℓ).indicator hN)
      _ = primalValue μ X + ∫ ω, N.indicator (hinge X ℓ) ω ∂μ := by rw [hval]
  have hiff : ∀ ℓ : ℝ,
      scalarDual μ X ℓ = primalValue μ X ↔ ∀ᵐ ω ∂μ, X ω = 0 ∨ 1 + ℓ * X ω ≤ 0 := by
    intro ℓ
    rw [hdecomp ℓ]
    have hnn : 0 ≤ᵐ[μ] N.indicator (hinge X ℓ) := Eventually.of_forall fun ω => by
      by_cases hn : ω ∈ N
      · simp [hn, hinge]
      · simp [hn]
    have hint : Integrable (N.indicator (hinge X ℓ)) μ := (hinge_integrable hX ℓ).indicator hN
    constructor
    · intro heq
      have h0 : (∫ ω, N.indicator (hinge X ℓ) ω ∂μ) = 0 := by linarith only [heq]
      have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp h0
      filter_upwards [hnonpos, hae0] with ω hωx hω0
      change X ω ≤ 0 at hωx
      change N.indicator (hinge X ℓ) ω = 0 at hω0
      rcases lt_or_eq_of_le hωx with hlt | heq0
      · have hn : ω ∈ N := hlt
        rw [indicator_of_mem hn, hinge] at hω0
        exact Or.inr (max_eq_left_iff.mp hω0)
      · exact Or.inl heq0
    · intro hcond
      have hae0 : ∀ᵐ ω ∂μ, N.indicator (hinge X ℓ) ω = 0 := by
        filter_upwards [hcond] with ω hω
        rcases hω with hx0 | hle
        · have hnnN : ω ∉ N := by simp [N, hx0]
          simp [hnnN]
        · by_cases hn : ω ∈ N
          · rw [indicator_of_mem hn, hinge, max_eq_left hle]
          · simp [hn]
      have h0 : (∫ ω, N.indicator (hinge X ℓ) ω ∂μ) = 0 := integral_eq_zero_of_ae hae0
      rw [h0, add_zero]
  have hGLB : IsGLB (scalarDualValues μ X) (primalValue μ X) := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨ℓ, hℓ, rfl⟩
      exact scalar_lower_bound hX hp hℓ
    · intro a ha
      have htend : Tendsto (fun n : ℕ => scalarDual μ X (n : ℝ)) atTop (𝓝 (objective μ Q0)) := by
        refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
          (Eventually.of_forall fun n => (hinge_measurable hmX (n : ℝ)).aestronglyMeasurable)
          (Eventually.of_forall fun n => ?_) (integrable_const (1 : ℝ)) ?_
        · filter_upwards [hnonpos] with ω hω
          have h1 : hinge X (n : ℝ) ω ≤ 1 := max_le zero_le_one (by
            have hm : (n : ℝ) * X ω ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hω
            linarith only [hm])
          have h0 : 0 ≤ hinge X (n : ℝ) ω := le_max_left _ _
          rw [Real.norm_of_nonneg h0]
          exact h1
        · filter_upwards [hnonpos] with ω hω
          rcases lt_or_eq_of_le hω with hlt | heq0
          · have hnz : ω ∉ Z := ne_of_lt hlt
            have hq0 : Q0 ω = 0 := by simp [Q0, hnz]
            rw [hq0]
            obtain ⟨N0, hN0⟩ := exists_nat_gt (1 / (-X ω))
            refine tendsto_const_nhds.congr' ?_
            refine eventually_atTop.mpr ⟨N0, fun n hn => ?_⟩
            have hpos : 0 < -X ω := neg_pos.mpr hlt
            have hdiv : 1 / (-X ω) < (n : ℝ) := hN0.trans_le (Nat.cast_le.mpr hn)
            have hmul : 1 < (n : ℝ) * (-X ω) := (div_lt_iff₀ hpos).mp hdiv
            have hle : 1 + (n : ℝ) * X ω ≤ 0 := by linarith only [hmul]
            symm
            exact max_eq_left hle
          · have hz : ω ∈ Z := heq0
            have hq1 : Q0 ω = 1 := by simp [Q0, hz]
            rw [hq1]
            exact tendsto_const_nhds.congr fun n => by simp [hinge, heq0]
      rw [← hval] at htend
      exact ge_of_tendsto htend (Eventually.of_forall fun n => ha ⟨n, Nat.cast_nonneg n, rfl⟩)
  have hvac : (∃ Q : Ω → ℝ, Box μ Q ∧ 0 < moment μ X Q) →
      ∃ ℓ : ℝ, 0 ≤ ℓ ∧ scalarDual μ X ℓ = primalValue μ X := by
    rintro ⟨Q, hQ, hm⟩
    exfalso
    have hle : moment μ X Q ≤ 0 := by
      refine integral_nonpos_of_ae ?_
      filter_upwards [hnonpos, hQ.2] with ω hωx hωq
      exact mul_nonpos_of_nonpos_of_nonneg hωx hωq.1
    exact (not_lt_of_ge hle) hm
  exact ⟨hGLB, hvac, hiff⟩

theorem main_proof {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (hmX : Measurable X) (hX : Integrable X μ) :
    IsLUB (primalValues μ X) (primalValue μ X) ∧
    IsGLB (scalarDualValues μ X) (primalValue μ X) ∧
    IsGLB (pointwiseDualValues μ X) (primalValue μ X) ∧
    ((∃ Q : Ω → ℝ, Box μ Q ∧ 0 < moment μ X Q) →
      ∃ ℓ : ℝ, 0 ≤ ℓ ∧ scalarDual μ X ℓ = primalValue μ X) ∧
    (X ≤ᵐ[μ] 0 → ∀ ℓ : ℝ,
      scalarDual μ X ℓ = primalValue μ X ↔ ∀ᵐ ω ∂μ, X ω = 0 ∨ 1 + ℓ * X ω ≤ 0) := by
  have hp : IsLUB (primalValues μ X) (primalValue μ X) := primal_isLUB hX
  by_cases hnonpos : X ≤ᵐ[μ] 0
  · obtain ⟨hGLB, hvac, hiff⟩ := nonpos_case hmX hX hp hnonpos
    exact ⟨hp, hGLB, pointwise_isGLB hmX hX hp hGLB, hvac, fun _ => hiff⟩
  · have hstrict : ∃ R : Ω → ℝ, Box μ R ∧ 0 < moment μ X R :=
      strict_of_not_nonpos hmX hX hnonpos
    obtain ⟨ℓ, hℓ, heq⟩ := attained_of_strict hmX hX hp hstrict
    have hGLB : IsGLB (scalarDualValues μ X) (primalValue μ X) := by
      refine ⟨?_, fun a ha => ?_⟩
      · rintro _ ⟨ℓ', hℓ', rfl⟩
        exact scalar_lower_bound hX hp hℓ'
      · rw [← heq]
        exact ha ⟨ℓ, hℓ, rfl⟩
    exact ⟨hp, hGLB, pointwise_isGLB hmX hX hp hGLB,
      fun _ => ⟨ℓ, hℓ, heq⟩, fun h => False.elim (hnonpos h)⟩

end MO395400Proof

/-- No duality gap via a supporting slope in the strictly feasible case and
dominated convergence when the moment function is almost surely nonpositive. -/
theorem OMA.solution : type_of% @OMA.S_mo_395400.main :=
  fun {_} _ μ _ X hmX hX => MO395400Proof.main_proof μ X hmX hX
