import OMAStatements.S_mo_303603

open OMA.S_mo_303603 MeasureTheory BoundedContinuousFunction Filter Topology

noncomputable def DU {X : Type} [TopologicalSpace X] [MeasurableSpace X] (U : Set (X →ᵇ ℝ))
    (μ ν : ProbabilityMeasure X) : ℝ :=
  sSup ((fun u : X →ᵇ ℝ => ∫ x, u x ∂(μ : Measure X) - ∫ x, u x ∂(ν : Measure X)) '' U)

def FU {X : Type} [TopologicalSpace X] (U : Set (X →ᵇ ℝ)) : Set (X × X →ᵇ ℝ) :=
  {f | ∃ u ∈ U, ∀ x y, f (x, y) = u x - u y}

lemma prod_int {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ ν : ProbabilityMeasure X) (u : X →ᵇ ℝ) :
    ∫ p, (u p.1 - u p.2) ∂((μ : Measure X).prod (ν : Measure X)) =
      ∫ x, u x ∂(μ : Measure X) - ∫ x, u x ∂(ν : Measure X) := by
  have h1 : Integrable (fun p : X × X => u p.1) ((μ : Measure X).prod (ν : Measure X)) :=
    (u.compContinuous ⟨Prod.fst, continuous_fst⟩).integrable _
  have h2 : Integrable (fun p : X × X => u p.2) ((μ : Measure X).prod (ν : Measure X)) :=
    (u.compContinuous ⟨Prod.snd, continuous_snd⟩).integrable _
  rw [integral_sub h1 h2, integral_fun_fst, integral_fun_snd]
  simp

lemma dF_FU {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (U : Set (X →ᵇ ℝ)) (μ ν : ProbabilityMeasure X) : dF (FU U) μ ν = DU U μ ν := by
  unfold dF DU
  congr 1
  ext r
  constructor
  · rintro ⟨f, ⟨u, hu, hf⟩, rfl⟩
    refine ⟨u, hu, ?_⟩
    have : ∫ p, f p ∂((μ : Measure X).prod (ν : Measure X)) =
        ∫ p, (u p.1 - u p.2) ∂((μ : Measure X).prod (ν : Measure X)) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun p => hf p.1 p.2
    simp only
    rw [this, prod_int]
  · rintro ⟨u, hu, rfl⟩
    refine ⟨(u.compContinuous ⟨Prod.fst, continuous_fst⟩) -
      (u.compContinuous ⟨Prod.snd, continuous_snd⟩), ⟨u, hu, fun x y => rfl⟩, ?_⟩
    simp only
    rw [← prod_int]
    rfl

lemma FTV_eq (X : Type) [MetricSpace X] : FTV X = FU {u : X →ᵇ ℝ | ‖u‖ ≤ 1} := rfl

lemma FBL_eq (X : Type) [MetricSpace X] :
    FBL X = FU {u : X →ᵇ ℝ | ‖u‖ ≤ 1 ∧ LipschitzWith 1 u} := by
  ext f
  constructor
  · rintro ⟨u, h1, h2, h3⟩
    exact ⟨u, ⟨h1, h2⟩, h3⟩
  · rintro ⟨u, ⟨h1, h2⟩, h3⟩
    exact ⟨u, h1, h2, h3⟩

lemma abs_int_le {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : ProbabilityMeasure X) (u : X →ᵇ ℝ) : |∫ x, u x ∂(μ : Measure X)| ≤ ‖u‖ := by
  have := norm_integral_le_of_norm_le_const (μ := (μ : Measure X)) (f := u) (C := ‖u‖)
    (Eventually.of_forall fun x => u.norm_coe_le_norm x)
  simpa using this

lemma int_smul {X : Type} [TopologicalSpace X] [MeasurableSpace X] (ρ : ProbabilityMeasure X)
    (g : X →ᵇ ℝ) (c : ℝ) :
    ∫ x, (c • g) x ∂(ρ : Measure X) = c * ∫ x, g x ∂(ρ : Measure X) := by
  simp [integral_const_mul]

section abstract

variable {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (U : Set (X →ᵇ ℝ)) (h0 : (0 : X →ᵇ ℝ) ∈ U) (hneg : ∀ u ∈ U, -u ∈ U) (hb : ∀ u ∈ U, ‖u‖ ≤ 1)

include hb in
lemma DU_bdd (μ ν : ProbabilityMeasure X) :
    BddAbove ((fun u : X →ᵇ ℝ => ∫ x, u x ∂(μ : Measure X) - ∫ x, u x ∂(ν : Measure X)) '' U) := by
  refine ⟨2, ?_⟩
  rintro r ⟨u, hu, rfl⟩
  have h1 := abs_int_le μ u
  have h2 := abs_int_le ν u
  have h3 := hb u hu
  have := (abs_le.mp h1).2
  have := (abs_le.mp h2).1
  simp only
  linarith

include hb in
lemma le_DU (μ ν : ProbabilityMeasure X) {u : X →ᵇ ℝ} (hu : u ∈ U) :
    ∫ x, u x ∂(μ : Measure X) - ∫ x, u x ∂(ν : Measure X) ≤ DU U μ ν :=
  le_csSup (DU_bdd U hb μ ν) ⟨u, hu, rfl⟩

include h0 hb in
lemma DU_nonneg (μ ν : ProbabilityMeasure X) : 0 ≤ DU U μ ν := by
  have := le_DU U hb μ ν h0
  simpa using this

include hneg hb in
lemma abs_le_DU (μ ν : ProbabilityMeasure X) {u : X →ᵇ ℝ} (hu : u ∈ U) :
    |∫ x, u x ∂(μ : Measure X) - ∫ x, u x ∂(ν : Measure X)| ≤ DU U μ ν := by
  have h1 := le_DU U hb μ ν hu
  have h2 := le_DU U hb μ ν (hneg u hu)
  have e1 : ∫ x, (-u) x ∂(μ : Measure X) = -∫ x, u x ∂(μ : Measure X) := by
    simp [integral_neg]
  have e2 : ∫ x, (-u) x ∂(ν : Measure X) = -∫ x, u x ∂(ν : Measure X) := by
    simp [integral_neg]
  rw [e1, e2] at h2
  rw [abs_le]
  constructor <;> linarith

include hneg hb h0 in
lemma DU_symm (μ ν : ProbabilityMeasure X) : DU U μ ν = DU U ν μ := by
  have key : ∀ μ ν : ProbabilityMeasure X, DU U μ ν ≤ DU U ν μ := by
    intro μ ν
    apply csSup_le (Set.Nonempty.image _ ⟨0, h0⟩)
    rintro r ⟨u, hu, rfl⟩
    have := le_DU U hb ν μ (hneg u hu)
    simp only [Pi.neg_apply, integral_neg, coe_neg] at this
    simp only
    linarith
  exact le_antisymm (key μ ν) (key ν μ)

include hb h0 in
lemma DU_triangle (μ ν ρ : ProbabilityMeasure X) : DU U μ ρ ≤ DU U μ ν + DU U ν ρ := by
  apply csSup_le (Set.Nonempty.image _ ⟨0, h0⟩)
  rintro r ⟨u, hu, rfl⟩
  have h1 := le_DU U hb μ ν hu
  have h2 := le_DU U hb ν ρ hu
  simp only
  linarith

include hneg hb in
lemma DU_zero_imp (μ ν : ProbabilityMeasure X) (h : DU U μ ν = 0) {u : X →ᵇ ℝ} (hu : u ∈ U) :
    ∫ x, u x ∂(μ : Measure X) = ∫ x, u x ∂(ν : Measure X) := by
  have := abs_le_DU U hneg hb μ ν hu
  rw [h] at this
  have := abs_nonneg (∫ x, u x ∂(μ : Measure X) - ∫ x, u x ∂(ν : Measure X))
  have h3 : |∫ x, u x ∂(μ : Measure X) - ∫ x, u x ∂(ν : Measure X)| = 0 := by linarith
  have := abs_eq_zero.mp h3
  linarith

end abstract


section more

variable {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (U : Set (X →ᵇ ℝ)) (h0 : (0 : X →ᵇ ℝ) ∈ U) (hneg : ∀ u ∈ U, -u ∈ U) (hb : ∀ u ∈ U, ‖u‖ ≤ 1)

include hneg hb in
lemma scale_bound (μ ν : ProbabilityMeasure X) (g : X →ᵇ ℝ) (c : ℝ) (hc : 0 < c)
    (hg : c⁻¹ • g ∈ U) :
    |∫ x, g x ∂(μ : Measure X) - ∫ x, g x ∂(ν : Measure X)| ≤ c * DU U μ ν := by
  have h := abs_le_DU U hneg hb μ ν hg
  rw [int_smul, int_smul, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hc)] at h
  calc _ = c * (c⁻¹ * |∫ x, g x ∂(μ : Measure X) - ∫ x, g x ∂(ν : Measure X)|) := by
        field_simp
    _ ≤ c * DU U μ ν := by gcongr

include hneg hb in
lemma int_tendsto (μ : ProbabilityMeasure X) (ν : ℕ → ProbabilityMeasure X)
    (hD : Tendsto (fun n => DU U μ (ν n)) atTop (𝓝 0)) (g : X →ᵇ ℝ) (c : ℝ) (hc : 0 < c)
    (hg : c⁻¹ • g ∈ U) :
    Tendsto (fun n => ∫ x, g x ∂(ν n : Measure X)) atTop (𝓝 (∫ x, g x ∂(μ : Measure X))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) (by simpa using hD.const_mul c)
  rw [Real.dist_eq, abs_sub_comm]
  exact scale_bound U hneg hb μ (ν n) g c hc hg

include h0 hneg hb in
lemma metric_of_DU
    (hsep : ∀ μ ν : ProbabilityMeasure X,
      (∀ u ∈ U, ∫ x, u x ∂(μ : Measure X) = ∫ x, u x ∂(ν : Measure X)) → μ = ν) :
    IsMetricOn (DU U : ProbabilityMeasure X → ProbabilityMeasure X → ℝ) := by
  refine ⟨DU_nonneg U h0 hb, DU_symm U h0 hneg hb, ?_, DU_triangle U h0 hb⟩
  intro a b
  constructor
  · intro h
    exact hsep a b (fun u hu => DU_zero_imp U hneg hb a b h hu)
  · rintro rfl
    apply le_antisymm _ (DU_nonneg U h0 hb a a)
    apply csSup_le (Set.Nonempty.image _ ⟨0, h0⟩)
    rintro r ⟨u, hu, rfl⟩
    simp

end more


section concrete

lemma tv_scale {X : Type} [MetricSpace X] (g : X →ᵇ ℝ) : ∃ c : ℝ, 0 < c ∧ c⁻¹ • g ∈ {u : X →ᵇ ℝ | ‖u‖ ≤ 1} := by
  refine ⟨‖g‖ + 1, by positivity, ?_⟩
  show ‖(‖g‖ + 1)⁻¹ • g‖ ≤ 1
  rw [norm_smul, norm_inv, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
  linarith

lemma bl_scale {X : Type} [MetricSpace X] (g : X →ᵇ ℝ) (L : NNReal) (hL : LipschitzWith L g) :
    ∃ c : ℝ, 0 < c ∧ c⁻¹ • g ∈ {u : X →ᵇ ℝ | ‖u‖ ≤ 1 ∧ LipschitzWith 1 u} := by
  have hc : 0 < ‖g‖ + L + 1 := by positivity
  refine ⟨‖g‖ + L + 1, hc, ?_⟩
  show ‖(‖g‖ + L + 1)⁻¹ • g‖ ≤ 1 ∧ LipschitzWith 1 ⇑((‖g‖ + L + 1)⁻¹ • g)
  constructor
  · rw [norm_smul, norm_inv, Real.norm_of_nonneg hc.le, inv_mul_le_iff₀ hc]
    have : (0 : ℝ) ≤ L := L.coe_nonneg
    linarith
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    have h1 := hL.dist_le_mul x y
    have hL0 : (L : ℝ) ≤ ‖g‖ + L + 1 := by
      have := norm_nonneg g
      linarith
    have e : dist (((‖g‖ + L + 1)⁻¹ • g) x) (((‖g‖ + L + 1)⁻¹ • g) y) =
        (‖g‖ + L + 1)⁻¹ * dist (g x) (g y) := by
      simp only [coe_smul, smul_eq_mul, Real.dist_eq, ← mul_sub, abs_mul,
        abs_of_pos (inv_pos.2 hc)]
    rw [e, NNReal.coe_one, one_mul, inv_mul_le_iff₀ hc]
    calc dist (g x) (g y) ≤ L * dist x y := h1
      _ ≤ (‖g‖ + L + 1) * dist x y := by gcongr

lemma int_dist_le {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (ρ : ProbabilityMeasure X) (u y : X →ᵇ ℝ) :
    |∫ x, u x ∂(ρ : Measure X) - ∫ x, y x ∂(ρ : Measure X)| ≤ dist u y := by
  rw [← integral_sub (u.integrable _) (y.integrable _), dist_eq_norm]
  have := abs_int_le ρ (u - y)
  simpa using this

lemma tv_mem0 {X : Type} [MetricSpace X] : (0 : X →ᵇ ℝ) ∈ {u : X →ᵇ ℝ | ‖u‖ ≤ 1} := by
  show ‖(0 : X →ᵇ ℝ)‖ ≤ 1
  simp

lemma tv_neg {X : Type} [MetricSpace X] : ∀ u ∈ {u : X →ᵇ ℝ | ‖u‖ ≤ 1}, -u ∈ {u : X →ᵇ ℝ | ‖u‖ ≤ 1} := by
  intro u hu
  show ‖-u‖ ≤ 1
  rw [norm_neg]
  exact hu

lemma tv_b {X : Type} [MetricSpace X] : ∀ u ∈ {u : X →ᵇ ℝ | ‖u‖ ≤ 1}, ‖u‖ ≤ 1 := fun _ hu => hu

lemma bl_mem0 {X : Type} [MetricSpace X] : (0 : X →ᵇ ℝ) ∈ {u : X →ᵇ ℝ | ‖u‖ ≤ 1 ∧ LipschitzWith 1 u} := by
  show ‖(0 : X →ᵇ ℝ)‖ ≤ 1 ∧ LipschitzWith 1 ⇑(0 : X →ᵇ ℝ)
  refine ⟨by simp, ?_⟩
  exact LipschitzWith.of_dist_le_mul fun x y => by simp

lemma bl_neg {X : Type} [MetricSpace X] : ∀ u ∈ {u : X →ᵇ ℝ | ‖u‖ ≤ 1 ∧ LipschitzWith 1 u},
    -u ∈ {u : X →ᵇ ℝ | ‖u‖ ≤ 1 ∧ LipschitzWith 1 u} := by
  intro u hu
  obtain ⟨h1, h2⟩ := hu
  show ‖-u‖ ≤ 1 ∧ LipschitzWith 1 ⇑(-u)
  refine ⟨by rw [norm_neg]; exact h1, ?_⟩
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have := h2.dist_le_mul x y
  simpa [dist_neg_neg] using this

lemma bl_b {X : Type} [MetricSpace X] :
    ∀ u ∈ {u : X →ᵇ ℝ | ‖u‖ ≤ 1 ∧ LipschitzWith 1 u}, ‖u‖ ≤ 1 := fun _ hu => hu.1

lemma tv_sep {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (μ ν : ProbabilityMeasure X)
    (h : ∀ u ∈ {u : X →ᵇ ℝ | ‖u‖ ≤ 1},
      ∫ x, u x ∂(μ : Measure X) = ∫ x, u x ∂(ν : Measure X)) : μ = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  obtain ⟨c, hc, hg⟩ := tv_scale g
  have := h _ hg
  rw [int_smul, int_smul] at this
  exact mul_left_cancel₀ (inv_pos.2 hc).ne' this

lemma bl_sep {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (μ ν : ProbabilityMeasure X)
    (h : ∀ u ∈ {u : X →ᵇ ℝ | ‖u‖ ≤ 1 ∧ LipschitzWith 1 u},
      ∫ x, u x ∂(μ : Measure X) = ∫ x, u x ∂(ν : Measure X)) : μ = ν := by
  have key : Tendsto (fun _ : ℕ => ν) atTop (𝓝 μ) := by
    rw [tendsto_iff_forall_lipschitz_integral_tendsto]
    intro f hfb ⟨L, hL⟩
    obtain ⟨C, hC⟩ := hfb
    let g : X →ᵇ ℝ := ⟨⟨f, hL.continuous⟩, ⟨C, hC⟩⟩
    obtain ⟨c, hc, hg⟩ := bl_scale g L hL
    have := h _ hg
    rw [int_smul, int_smul] at this
    have h2 := mul_left_cancel₀ (inv_pos.2 hc).ne' this
    have h3 : ∫ x, f x ∂(ν : Measure X) = ∫ x, f x ∂(μ : Measure X) := h2.symm
    simp only [h3]
    exact tendsto_const_nhds
  exact (tendsto_nhds_unique tendsto_const_nhds key).symm

lemma bl_weak_to_zero {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (μ : ProbabilityMeasure X) (ν : ℕ → ProbabilityMeasure X)
    (hw : Tendsto ν atTop (𝓝 μ)) :
    Tendsto (fun n => DU {u : X →ᵇ ℝ | ‖u‖ ≤ 1 ∧ LipschitzWith 1 u} μ (ν n)) atTop (𝓝 0) := by
  set UBL : Set (X →ᵇ ℝ) := {u : X →ᵇ ℝ | ‖u‖ ≤ 1 ∧ LipschitzWith 1 u} with hUBL
  have hcomp : IsCompact (closure UBL) := by
    apply BoundedContinuousFunction.arzela_ascoli (Set.Icc (-1 : ℝ) 1) isCompact_Icc
    · intro f x hf
      have h1 := (f.norm_coe_le_norm x).trans hf.1
      rw [Real.norm_eq_abs] at h1
      exact abs_le.mp h1
    · exact (LipschitzWith.uniformEquicontinuous (fun f : UBL => (f : X → ℝ)) 1
        (fun f => f.2.2)).equicontinuous
  have htb : TotallyBounded UBL := hcomp.totallyBounded.subset subset_closure
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at hw
  rw [tendsto_order]
  constructor
  · intro a ha
    exact Eventually.of_forall fun n => lt_of_lt_of_le ha (DU_nonneg UBL bl_mem0 bl_b μ (ν n))
  · intro a ha
    have hδ : 0 < a / 4 := by positivity
    obtain ⟨t, ht, hsub⟩ := Metric.totallyBounded_iff.1 htb (a / 4) hδ
    have hev : ∀ᶠ n in atTop, ∀ y ∈ t,
        dist (∫ x, y x ∂(ν n : Measure X)) (∫ x, y x ∂(μ : Measure X)) < a / 4 := by
      rw [eventually_all_finite ht]
      intro y _
      exact Metric.tendsto_nhds.1 (hw y) (a / 4) hδ
    filter_upwards [hev] with n hn
    have : DU UBL μ (ν n) ≤ 3 * (a / 4) := by
      apply csSup_le (Set.Nonempty.image _ ⟨0, bl_mem0⟩)
      rintro r ⟨u, hu, rfl⟩
      obtain ⟨y, hy, hyu⟩ := Set.mem_iUnion₂.1 (hsub hu)
      have e1 := int_dist_le μ u y
      have e2 := int_dist_le (ν n) u y
      have e3 := hn y hy
      rw [Real.dist_eq] at e3
      have hu' : dist u y < a / 4 := hyu
      have := (abs_le.mp e1).2
      have := (abs_le.mp e2).1
      have := (abs_lt.mp e3).1
      have := (abs_lt.mp e3).2
      simp only
      linarith
    linarith

end concrete

theorem OMA.solution : type_of% @OMA.S_mo_303603.main := by
  intro X _ _ _ _
  have eTV : dF (FTV X) = DU {u : X →ᵇ ℝ | ‖u‖ ≤ 1} := by
    funext μ ν
    rw [FTV_eq, dF_FU]
  have eBL : dF (FBL X) = DU {u : X →ᵇ ℝ | ‖u‖ ≤ 1 ∧ LipschitzWith 1 u} := by
    funext μ ν
    rw [FBL_eq, dF_FU]
  have mTV : IsMetricOn (dF (FTV X)) := by
    rw [eTV]
    exact metric_of_DU _ tv_mem0 tv_neg tv_b tv_sep
  have mBL : IsMetricOn (dF (FBL X)) := by
    rw [eBL]
    exact metric_of_DU _ bl_mem0 bl_neg bl_b bl_sep
  have wTV : ∀ (μ : ProbabilityMeasure X) (ν : ℕ → ProbabilityMeasure X),
      Tendsto (fun n => dF (FTV X) μ (ν n)) atTop (𝓝 0) → Tendsto ν atTop (𝓝 μ) := by
    intro μ ν hD
    rw [eTV] at hD
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro g
    obtain ⟨c, hc, hg⟩ := tv_scale g
    exact int_tendsto _ tv_neg tv_b μ ν hD g c hc hg
  have wBL : ∀ (μ : ProbabilityMeasure X) (ν : ℕ → ProbabilityMeasure X),
      Tendsto (fun n => dF (FBL X) μ (ν n)) atTop (𝓝 0) ↔ Tendsto ν atTop (𝓝 μ) := by
    intro μ ν
    rw [eBL]
    constructor
    · intro hD
      rw [tendsto_iff_forall_lipschitz_integral_tendsto]
      intro f hfb ⟨L, hL⟩
      obtain ⟨C, hC⟩ := hfb
      let g : X →ᵇ ℝ := ⟨⟨f, hL.continuous⟩, ⟨C, hC⟩⟩
      obtain ⟨c, hc, hg⟩ := bl_scale g L hL
      exact int_tendsto _ bl_neg bl_b μ ν hD g c hc hg
    · exact bl_weak_to_zero μ ν
  refine ⟨mTV, mBL, wTV, wBL, fun μ => ?_⟩
  refine ⟨(mTV.2.2.1 μ μ).2 rfl, (mBL.2.2.1 μ μ).2 rfl, fun ν hne => ⟨?_, ?_⟩⟩
  · exact lt_of_le_of_ne (mTV.1 μ ν) fun h => hne ((mTV.2.2.1 μ ν).1 h.symm).symm
  · exact lt_of_le_of_ne (mBL.1 μ ν) fun h => hne ((mBL.2.2.1 μ ν).1 h.symm).symm
