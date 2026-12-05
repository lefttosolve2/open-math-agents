import OMAStatements.S_mo_304896

open MeasureTheory Set Filter Topology

namespace OMA.MO304896

noncomputable def cl (s : ℝ) : ℝ := max 0 (min 1 s)

lemma cl_nonneg (s : ℝ) : 0 ≤ cl s := le_max_left _ _
lemma cl_le_one (s : ℝ) : cl s ≤ 1 := max_le zero_le_one (min_le_left _ _)
lemma cl_eq {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : cl s = s := by
  unfold cl; rw [min_eq_right h1, max_eq_right h0]
lemma continuous_cl : Continuous cl := by
  unfold cl; fun_prop

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

noncomputable def mix (s : ℝ) (x y : X) : ProbabilityMeasure X :=
  ⟨ENNReal.ofReal (cl s) • Measure.dirac x + ENNReal.ofReal (1 - cl s) • Measure.dirac y, by
    constructor
    simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (cl_nonneg s) (by linarith [cl_le_one s])]
    simp⟩

lemma integral_mix (s : ℝ) (x y : X) (g : X → ℝ) :
    ∫ z, g z ∂((mix s x y : ProbabilityMeasure X) : Measure X)
      = cl s * g x + (1 - cl s) * g y := by
  show ∫ z, g z ∂(ENNReal.ofReal (cl s) • Measure.dirac x
      + ENNReal.ofReal (1 - cl s) • Measure.dirac y) = _
  rw [integral_add_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal (cl_nonneg s),
    ENNReal.toReal_ofReal (by linarith [cl_le_one s])]
  · simp
  · exact (integrable_dirac (by simp)).smul_measure (by simp)
  · exact (integrable_dirac (by simp)).smul_measure (by simp)

lemma mix_tendsto {t : ℕ → ℝ} {x y : ℕ → X} {s : ℝ} {p q : X}
    (h : ∀ g : BoundedContinuousFunction X ℝ, Tendsto (fun n => cl (t n) * g (x n)
      + (1 - cl (t n)) * g (y n)) atTop (𝓝 (cl s * g p + (1 - cl s) * g q))) :
    Tendsto (fun n => mix (t n) (x n) (y n)) atTop (𝓝 (mix s p q)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro g
  simp only [integral_mix]
  exact h g

lemma H (u v : ℝ) (h : (u < 0 ∧ 0 ≤ v) ∨ (0 < u ∧ v < 0)) :
    0 ≤ u / (u - v) ∧ u / (u - v) ≤ 1 ∧
      u / (u - v) * v + (1 - u / (u - v)) * u = 0 ∧
      |1 - u / (u - v)| ≤ |v| / |u| := by
  have hd : u - v ≠ 0 := by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> intro h3 <;> linarith
  have e : 1 - u / (u - v) = -v / (u - v) := by field_simp; ring
  have ht : u / (u - v) * (u - v) = u := div_mul_cancel₀ u hd
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact div_nonneg_of_nonpos h1.le (by linarith)
    · exact div_nonneg h1.le (by linarith)
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [div_le_one_of_neg (by linarith)]; linarith
    · rw [div_le_one (by linarith)]; linarith
  · field_simp; ring
  · rw [e, abs_div, abs_neg]
    apply div_le_div_of_nonneg_left (abs_nonneg _) (by rw [abs_pos]; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith)
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_neg h1, abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos h1, abs_of_pos (by linarith)]; linarith


def Z (f : X → ℝ) : Set (ProbabilityMeasure X) := {μ | ∫ x, f x ∂(μ : Measure X) = 0}

omit [MetricSpace X] [BorelSpace X] in
lemma Z_neg (f : X → ℝ) : Z (fun x => -f x) = Z f := by
  ext μ; simp [Z, integral_neg]

lemma mix_mem {f : X → ℝ} {s : ℝ} {x y : X} :
    mix s x y ∈ Z f ↔ cl s * f x + (1 - cl s) * f y = 0 := by
  change ∫ z, f z ∂((mix s x y : ProbabilityMeasure X) : Measure X) = 0 ↔ _
  rw [integral_mix]

lemma lim_mem {f : X → ℝ} (hZ : IsClosed (Z f)) {t : ℕ → ℝ} {x y : ℕ → X} {s : ℝ} {p q : X}
    (h : ∀ g : BoundedContinuousFunction X ℝ, Tendsto (fun n => cl (t n) * g (x n)
      + (1 - cl (t n)) * g (y n)) atTop (𝓝 (cl s * g p + (1 - cl s) * g q)))
    (hm : ∀ᶠ n in atTop, cl (t n) * f (x n) + (1 - cl (t n)) * f (y n) = 0) :
    cl s * f p + (1 - cl s) * f q = 0 :=
  mix_mem.1 (hZ.mem_of_tendsto (mix_tendsto h) (hm.mono fun _ hn => mix_mem.2 hn))

lemma zero_closed {f : X → ℝ} (hZ : IsClosed (Z f)) : IsClosed {x | f x = 0} := by
  refine isClosed_of_closure_subset fun p hp => ?_
  obtain ⟨x, hx, hxp⟩ := mem_closure_iff_seq_limit.1 hp
  have := lim_mem (f := f) hZ (t := fun _ => 1) (x := x) (y := x) (s := 1) (p := p) (q := p)
    (fun g => by
      have := (g.continuous.tendsto p).comp hxp
      simpa [cl_eq zero_le_one le_rfl, Function.comp_def] using this)
    (Eventually.of_forall fun n => by simpa [cl_eq zero_le_one le_rfl] using hx n)
  simpa [cl_eq zero_le_one le_rfl] using this

lemma K_pos {f : X → ℝ} (hZ : IsClosed (Z f)) {a : X} (ha : f a < 0) {x : ℕ → X} {p : X}
    (hx : Tendsto x atTop (𝓝 p)) {c : ℝ} (hc : Tendsto (fun n => f (x n)) atTop (𝓝 c))
    (hcpos : 0 < c) : f p = c := by
  set t : ℕ → ℝ := fun n => f a / (f a - f (x n))
  set s : ℝ := f a / (f a - c)
  have hs := H (f a) c (Or.inl ⟨ha, hcpos.le⟩)
  have hcs : cl s = s := cl_eq hs.1 hs.2.1
  have hev : ∀ᶠ n in atTop, 0 < f (x n) := hc.eventually (lt_mem_nhds hcpos)
  have ht : Tendsto t atTop (𝓝 s) :=
    tendsto_const_nhds.div (tendsto_const_nhds.sub hc) (by linarith)
  have hclt : Tendsto (fun n => cl (t n)) atTop (𝓝 (cl s)) :=
    (continuous_cl.tendsto s).comp ht
  have key := lim_mem (f := f) hZ (t := t) (x := x) (y := fun _ => a) (s := s) (p := p) (q := a)
    (fun g => (hclt.mul ((g.continuous.tendsto p).comp hx)).add
      ((tendsto_const_nhds.sub hclt).mul tendsto_const_nhds))
    (hev.mono fun n hn => by
      have h := H (f a) (f (x n)) (Or.inl ⟨ha, hn.le⟩)
      simp only [t]
      rw [cl_eq h.1 h.2.1]; exact h.2.2.1)
  rw [hcs] at key
  have e : s * (f a - c) = f a := div_mul_cancel₀ _ (by linarith)
  have hs0 : s ≠ 0 := by
    intro h0; rw [h0] at e; linarith
  have : s * (f p - c) = 0 := by nlinarith
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hs0
  · linarith

lemma K_zero {f : X → ℝ} (hZ : IsClosed (Z f)) {a b : X} (ha : f a < 0) (hb : 0 < f b)
    {x : ℕ → X} {p : X} (hx : Tendsto x atTop (𝓝 p))
    (hc : Tendsto (fun n => f (x n)) atTop (𝓝 0)) : f p = 0 := by
  classical
  set y : ℕ → X := fun n => if 0 ≤ f (x n) then a else b
  set t : ℕ → ℝ := fun n => f (y n) / (f (y n) - f (x n))
  have Hn : ∀ n, (f (y n) < 0 ∧ 0 ≤ f (x n)) ∨ (0 < f (y n) ∧ f (x n) < 0) := by
    intro n
    by_cases h : 0 ≤ f (x n)
    · left; simp only [y, if_pos h]; exact ⟨ha, h⟩
    · right; simp only [y, if_neg h]; exact ⟨hb, lt_of_not_ge h⟩
  set m : ℝ := min (-f a) (f b)
  have hm : 0 < m := lt_min (by linarith) hb
  have hym : ∀ n, m ≤ |f (y n)| := by
    intro n
    rcases Hn n with ⟨h1, _⟩ | ⟨h1, _⟩
    · have : f (y n) = f a := by
        by_contra hne
        have h0 : ¬ 0 ≤ f (x n) := fun h => hne (by simp only [y, if_pos h])
        have : f (y n) = f b := by simp only [y, if_neg h0]
        rw [this] at h1; linarith
      rw [this, abs_of_neg ha]; exact min_le_left _ _
    · have : f (y n) = f b := by
        by_contra hne
        have h0 : 0 ≤ f (x n) := by
          by_contra h; exact hne (by simp only [y, if_neg h])
        have : f (y n) = f a := by simp only [y, if_pos h0]
        rw [this] at h1; linarith
      rw [this, abs_of_pos hb]; exact min_le_right _ _
  have hcl : ∀ n, cl (t n) = t n := fun n => cl_eq (H _ _ (Hn n)).1 (H _ _ (Hn n)).2.1
  have he : Tendsto (fun n => 1 - cl (t n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n => |f (x n)| / m)
    · intro n
      rw [hcl, Real.norm_eq_abs]
      refine (H _ _ (Hn n)).2.2.2.trans ?_
      exact div_le_div_of_nonneg_left (abs_nonneg _) hm (hym n)
    · simpa using (hc.abs).div_const m
  have key := lim_mem (f := f) hZ (t := t) (x := x) (y := y) (s := 1) (p := p) (q := p)
    (fun g => by
      have hb' : IsBoundedUnder (· ≤ ·) atTop ((‖·‖) ∘ fun n => g (y n)) :=
        isBoundedUnder_of ⟨‖g‖, fun n => g.norm_coe_le_norm _⟩
      have h1 := ((tendsto_const_nhds (x := (1:ℝ))).sub he).mul ((g.continuous.tendsto p).comp hx)
      have h2 := he.zero_mul_isBoundedUnder_le hb'
      have h3 := h1.add h2
      rw [cl_eq zero_le_one le_rfl]
      simp only [sub_zero, one_mul, add_zero, sub_self, zero_mul] at h3 ⊢
      refine h3.congr fun n => ?_
      simp only [Function.comp_apply]; ring)
    (Eventually.of_forall fun n => by rw [hcl]; exact (H _ _ (Hn n)).2.2.1)
  rw [cl_eq zero_le_one le_rfl] at key
  linarith

lemma K_main {f : X → ℝ} (hZ : IsClosed (Z f)) {a b : X} (ha : f a < 0) (hb : 0 < f b)
    {x : ℕ → X} {p : X} (hx : Tendsto x atTop (𝓝 p)) {c : ℝ}
    (hc : Tendsto (fun n => f (x n)) atTop (𝓝 c)) : f p = c := by
  rcases lt_trichotomy c 0 with h | h | h
  · have hZ' : IsClosed (Z fun x => -f x) := by rw [Z_neg]; exact hZ
    have := K_pos hZ' (a := b) (by simpa using hb) hx hc.neg (by linarith)
    linarith
  · subst h; exact K_zero hZ ha hb hx hc
  · exact K_pos hZ ha hx hc h

lemma cont_of {f : X → ℝ} (hZ : IsClosed (Z f)) {a b : X} (ha : f a < 0) (hb : 0 < f b)
    {B : ℝ} (hB : ∀ x, |f x| ≤ B) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨c, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded (Metric.isBounded_closedBall
    (x := (0:ℝ)) (r := B)) (x := fun n => f (ns n))
    (fun n => by simpa [Metric.mem_closedBall, Real.dist_eq] using hB (ns n))
  have := K_main hZ ha hb (hns.comp hφ.tendsto_atTop) (x := ns ∘ φ) hlim
  exact ⟨φ, by rw [this]; exact hlim⟩

lemma closed_of_nonneg {f : X → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B)
    (h0 : ∀ x, 0 ≤ f x) (hzc : IsClosed {x | f x = 0}) : IsClosed (Z f) := by
  have hU : IsOpen {x | f x = 0}ᶜ := hzc.isOpen_compl
  have eq : ∀ μ : ProbabilityMeasure X, μ ∈ Z f ↔ (μ : Measure X) {x | f x = 0}ᶜ = 0 := by
    intro μ
    change ∫ x, f x ∂(μ : Measure X) = 0 ↔ _
    rw [integral_eq_zero_iff_of_nonneg (fun x => h0 x)
      (Integrable.of_bound hf.aestronglyMeasurable B
        (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hB x)), EventuallyEq,
      ae_iff]
    rfl
  refine isClosed_of_closure_subset fun μ hμ => ?_
  rw [mem_closure_iff_clusterPt] at hμ
  have : NeBot (𝓝 μ ⊓ 𝓟 (Z f)) := hμ
  have hle := ProbabilityMeasure.le_liminf_measure_open_of_tendsto
    (L := 𝓝 μ ⊓ 𝓟 (Z f)) (μs := id) (tendsto_id.mono_left inf_le_left) hU
  have hev : ∀ᶠ ν in 𝓝 μ ⊓ 𝓟 (Z f), ((id ν : ProbabilityMeasure X) : Measure X)
      {x | f x = 0}ᶜ = 0 :=
    (show ∀ᶠ ν in 𝓝 μ ⊓ 𝓟 (Z f), ν ∈ Z f from mem_inf_of_right (mem_principal_self _)).mono fun ν hν => (eq ν).1 hν
  rw [liminf_congr hev, liminf_const] at hle
  exact (eq μ).2 (le_antisymm hle bot_le)

end OMA.MO304896

theorem OMA.solution : type_of% @OMA.S_mo_304896.main := by
  intro X _ _ _ _ f hf ⟨B, hB⟩
  change IsClosed (OMA.MO304896.Z f) ↔ _
  constructor
  · intro hZ
    by_cases hneg : ∃ a, f a < 0
    · by_cases hpos : ∃ b, 0 < f b
      · obtain ⟨a, ha⟩ := hneg
        obtain ⟨b, hb⟩ := hpos
        exact Or.inl (OMA.MO304896.cont_of hZ ha hb hB)
      · push_neg at hpos
        exact Or.inr ⟨Or.inr hpos, OMA.MO304896.zero_closed hZ⟩
    · push_neg at hneg
      exact Or.inr ⟨Or.inl hneg, OMA.MO304896.zero_closed hZ⟩
  · rintro (hc | ⟨hs | hs, hzc⟩)
    · exact isClosed_eq (MeasureTheory.ProbabilityMeasure.continuous_integral_boundedContinuousFunction
        (BoundedContinuousFunction.mkOfCompact ⟨f, hc⟩)) continuous_const
    · exact OMA.MO304896.closed_of_nonneg hf hB hs hzc
    · rw [← OMA.MO304896.Z_neg]
      exact OMA.MO304896.closed_of_nonneg hf.neg (B := B) (fun x => by simpa using hB x)
        (fun x => by linarith [hs x]) (by simpa using hzc)
