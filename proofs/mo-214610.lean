import OMAStatements.S_mo_214610
import Mathlib

namespace OMA.MO214610

open MeasureTheory ProbabilityTheory Filter Topology OMA.S_mo_214610

/-- the counterexample roof -/
noncomputable def fB : (ℕ → Fin 2) → ℝ := fun a => ((a 0 : ℕ) : ℝ) + 1

lemma shift_iterate_apply {k : ℕ} (n : ℕ) (a : ℕ → Fin k) (j : ℕ) :
    (shift^[n] a) j = a (j + n) := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    simp only [shift]
    congr 1

lemma birkhoffS_fB (n : ℕ) (a : ℕ → Fin 2) :
    birkhoffS fB n a = ((∑ i ∈ Finset.range n, ((a i : ℕ) + 1) : ℕ) : ℝ) := by
  unfold birkhoffS fB
  push_cast
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [shift_iterate_apply, zero_add]

lemma fract_timeOne (p : (ℕ → Fin 2) × ℝ) :
    Int.fract (timeOne fB p).2 = Int.fract p.2 := by
  unfold timeOne
  split_ifs with h
  · simp only
    rw [birkhoffS_fB]
    have : p.2 + 1 - ((∑ i ∈ Finset.range (Nat.find h), ((p.1 i : ℕ) + 1) : ℕ) : ℝ)
        = p.2 + (((1 : ℤ) - ((∑ i ∈ Finset.range (Nat.find h), ((p.1 i : ℕ) + 1) : ℕ) : ℤ) : ℤ) : ℝ) := by
      push_cast; ring
    rw [this, Int.fract_add_intCast]
  · rfl

def halfSet : Set ((ℕ → Fin 2) × ℝ) := {p | Int.fract p.2 < 1 / 2}

lemma measurableSet_halfSet : MeasurableSet halfSet :=
  measurableSet_lt (measurable_fract.comp measurable_snd) measurable_const

lemma preimage_halfSet : timeOne fB ⁻¹' halfSet = halfSet := by
  ext p
  simp [halfSet, fract_timeOne]

lemma fB_ge_one (a : ℕ → Fin 2) : 1 ≤ fB a := by
  unfold fB
  have : (0 : ℝ) ≤ ((a 0 : ℕ) : ℝ) := Nat.cast_nonneg _
  linarith

lemma measure_halfSet_pos (μ : Measure (ℕ → Fin 2)) [IsProbabilityMeasure μ] :
    suspMeasure μ fB halfSet ≠ 0 := by
  unfold suspMeasure
  rw [Measure.restrict_apply measurableSet_halfSet]
  have hsub : (Set.univ : Set (ℕ → Fin 2)) ×ˢ Set.Ico (0 : ℝ) (1 / 2) ⊆ halfSet ∩ suspSet fB := by
    rintro ⟨a, t⟩ ⟨-, ht0, ht1⟩
    refine ⟨?_, ht0, ?_⟩
    · show Int.fract t < 1 / 2
      rw [Int.fract_eq_self.2 ⟨ht0, by linarith⟩]
      exact ht1
    · have := fB_ge_one a
      show t ≤ fB a
      linarith
  intro h0
  have := measure_mono (μ := μ.prod volume) hsub
  rw [h0, Measure.prod_prod, Real.volume_Ico, measure_univ] at this
  norm_num at this

lemma measure_halfSet_compl_pos (μ : Measure (ℕ → Fin 2)) [IsProbabilityMeasure μ] :
    suspMeasure μ fB halfSetᶜ ≠ 0 := by
  unfold suspMeasure
  rw [Measure.restrict_apply measurableSet_halfSet.compl]
  have hsub : (Set.univ : Set (ℕ → Fin 2)) ×ˢ Set.Ico (1 / 2 : ℝ) 1 ⊆ halfSetᶜ ∩ suspSet fB := by
    rintro ⟨a, t⟩ ⟨-, ht0, ht1⟩
    refine ⟨?_, by show 0 ≤ t; linarith, ?_⟩
    · show ¬ (Int.fract t < 1 / 2)
      rw [Int.fract_eq_self.2 ⟨by linarith, ht1⟩]
      linarith
    · have := fB_ge_one a
      show t ≤ fB a
      linarith
  intro h0
  have := measure_mono (μ := μ.prod volume) hsub
  rw [h0, Measure.prod_prod, Real.volume_Ico, measure_univ] at this
  norm_num at this

lemma not_preErgodic (μ : Measure (ℕ → Fin 2)) [IsProbabilityMeasure μ] :
    ¬ PreErgodic (timeOne fB) (suspMeasure μ fB) := by
  intro h
  have h1 := h.aeconst_set measurableSet_halfSet preimage_halfSet
  rw [Filter.eventuallyConst_set'] at h1
  rcases h1 with h1 | h1
  · exact measure_halfSet_pos μ (ae_eq_empty.1 h1)
  · exact measure_halfSet_compl_pos μ (ae_eq_univ.1 h1)


/-- the parameter `√2 - 1` -/
noncomputable def p0 : ℝ := Real.sqrt 2 - 1

lemma p0_pos : 0 < p0 := by
  unfold p0
  have : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

lemma p0_lt_one : p0 < 1 := by
  unfold p0
  have : Real.sqrt 2 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- the one-coordinate law -/
noncomputable def ν : Measure (Fin 2) :=
  ENNReal.ofReal p0 • Measure.dirac 1 + ENNReal.ofReal (1 - p0) • Measure.dirac 0

instance : IsProbabilityMeasure ν := by
  constructor
  simp only [ν, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add p0_pos.le (by linarith [p0_lt_one])]
  simp

/-- the Bernoulli measure -/
noncomputable def μB : Measure (ℕ → Fin 2) := Measure.infinitePi (fun _ : ℕ => ν)

instance : IsProbabilityMeasure μB := by
  unfold μB; infer_instance

lemma measurable_shift : Measurable (shift : (ℕ → Fin 2) → (ℕ → Fin 2)) :=
  measurable_pi_lambda _ (fun n => measurable_pi_apply (n + 1))

lemma map_shift : Measure.map shift μB = μB := by
  unfold μB
  refine Measure.eq_infinitePi _ (fun s t ht => ?_)
  rw [Measure.map_apply measurable_shift (MeasurableSet.pi s.countable_toSet (fun i _ => ht i))]
  have hpre : shift ⁻¹' (Set.pi (↑s) t)
      = Set.pi (↑(s.map ⟨Nat.succ, Nat.succ_injective⟩)) (fun i => t (i - 1)) := by
    ext a
    simp [shift, Set.mem_pi]
  rw [hpre, Measure.infinitePi_pi _ (fun i _ => ht _), Finset.prod_map]
  simp

lemma mp_shift : MeasurePreserving shift μB μB := ⟨measurable_shift, map_shift⟩

lemma preimage_iterate_eq {α : Type*} (g : α → α) (A : Set α) (h : g ⁻¹' A = A) (n : ℕ) :
    (g^[n]) ⁻¹' A = A := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ, Set.preimage_comp, ih, h]

lemma preErgodic_shift : PreErgodic shift μB := by
  refine ⟨fun A hA hinv => ?_⟩
  let s : ℕ → MeasurableSpace (ℕ → Fin 2) :=
    fun i => MeasurableSpace.comap (fun a : ℕ → Fin 2 => a i) inferInstance
  have h_le : ∀ n, s n ≤ MeasurableSpace.pi := fun n =>
    measurable_iff_comap_le.1 (measurable_pi_apply n)
  have h_indep : iIndep s μB := by
    have := iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ => (id : Fin 2 → Fin 2))
      (fun _ => measurable_id)
    exact (iIndepFun_iff_iIndep _ _ _).1 this
  have ht : MeasurableSet[limsup s atTop] A := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    refine MeasurableSpace.measurableSet_iInf.2 (fun n => ?_)
    have hm : @Measurable _ _ (⨆ i ≥ n, s i) MeasurableSpace.pi (shift^[n]) := by
      refine @measurable_pi_iff _ _ _ (⨆ i ≥ n, s i) _ _ |>.2 (fun j => ?_)
      have : (fun x : ℕ → Fin 2 => (shift^[n] x) j) = fun x => x (j + n) := by
        funext x; exact shift_iterate_apply n x j
      rw [this]
      refine measurable_iff_comap_le.2 ?_
      exact le_iSup₂_of_le (f := fun i (_ : i ≥ n) => s i) (j + n) (by omega) le_rfl
    have := hm hA
    rwa [preimage_iterate_eq shift A hinv n] at this
  have h01 := measure_zero_or_one_of_measurableSet_limsup_atTop h_le h_indep ht
  rw [Filter.eventuallyConst_set']
  rcases h01 with h0 | h1
  · exact Or.inl (ae_eq_empty.2 h0)
  · refine Or.inr (ae_eq_univ.2 ?_)
    rw [measure_compl hA (measure_ne_top _ _), h1, measure_univ]
    simp

lemma ergodic_shift : Ergodic shift μB := ⟨mp_shift, preErgodic_shift⟩

lemma holder_fB : IsHolder fB := by
  refine ⟨1, 1 / 2, by norm_num, by norm_num, fun x y n hxy => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [pow_zero, mul_one]
    unfold fB
    have hx : ((x 0 : ℕ) : ℝ) ≤ 1 := by
      have := (x 0).isLt; exact_mod_cast Nat.lt_succ_iff.1 this
    have hy : ((y 0 : ℕ) : ℝ) ≤ 1 := by
      have := (y 0).isLt; exact_mod_cast Nat.lt_succ_iff.1 this
    have hx0 : (0 : ℝ) ≤ ((x 0 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hy0 : (0 : ℝ) ≤ ((y 0 : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [abs_le]; constructor <;> linarith
  · have : fB x = fB y := by unfold fB; rw [hxy 0 hn]
    rw [this, sub_self, abs_zero]
    positivity

lemma fB_pos (a : ℕ → Fin 2) : 0 < fB a := lt_of_lt_of_le one_pos (fB_ge_one a)


/-- coordinate function -/
noncomputable def g : Fin 2 → ℝ := fun x => ((x : ℕ) : ℝ) + 1

lemma fB_iter (i : ℕ) (a : ℕ → Fin 2) : fB (shift^[i] a) = g (a i) := by
  unfold fB g
  rw [shift_iterate_apply, zero_add]

lemma measurable_g : Measurable g := measurable_of_countable g

lemma g_bound (x : Fin 2) : ‖g x‖ ≤ 2 := by
  unfold g
  have hx : ((x : ℕ) : ℝ) ≤ 1 := by
    have := x.isLt; exact_mod_cast Nat.lt_succ_iff.1 this
  have hx0 : (0 : ℝ) ≤ ((x : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith

lemma integral_g : ∫ x, g x ∂ν = Real.sqrt 2 := by
  unfold ν
  rw [integral_add_measure ((Integrable.of_finite).smul_measure ENNReal.ofReal_ne_top)
      ((Integrable.of_finite).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal p0_pos.le, ENNReal.toReal_ofReal (by linarith [p0_lt_one])]
  simp [g, p0]
  ring

lemma measurable_gi (i : ℕ) : Measurable (fun ω : ℕ → Fin 2 => g (ω i)) :=
  measurable_g.comp (measurable_pi_apply i)

lemma indep_g : iIndepFun (fun i (ω : ℕ → Fin 2) => g (ω i)) μB := by
  unfold μB
  exact iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ => g) (fun _ => measurable_g)

lemma map_g (i : ℕ) : Measure.map (fun ω : ℕ → Fin 2 => g (ω i)) μB = Measure.map g ν := by
  have e1 : (fun ω : ℕ → Fin 2 => g (ω i)) = g ∘ (fun ω => ω i) := rfl
  rw [e1, ← Measure.map_map measurable_g (measurable_pi_apply i)]
  unfold μB
  rw [Measure.infinitePi_map_eval]

lemma ident_g (i : ℕ) : IdentDistrib (fun ω : ℕ → Fin 2 => g (ω i)) (fun ω => g (ω 0)) μB μB :=
  ⟨(measurable_gi i).aemeasurable, (measurable_gi 0).aemeasurable, by rw [map_g, map_g]⟩

lemma int_g : Integrable (fun ω : ℕ → Fin 2 => g (ω 0)) μB :=
  (integrable_const (2 : ℝ)).mono' (measurable_gi 0).aestronglyMeasurable
    (ae_of_all _ (fun _ => g_bound _))

lemma mean_g : ∫ ω, g (ω 0) ∂μB = Real.sqrt 2 := by
  rw [← integral_g]
  have h := integral_map (μ := μB) (measurable_pi_apply 0).aemeasurable
    measurable_g.aestronglyMeasurable
  rw [← h]
  unfold μB
  rw [Measure.infinitePi_map_eval]

lemma slln : ∀ᵐ a ∂μB, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, g (a i))
    atTop (𝓝 (Real.sqrt 2)) := by
  have := strong_law_ae (fun i (ω : ℕ → Fin 2) => g (ω i)) int_g
    (fun i j hij => indep_g.indepFun hij) ident_g
  rw [mean_g] at this
  exact this

lemma cob_sum (c : ℝ) (u : (ℕ → Fin 2) → ℝ) (a : ℕ → Fin 2)
    (h : ∀ i, fB (shift^[i] a) = c + u (shift^[i + 1] a) - u (shift^[i] a)) (n : ℕ) :
    ∑ i ∈ Finset.range n, fB (shift^[i] a) = n * c + u (shift^[n] a) - u a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, h n]
    push_cast
    ring

lemma key_ineq (c δ U v n : ℝ) (hn : 1 ≤ n) (hδ : δ = |Real.sqrt 2 - c|)
    (h1 : |n⁻¹ • (n * c + U - v) - Real.sqrt 2| < δ / 4) (h2 : |n⁻¹ * v| < δ / 4) :
    n * (δ / 2) < |U| := by
  have hn0 : n ≠ 0 := by linarith
  have hnpos : 0 < n := by linarith
  set x := n⁻¹ * U with hx
  have e : n⁻¹ • (n * c + U - v) = c + x - n⁻¹ * v := by
    rw [smul_eq_mul, hx]; field_simp
  rw [e] at h1
  have tri : |Real.sqrt 2 - c| ≤ |x| + |c + x - n⁻¹ * v - Real.sqrt 2| + |n⁻¹ * v| := by
    have : Real.sqrt 2 - c = x - (c + x - n⁻¹ * v - Real.sqrt 2) - n⁻¹ * v := by ring
    rw [this]
    calc |x - (c + x - n⁻¹ * v - Real.sqrt 2) - n⁻¹ * v|
        ≤ |x - (c + x - n⁻¹ * v - Real.sqrt 2)| + |n⁻¹ * v| := abs_sub _ _
      _ ≤ |x| + |c + x - n⁻¹ * v - Real.sqrt 2| + |n⁻¹ * v| := by
          gcongr; exact abs_sub _ _
  have hxδ : δ / 2 < |x| := by rw [← hδ] at tri; linarith
  have hU : U = n * x := by rw [hx]; field_simp
  rw [hU, abs_mul, abs_of_pos hnpos]
  exact mul_lt_mul_of_pos_left hxδ hnpos

lemma not_cohom : ¬ ∃ c : ℚ, CohomologousToConst μB fB (c : ℝ) := by
  rintro ⟨c, u, hu, hcob⟩
  have h1 : ∀ᵐ a ∂μB, ∀ i, fB (shift^[i] a) = c + u (shift^[i + 1] a) - u (shift^[i] a) := by
    rw [ae_all_iff]
    intro i
    have := (mp_shift.iterate i).quasiMeasurePreserving.ae hcob
    filter_upwards [this] with a ha
    rw [ha, Function.iterate_succ_apply']
  have hne : (c : ℝ) ≠ Real.sqrt 2 := fun h => irrational_sqrt_two ⟨c, h⟩
  set δ := |Real.sqrt 2 - c| with hδdef
  have hδpos : 0 < δ := abs_pos.2 (sub_ne_zero.2 (Ne.symm hne))
  let F : ℕ → Set (ℕ → Fin 2) := fun n => {a | (n : ℝ) * (δ / 2) < |u a|}
  let E : ℕ → Set (ℕ → Fin 2) := fun n => (shift^[n]) ⁻¹' (F n)
  have hFmeas : ∀ n, MeasurableSet (F n) := fun n =>
    measurableSet_lt measurable_const hu.abs
  have hEmeas : ∀ n, MeasurableSet (E n) := fun n =>
    (measurable_shift.iterate n) (hFmeas n)
  have hEF : ∀ n, μB (E n) = μB (F n) := fun n =>
    (mp_shift.iterate n).measure_preimage (hFmeas n).nullMeasurableSet
  have hE : ∀ᵐ a ∂μB, ∀ᶠ n in atTop, a ∈ E n := by
    filter_upwards [h1, slln] with a ha hlim
    have hsum : ∀ n : ℕ, ∑ i ∈ Finset.range n, g (a i) = n * c + u (shift^[n] a) - u a := by
      intro n
      rw [← cob_sum c u a ha n]
      exact Finset.sum_congr rfl (fun i _ => (fB_iter i a).symm)
    have h2 : Tendsto (fun n : ℕ => ((n : ℝ)⁻¹ * u a)) atTop (𝓝 0) := by
      have := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (u a)
      simpa using this
    have ev1 := (Metric.tendsto_nhds.1 hlim) (δ / 4) (by positivity)
    have ev2 := (Metric.tendsto_nhds.1 h2) (δ / 4) (by positivity)
    filter_upwards [ev1, ev2, eventually_ge_atTop 1] with n hn1 hn2 hn3
    rw [Real.dist_eq, hsum] at hn1
    rw [Real.dist_eq, sub_zero] at hn2
    show (n : ℝ) * (δ / 2) < |u (shift^[n] a)|
    exact key_ineq c δ _ _ n (by exact_mod_cast hn3) hδdef hn1 hn2
  -- F n → 0
  have hFanti : Antitone F := by
    intro n m hnm a ha
    show (n : ℝ) * (δ / 2) < |u a|
    have : (n : ℝ) * (δ / 2) ≤ (m : ℝ) * (δ / 2) := by
      gcongr
    exact lt_of_le_of_lt this ha
  have hFinter : (⋂ n, F n) = ∅ := by
    ext a
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
    obtain ⟨n, hn⟩ := exists_nat_gt (|u a| / (δ / 2))
    refine ⟨n, ?_⟩
    show ¬ ((n : ℝ) * (δ / 2) < |u a|)
    rw [div_lt_iff₀ (by positivity)] at hn
    linarith
  have hFlim : Tendsto (fun n => μB (F n)) atTop (𝓝 0) := by
    have := tendsto_measure_iInter_atTop (μ := μB) (fun n => (hFmeas n).nullMeasurableSet)
      hFanti ⟨0, measure_ne_top _ _⟩
    rwa [hFinter, measure_empty] at this
  -- G N
  let G : ℕ → Set (ℕ → Fin 2) := fun N => {a | ∀ n, N ≤ n → a ∈ E n}
  have hGmono : Monotone G := by
    intro N M hNM a ha n hn
    exact ha n (le_trans hNM hn)
  have hGmeas : MeasurableSet (⋃ N, G N) := by
    refine MeasurableSet.iUnion (fun N => ?_)
    have : G N = ⋂ n, ⋂ (_ : N ≤ n), E n := by
      ext a; simp [G]
    rw [this]
    exact MeasurableSet.iInter (fun n => MeasurableSet.iInter (fun _ => hEmeas n))
  have hGfull : μB (⋃ N, G N) = 1 := by
    have hnull : μB (⋃ N, G N)ᶜ = 0 := by
      refine measure_mono_null ?_ (ae_iff.1 hE)
      intro a ha hev
      apply ha
      rw [Filter.eventually_atTop] at hev
      obtain ⟨N, hN⟩ := hev
      exact Set.mem_iUnion.2 ⟨N, hN⟩
    rw [measure_compl hGmeas (measure_ne_top _ _), measure_univ] at hnull
    have hle : μB (⋃ N, G N) ≤ 1 := prob_le_one
    have hge : 1 ≤ μB (⋃ N, G N) := tsub_eq_zero_iff_le.1 hnull
    exact le_antisymm hle hge
  have hGlim : Tendsto (fun N => μB (G N)) atTop (𝓝 1) := by
    have := tendsto_measure_iUnion_atTop (μ := μB) hGmono
    rwa [hGfull] at this
  have evG := (tendsto_order.1 hGlim).1 (1 / 2) (by norm_num)
  have evF := (tendsto_order.1 hFlim).2 (1 / 2) (by norm_num)
  obtain ⟨N, hN1, hN2⟩ := (evG.and evF).exists
  have hsub : G N ⊆ E N := fun a ha => ha N le_rfl
  have := measure_mono (μ := μB) hsub
  rw [hEF N] at this
  exact absurd (lt_of_lt_of_le hN1 (this.trans hN2.le)) (lt_irrefl _)

end OMA.MO214610

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_214610.main) := by
  intro h
  have := h 2 OMA.MO214610.μB OMA.MO214610.fB inferInstance OMA.MO214610.ergodic_shift
    OMA.MO214610.holder_fB OMA.MO214610.fB_pos OMA.MO214610.not_cohom
  exact OMA.MO214610.not_preErgodic OMA.MO214610.μB this.toPreErgodic
