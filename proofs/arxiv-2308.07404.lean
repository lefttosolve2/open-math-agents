import OMAStatements.S_arxiv_2308_07404

open MeasureTheory Filter Topology Set
open scoped BigOperators ENNReal
open OMA.S_arxiv_2308_07404

namespace OMA.BenfordFragmentation
noncomputable section

local instance : IsProbabilityMeasure uniformCut := ⟨by simp [uniformCut]⟩

private def cubeLaw (ι : Type) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ => uniformCut

local instance (ι : Type) [Fintype ι] : IsProbabilityMeasure (cubeLaw ι) := by
  unfold cubeLaw
  infer_instance

private lemma cubeLaw_eq (ι : Type) [Fintype ι] :
    cubeLaw ι = volume.restrict (univ.pi fun _ : ι => Ioo (0 : ℝ) 1) := by
  rw [volume_pi, Measure.restrict_pi_pi]
  rfl

private lemma uniform_symm : Measure.map (fun x : ℝ => 1 - x) uniformCut = uniformCut := by
  have hpre : (fun x : ℝ => 1 - x) ⁻¹' Ioo (0 : ℝ) 1 = Ioo 0 1 := by
    ext x
    simp only [mem_preimage, mem_Ioo]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  unfold uniformCut
  calc
    Measure.map (fun x : ℝ => 1 - x) (volume.restrict (Ioo 0 1)) =
      (Measure.map (fun x : ℝ => 1 - x) volume).restrict (Ioo 0 1) := by
        rw [Measure.restrict_map (by fun_prop) measurableSet_Ioo, hpre]
    _ = volume.restrict (Ioo 0 1) := by
      rw [(volume.measurePreserving_sub_left 1).map_eq]

private lemma project_cube {ι κ : Type} [Fintype ι] [Fintype κ]
    (f : κ → ι) (hf : Function.Injective f) :
    Measure.map (fun p : ι → ℝ => fun i => p (f i)) (cubeLaw ι) = cubeLaw κ := by
  classical
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs)]
  let r (j : ι) := if h : j ∈ Set.range f then s (Classical.choose h) else univ
  have hr (i : κ) : r (f i) = s i := by
    have hi : f i ∈ Set.range f := ⟨i, rfl⟩
    have he : Classical.choose hi = i := hf (Classical.choose_spec hi)
    simp only [r, dif_pos hi]
    exact congrArg s he
  have hrect :
      (fun (p : ι → ℝ) i => p (f i)) ⁻¹' univ.pi s = univ.pi r := by
    ext p
    simp only [mem_preimage, mem_univ_pi]
    constructor
    · intro hp j
      by_cases hj : j ∈ Set.range f
      · obtain ⟨i, rfl⟩ := hj
        rw [hr]
        exact hp i
      · simp only [r, dif_neg hj, mem_univ]
    · intro hp i
      simpa [hr] using hp (f i)
  rw [hrect]
  change (Measure.pi fun _ : ι => uniformCut) (univ.pi r) = _
  rw [Measure.pi_pi]
  calc
    (∏ j : ι, uniformCut (r j)) =
        ∏ j ∈ Finset.univ.image f, uniformCut (r j) := by
          symm
          apply Finset.prod_subset (Finset.subset_univ _)
          intro j _ hj
          have h : j ∉ Set.range f := by simpa using hj
          simp only [r, dif_neg h, measure_univ]
    _ = ∏ i : κ, uniformCut (s i) := by
      rw [Finset.prod_image (fun _ _ _ _ h => hf h)]
      simp only [hr]

private lemma child_law {m : ℕ} (b : Child m) :
    Measure.map (fun p => childFactors p b) (cutLaw m) = cubeLaw (Fin m) := by
  let f (i : Fin m) (r : ℝ) := if b i then r else 1 - r
  have hm (i : Fin m) : Measurable (f i) := by unfold f; split <;> fun_prop
  change Measure.map ((fun u i => f i (u i)) ∘ (fun p i => p (cutIndex b i)))
    (cubeLaw (Fin m × Child m)) = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop), project_cube]
  · have hmap (i : Fin m) : Measure.map (f i) uniformCut = uniformCut := by
      unfold f
      split
      · exact Measure.map_id
      · exact uniform_symm
    have (i : Fin m) : SigmaFinite (Measure.map (f i) uniformCut) := by
      rw [hmap]
      infer_instance
    change Measure.map (fun u i => f i (u i)) (Measure.pi fun _ => uniformCut) = _
    rw [Measure.pi_map_pi (fun i => (hm i).aemeasurable)]
    simp only [hmap, cubeLaw]
  · intro i j h
    exact congrArg Prod.fst h

private def jointMean {m : ℕ} (g : Sides m → ℝ) (x : Sides m) : ℝ :=
  ∫ u, g (fun i => x i * u i) ∂cubeLaw (Fin m)

private lemma child_integral {m : ℕ} {g : Sides m → ℝ} (hg : Measurable g)
    (x : Sides m) (b : Child m) :
    ∫ p, g (childSides x p b) ∂cutLaw m = jointMean g x := by
  have h : Measurable (fun p => childFactors p b) := by
    apply measurable_pi_lambda
    intro i
    unfold childFactors
    split <;> fun_prop
  rw [jointMean, ← child_law b, integral_map h.aemeasurable]
  · rfl
  · apply Measurable.aestronglyMeasurable
    exact hg.comp (measurable_pi_lambda _ (by intro i; fun_prop))


local instance (m : ℕ) : IsProbabilityMeasure (cutLaw m) :=
  inferInstanceAs (IsProbabilityMeasure (cubeLaw (Fin m × Child m)))

private def positive {m : ℕ} (x : Sides m) : Prop := ∀ i, 0 < x i

private lemma ae_cube_pos (m : ℕ) : ∀ᵐ u ∂cubeLaw (Fin m), positive u := by
  rw [cubeLaw_eq]
  filter_upwards [ae_restrict_mem
    (μ := volume) (MeasurableSet.univ_pi fun _ : Fin m => measurableSet_Ioo)] with u hu
  exact fun i => ((mem_univ_pi.1 hu) i).1

private lemma child_ae_pos {m : ℕ} {x : Sides m} (hx : positive x) :
    ∀ᵐ p ∂cutLaw m, ∀ b : Child m, positive (childSides x p b) := by
  change ∀ᵐ p ∂cubeLaw (Fin m × Child m), _
  rw [cubeLaw_eq]
  filter_upwards [ae_restrict_mem
    (μ := volume) (MeasurableSet.univ_pi fun _ : Fin m × Child m => measurableSet_Ioo)]
    with p hp b i
  have h := (mem_univ_pi.1 hp) (cutIndex b i)
  unfold childSides childFactors
  split
  · exact mul_pos (hx i) h.1
  · exact mul_pos (hx i) (sub_pos.2 h.2)

private lemma child_count (m : ℕ) : (Fintype.card (Child m) : ℝ) = 2 ^ m := by
  simp [Child]

private lemma child_measurable {m : ℕ} (b : Child m) :
    Measurable fun z : Sides m × Cuts m => childSides z.1 z.2 b := by
  apply measurable_pi_lambda
  intro i
  unfold childSides childFactors
  split <;> fun_prop

private lemma joint_measurable {m : ℕ} {g : Sides m → ℝ} (hg : Measurable g) :
    Measurable (jointMean g) := by
  have h : Measurable (fun z : Sides m × Sides m => g (fun i => z.1 i * z.2 i)) :=
    hg.comp (measurable_pi_lambda _ fun i => by fun_prop)
  exact h.stronglyMeasurable.integral_prod_right'.measurable

private lemma integral_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} {M : ℝ} (h : ∀ᵐ a ∂μ, |f a| ≤ M) :
    |∫ a, f a ∂μ| ≤ M := by
  have hμ : μ Set.univ = 1 := measure_univ
  have hi := norm_integral_le_of_norm_le_const (f := f) (μ := μ)
    (by simpa only [Real.norm_eq_abs] using h)
  rw [measureReal_def, hμ, ENNReal.toReal_one, mul_one] at hi
  simpa only [Real.norm_eq_abs] using hi

private lemma integral_bounded {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) {M : ℝ} (h : ∀ a, |f a| ≤ M) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable M (Eventually.of_forall fun a => by
    simpa [Real.norm_eq_abs] using h a)

private lemma mean_succ {m : ℕ} {g : Sides m → ℝ} (M : ℝ)
    (hg : Measurable g) (hM : ∀ x, |g x| ≤ M) :
    ∀ n, Measurable (mean g n) ∧ (∀ x, |mean g n x| ≤ M) ∧
      mean g (n + 1) = jointMean (mean g n) := by
  have go (n : ℕ) (hm : Measurable (mean g n)) (hb : ∀ x, |mean g n x| ≤ M) :
      mean g (n + 1) = jointMean (mean g n) := by
    funext x
    rw [mean, integral_div]
    have h (b : Child m) : Integrable (fun p => mean g n (childSides x p b)) (cutLaw m) :=
      integral_bounded (hm.comp ((child_measurable b).comp (measurable_const.prodMk measurable_id)))
        (fun p => hb _)
    rw [integral_finsetSum _ (fun b _ => h b)]
    simp only [child_integral hm x, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, child_count]
    field_simp
  intro n
  induction n with
  | zero => exact ⟨hg, hM, go 0 hg hM⟩
  | succ n ih =>
      have hm : Measurable (mean g (n + 1)) := ih.2.2 ▸ joint_measurable ih.1
      have hb (x : Sides m) : |mean g (n + 1) x| ≤ M := by
        rw [ih.2.2, jointMean]
        exact integral_abs_le (Eventually.of_forall fun u => ih.2.1 _)
      exact ⟨hm, hb, go (n + 1) hm hb⟩

private def phase (d : ℕ) (t : ℝ) : ℝ := Real.exp (-(Real.log 10 / (d : ℝ)) * t)

private lemma phase_pos (d : ℕ) (t : ℝ) : 0 < phase d t := Real.exp_pos _

private lemma phase_bounds {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    phase d 1 ≤ phase d t ∧ phase d t ≤ 1 := by
  have h : 0 ≤ Real.log 10 / (d : ℝ) := by positivity
  constructor
  · apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left ht.2.le (neg_nonpos.2 h)
  · rw [phase, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 h) ht.1.le

private lemma observed_bound {m d : ℕ} {s : ℝ} (hs : 1 ≤ s) (hs' : s < 10) (x : Sides m) :
    |observation d s x| ≤ 1 := by
  have h0 : 0 ≤ Real.logb 10 s := Real.logb_nonneg (by norm_num) hs
  have h1 : Real.logb 10 s ≤ 1 := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 10)]
    exact Real.logb_le_logb_of_le (by norm_num) (by linarith) hs'.le
  unfold observation
  split <;> rw [abs_le] <;> constructor <;> linarith

private lemma observe_measurable {m d : ℕ} {s : ℝ} :
    Measurable (observation (m := m) d s) := by
  have hv : Measurable (frameVolume (m := m) d) := by unfold frameVolume; fun_prop
  have hf := measurable_fract.comp (by unfold Real.logb; fun_prop : Measurable fun x : Sides m =>
    Real.logb 10 (frameVolume d x))
  exact Measurable.ite (measurableSet_le hf measurable_const) measurable_const measurable_const

private lemma frame_positive {m d : ℕ} (hd : d ≤ m) {x : Sides m} (hx : positive x) :
    0 < frameVolume d x := by
  classical
  unfold frameVolume
  apply mul_pos (by positivity)
  have h : (Finset.univ.powersetCard d : Finset (Finset (Fin m))).Nonempty := by
    rw [← Finset.card_pos, Finset.card_powersetCard]
    exact Nat.choose_pos (by simpa)
  exact Finset.sum_pos (fun s _ => Finset.prod_pos (fun i _ => hx i)) h

private lemma frame_scale {m : ℕ} (d : ℕ) (x : Sides m) (r : ℝ) :
    frameVolume d (r • x) = r ^ d * frameVolume d x := by
  unfold frameVolume
  have hs : (∑ s ∈ (Finset.univ : Finset (Fin m)).powersetCard d, ∏ i ∈ s, (r • x) i) =
      r ^ d * (∑ s ∈ (Finset.univ : Finset (Fin m)).powersetCard d, ∏ i ∈ s, x i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s hs
    rw [show (∏ i ∈ s, (r • x) i) = ∏ i ∈ s, r * x i by rfl, Finset.prod_mul_distrib]
    rw [Finset.prod_const, (Finset.mem_powersetCard.mp hs).2]
  rw [hs]
  ring

private def centered (c z : ℝ) : ℝ := if Int.fract z ≤ c then 1 - c else -c

private lemma centered_integral (c : ℝ) (hc : 0 ≤ c) (hc' : c < 1) :
    ∫ t, centered c t ∂uniformCut = 0 := by
  have hmeas : Measurable (centered c) :=
    Measurable.ite (measurableSet_le measurable_fract measurable_const)
      measurable_const measurable_const
  have hbound (t : ℝ) : |centered c t| ≤ 1 := by
    unfold centered
    split <;> rw [abs_le] <;> constructor <;> linarith
  have hint := integral_bounded (μ := uniformCut) hmeas hbound
  let event : Set ℝ := Ioc 0 c
  have he : MeasurableSet event := measurableSet_Ioc
  have hpoint : (fun t => centered c t) =ᵐ[uniformCut]
      (fun t => event.indicator (fun _ => (1 : ℝ)) t - c) := by
    unfold uniformCut
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    have hfract : Int.fract t = t := Int.fract_eq_self.mpr ⟨ht.1.le, ht.2⟩
    simp only [centered, hfract, Set.indicator, event, mem_Ioc, ht.1, true_and]
    split <;> ring
  rw [integral_congr_ae hpoint,
    integral_sub ((integrable_const 1).indicator he) (integrable_const c),
    integral_indicator he, integral_const, integral_const]
  unfold uniformCut
  rw [Measure.restrict_restrict he, show event ∩ Ioo (0 : ℝ) 1 = event by
    exact inter_eq_left.mpr (fun t ht => ⟨ht.1, ht.2.trans_lt hc'⟩)]
  simp [event, measureReal_def, Real.volume_Ioc, hc]

private lemma phase_average {m d : ℕ} (hd : 0 < d) (hdm : d ≤ m)
    {s : ℝ} (hs : 1 ≤ s) (hs' : s < 10) {x : Sides m} (hx : positive x) :
    ∫ t, observation d s (phase d t • x) ∂uniformCut = 0 := by
  let c := Real.logb 10 s
  have hc : 0 ≤ c := Real.logb_nonneg (by norm_num) hs
  have hc' : c < 1 := by
    change Real.logb 10 s < 1
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 10)]
    exact Real.logb_lt_logb (by norm_num) (by linarith) hs'
  let z := Real.logb 10 (frameVolume d x)
  have hz (t : ℝ) : Real.logb 10 (frameVolume d (phase d t • x)) = z - t := by
    rw [frame_scale, Real.logb_mul (pow_ne_zero _ (phase_pos d t).ne')
      (frame_positive hdm hx).ne', Real.logb_pow]
    have hlog : Real.log 10 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hd' : (d : ℝ) ≠ 0 := by positivity
    simp only [phase, Real.logb, Real.log_exp, z]
    field_simp
    ring
  have hshift : ∫ t, centered c (z - t) ∂uniformCut = ∫ t, centered c t ∂uniformCut := by
    have hper : Function.Periodic (centered c) 1 := by
      intro t
      have ht := Int.fract_add_intCast t 1
      norm_cast at ht
      simp only [centered, ht]
    have h₁ : ∫ t, centered c (z - t) ∂uniformCut =
        ∫ t, centered c (z - 1 + t) ∂uniformCut := by
      calc
        _ = ∫ t, centered c (z - t) ∂Measure.map (fun t : ℝ => 1 - t) uniformCut := by
          rw [uniform_symm]
        _ = _ := by
          rw [integral_map (by fun_prop : Measurable fun t : ℝ => 1 - t).aemeasurable]
          · apply integral_congr_ae
            exact Eventually.of_forall fun t => congrArg (centered c) (by ring)
          · exact (Measurable.ite
              (measurableSet_le (measurable_fract.comp (by fun_prop : Measurable fun t : ℝ => z - t))
                measurable_const) measurable_const measurable_const).aestronglyMeasurable
    rw [h₁]
    unfold uniformCut
    rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := 1)),
      ← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num),
      ← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
    simp_rw [add_comm (z - 1)]
    rw [intervalIntegral.integral_comp_add_right, zero_add]
    rw [show 1 + (z - 1) = (z - 1) + 1 by ring]
    simpa using hper.intervalIntegral_add_eq (z - 1) 0
  simp only [observation, hz]
  exact hshift.trans (centered_integral c hc hc')


private lemma scale_dominated {m : ℕ} {r p : ℝ}
    (hr : 0 < r) (hr' : r ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ r ^ m) :
    ENNReal.ofReal p • Measure.map (r • ·) (cubeLaw (Fin m)) ≤ cubeLaw (Fin m) := by
  let box (b : ℝ) : Set (Sides m) := univ.pi fun _ => Ioo 0 b
  have hpre : (r • ·) ⁻¹' box r = box 1 := by
    ext x
    simp only [box, mem_preimage, mem_univ_pi, mem_Ioo, Pi.smul_apply, smul_eq_mul]
    constructor
    · intro h i
      exact ⟨(mul_pos_iff_of_pos_left hr).1 (h i).1,
        (mul_lt_mul_iff_right₀ hr).1 (by simpa [mul_comm] using (h i).2)⟩
    · intro h i
      exact ⟨mul_pos hr (h i).1, by
        simpa [mul_comm] using (mul_lt_mul_iff_right₀ hr).2 (h i).2⟩
  have he : cubeLaw (Fin m) = volume.restrict (box 1) := cubeLaw_eq _
  have hm : Measure.map (r • ·) (cubeLaw (Fin m)) =
      ENNReal.ofReal ((r ^ m)⁻¹) • (volume : Measure (Sides m)).restrict (box r) := by
    rw [he, ← hpre, ← Measure.restrict_map (measurable_const_smul r)
      (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)]
    rw [Measure.map_addHaar_smul _ hr.ne', Measure.restrict_smul]
    simp [box, abs_of_pos (inv_pos.mpr (pow_pos hr _))]
  rw [hm, smul_smul, he]
  have hcoeff : ENNReal.ofReal p * ENNReal.ofReal ((r ^ m)⁻¹) ≤ 1 := by
    rw [← ENNReal.ofReal_mul hp, ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [← div_eq_mul_inv, div_le_one (pow_pos hr _)]
    exact hp'
  calc
    _ ≤ (1 : ℝ≥0∞) • (volume : Measure (Sides m)).restrict (box r) := by gcongr
    _ ≤ _ := by
      rw [one_smul]
      apply Measure.restrict_mono
      · intro x hx
        exact mem_univ_pi.2 fun i => ⟨((mem_univ_pi.1 hx) i).1,
          ((mem_univ_pi.1 hx) i).2.trans_le hr'⟩
      · rfl

private lemma expectation_difference {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {p M B : ℝ} (hp : 0 ≤ p) (hdom : ENNReal.ofReal p • ν ≤ μ)
    {f : α → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ B)
    (hM : ∀ᵐ x ∂μ, |f x| ≤ M) :
    |(∫ x, f x ∂μ) - p * (∫ x, f x ∂ν)| ≤ (1 - p) * M := by
  have hμ : Integrable f μ := integral_bounded hf hb
  have hν : Integrable f ν := integral_bounded hf hb
  have nonneg₁ : 0 ≤ᵐ[μ] fun x => M + f x :=
    hM.mono fun x h => by
      change 0 ≤ M + f x
      linarith [(abs_le.mp h).1]
  have nonneg₂ : 0 ≤ᵐ[μ] fun x => M - f x :=
    hM.mono fun x h => sub_nonneg.mpr (abs_le.mp h).2
  have h₁ := integral_mono_measure hdom nonneg₁ ((integrable_const M).add hμ)
  have h₂ := integral_mono_measure hdom nonneg₂ ((integrable_const M).sub hμ)
  rw [integral_smul_measure,
    integral_add (integrable_const M) hν, integral_add (integrable_const M) hμ] at h₁
  rw [integral_smul_measure,
    integral_sub (integrable_const M) hν, integral_sub (integrable_const M) hμ] at h₂
  simp only [ENNReal.toReal_ofReal hp, integral_const, measureReal_def, measure_univ,
    ENNReal.toReal_one, smul_eq_mul] at h₁ h₂
  exact abs_le.2 ⟨by linarith, by linarith⟩

private lemma phase_average_joint {m d : ℕ} {g : Sides m → ℝ} {B : ℝ}
    (hg : Measurable g) (hb : ∀ x, |g x| ≤ B)
    (hshift : ∀ x, positive x → ∫ t, g (phase d t • x) ∂uniformCut = 0)
    (x : Sides m) (hx : positive x) :
    ∫ t, jointMean g (phase d t • x) ∂uniformCut = 0 := by
  let H (t : ℝ) (u : Sides m) := g (phase d t • (fun i => x i * u i))
  have hH : Measurable (Function.uncurry H) := by
    apply hg.comp
    unfold phase
    apply measurable_pi_lambda
    intro i
    simp only [Pi.smul_apply, smul_eq_mul]
    fun_prop
  calc
    _ = ∫ t, ∫ u, H t u ∂cubeLaw (Fin m) ∂uniformCut := by
      apply integral_congr_ae
      filter_upwards with t
      apply integral_congr_ae
      filter_upwards with u
      unfold H
      congr 1
      ext i
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    _ = ∫ u, ∫ t, H t u ∂uniformCut ∂cubeLaw (Fin m) :=
      integral_integral_swap (integral_bounded hH (fun _ => hb _))
    _ = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [ae_cube_pos m] with u hu
      exact hshift _ (fun i => mul_pos (hx i) (hu i))

private lemma contract_joint {m d : ℕ} (hd : 0 < d) {g : Sides m → ℝ} {B M : ℝ}
    (hg : Measurable g) (hb : ∀ x, |g x| ≤ B)
    (hM : ∀ x, positive x → |g x| ≤ M)
    (hshift : ∀ x, positive x → ∫ t, g (phase d t • x) ∂uniformCut = 0)
    (x : Sides m) (hx : positive x) :
    |jointMean g x| ≤ (1 - (phase d 1) ^ m) * M := by
  let p := (phase d 1) ^ m
  let A := jointMean g x
  let D (t : ℝ) := A - p * jointMean g (phase d t • x)
  have hp : 0 ≤ p := (pow_pos (phase_pos d 1) _).le
  have ht : ∀ᵐ t ∂uniformCut, |D t| ≤ (1 - p) * M := by
    change ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), _
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    let r := phase d t
    let ν := Measure.map (r • ·) (cubeLaw (Fin m))
    have hmeas : Measurable (r • · : Sides m → Sides m) := measurable_const_smul _
    have : IsProbabilityMeasure ν := ⟨by
      change (Measure.map (r • ·) (cubeLaw (Fin m))) Set.univ = 1
      rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hr := phase_bounds hd ht
    have hdom : ENNReal.ofReal p • ν ≤ cubeLaw (Fin m) :=
      scale_dominated (phase_pos d t) hr.2 hp (pow_le_pow_left₀ (phase_pos d 1).le hr.1 _)
    let f (u : Sides m) := g (fun i => x i * u i)
    have hf : Measurable f := hg.comp (measurable_pi_lambda _ (by intro i; fun_prop))
    have hcmp := expectation_difference hp hdom hf (fun u => hb _) (by
      filter_upwards [ae_cube_pos m] with u hu
      exact hM _ (fun i => mul_pos (hx i) (hu i)))
    change |(∫ u, f u ∂cubeLaw (Fin m)) - p * (∫ u, f u ∂ν)| ≤ _ at hcmp
    rw [show (∫ u, f u ∂ν) = jointMean g (phase d t • x) by
      rw [show ν = Measure.map (r • ·) (cubeLaw (Fin m)) by rfl,
        integral_map hmeas.aemeasurable hf.aestronglyMeasurable, jointMean]
      apply integral_congr_ae
      filter_upwards with u
      unfold f
      congr 1
      ext i
      simp only [Pi.smul_apply, smul_eq_mul, r]
      ring] at hcmp
    exact hcmp
  have hD : ∫ t, D t ∂uniformCut = A := by
    have hm : Measurable (fun t => jointMean g (phase d t • x)) :=
      (joint_measurable hg).comp (by unfold phase; fun_prop)
    have hi : Integrable (fun t => jointMean g (phase d t • x)) uniformCut :=
      integral_bounded hm (fun t => integral_abs_le
        (Eventually.of_forall fun (u : Sides m) => hb _))
    unfold D
    rw [integral_sub (integrable_const A) (hi.const_mul p), integral_const_mul,
      phase_average_joint hg hb hshift x hx]
    simp [measureReal_def]
  change |A| ≤ (1 - p) * M
  rw [← hD]
  exact integral_abs_le ht


private lemma means_power {m d : ℕ} (hd : 0 < d) (hdm : d ≤ m) {s : ℝ}
    (hs : 1 ≤ s) (hs' : s < 10) (n : ℕ) :
    (∀ x : Sides m, positive x →
      |mean (observation d s) n x| ≤ (1 - (phase d 1)^m)^n) ∧
    (∀ x : Sides m, positive x →
      ∫ t, mean (observation d s) n (phase d t • x) ∂uniformCut = 0) := by
  have hb (x : Sides m) := observed_bound (d := d) hs hs' x
  have hmean := mean_succ (g := observation (m := m) d s) 1 observe_measurable hb
  induction n with
  | zero =>
      exact ⟨fun x _ => by simpa [mean] using hb x,
        fun x hx => by simpa [mean] using phase_average hd hdm hs hs' hx⟩
  | succ n ih =>
      simp only [(hmean n).2.2]
      constructor
      · intro x hx
        rw [pow_succ']
        exact contract_joint hd (hmean n).1 (hmean n).2.1 ih.1 ih.2 x hx
      · exact phase_average_joint (hmean n).1 (hmean n).2.1 ih.2

private lemma mean_square_step {m : ℕ} {g : Sides m → ℝ} {n : ℕ} {L Q : ℝ}
    (hQ : 0 ≤ Q)
    (hM : ∀ x, positive x → |mean g n x| ≤ Q)
    (hS : ∀ x, positive x → |squareMean g n x| ≤ L)
    (x : Sides m) (hx : positive x) :
    |squareMean g (n + 1) x| ≤ L / (2 : ℝ)^m + Q^2 := by
  classical
  let B : ℝ := (2 : ℝ)^m
  have hB : 0 < B := by dsimp [B]; positivity
  rw [squareMean]
  apply integral_abs_le
  filter_upwards [child_ae_pos hx] with p hp
  rw [abs_div, abs_of_pos (pow_pos hB _)]
  let f (b c : Child m) : ℝ :=
    if b = c then squareMean g n (childSides x p b)
    else mean g n (childSides x p b) * mean g n (childSides x p c)
  have hb (b c : Child m) : |f b c| ≤ (if b = c then L else 0) + Q^2 := by
    by_cases he : b = c
    · simp only [f, if_pos he]
      exact (hS _ (hp b)).trans (le_add_of_nonneg_right (sq_nonneg Q))
    · simp only [f, if_neg he, zero_add, abs_mul, sq]
      exact mul_le_mul (hM _ (hp b)) (hM _ (hp c)) (abs_nonneg _) hQ
  have hsum : (∑ b : Child m, ∑ c : Child m, ((if b = c then L else 0) + Q^2)) =
      B * (L + B * Q^2) := by
    simp [Finset.sum_add_distrib, Finset.sum_const, B]
    ring
  apply (div_le_iff₀ (pow_pos hB _)).mpr
  calc
    |∑ b : Child m, ∑ c : Child m, f b c| ≤ ∑ b : Child m, ∑ c : Child m, |f b c| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun b _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ b : Child m, ∑ c : Child m, ((if b = c then L else 0) + Q^2) :=
      Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => hb b c
    _ = (L / B + Q ^ 2) * B ^ 2 := by
      rw [hsum]
      field_simp [hB.ne']

private theorem benford (m d : ℕ) (hd : 0 < d) (hdm : d < m)
    (x : Sides m) (hx : positive x) (s : ℝ) (hs : 1 ≤ s) (hs' : s < 10) :
    Tendsto (fun n => mean (observation d s) n x) atTop (𝓝 0) ∧
      Tendsto (fun n => squareMean (observation d s) n x -
        (mean (observation d s) n x) ^ 2) atTop (𝓝 0) := by
  let g := observation (m := m) d s
  let q := 1 - (phase d 1)^m
  let B : ℝ := (2 : ℝ)^m
  have hB : 1 < B := one_lt_pow₀ (by norm_num) (by omega)
  have hp : 0 < phase d 1 := phase_pos _ _
  have hp' : phase d 1 < 1 := by
    rw [phase, Real.exp_lt_one_iff]
    have : 0 < Real.log 10 / (d : ℝ) := by positivity
    linarith
  have hq : 0 ≤ q := sub_nonneg.mpr (pow_le_one₀ hp.le hp'.le)
  have hq' : q < 1 := by dsimp [q]; linarith [pow_pos hp m]
  have hmean (n : ℕ) (y : Sides m) (hy : positive y) : |mean g n y| ≤ q^n :=
    (means_power hd hdm.le hs hs' n).1 y hy
  have hmt : Tendsto (fun n => mean g n x) atTop (𝓝 0) :=
    squeeze_zero_norm (by simpa [Real.norm_eq_abs] using fun n => hmean n x hx)
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq')
  let r := (1 + max (1 / B) (q ^ 2)) / 2
  have hBinv : 1 / B < 1 := (div_lt_one (by linarith)).2 hB
  have hq2 : q^2 < 1 := by nlinarith [mul_nonneg hq (sub_nonneg.mpr hq'.le)]
  have hr' : r < 1 := by dsimp [r]; linarith [max_lt hBinv hq2]
  have hrB : 1 / B < r := by
    dsimp [r]
    linarith [le_max_left (1 / B) (q^2), max_lt hBinv hq2]
  have hrq : q^2 ≤ r := by
    dsimp [r]
    linarith [le_max_right (1 / B) (q^2), max_lt hBinv hq2]
  have hr : 0 < r := (one_div_pos.mpr (lt_trans zero_lt_one hB)).trans hrB
  let L := 1 / (r - 1 / B)
  have hL : 0 < L := one_div_pos.mpr (sub_pos.2 hrB)
  have hLB : 1 ≤ L := by
    apply (le_div_iff₀ (sub_pos.2 hrB)).2
    have hpos : 0 < 1 / B := one_div_pos.mpr (by linarith)
    linarith
  have hrec (n : ℕ) : ∀ y : Sides m, positive y → |squareMean g n y| ≤ L * r^n := by
    induction n with
    | zero =>
        intro y _
        have h := abs_le.mp (observed_bound (d := d) hs hs' y)
        simp only [squareMean, abs_of_nonneg (sq_nonneg (g y)), pow_zero, mul_one]
        have hg : -1 ≤ g y ∧ g y ≤ 1 := h
        nlinarith [mul_nonneg (sub_nonneg.mpr hg.2) (by linarith [hg.1] : 0 ≤ 1 + g y)]
    | succ n ih =>
        intro y hy
        have h := mean_square_step (g := g) (pow_nonneg hq n) (hmean n) ih y hy
        change |squareMean g (n + 1) y| ≤ L * r ^ (n + 1)
        refine h.trans ?_
        change L * r ^ n / B + (q ^ n) ^ 2 ≤ _
        have hQ : (q ^ n)^2 ≤ r^n := by
          rw [← pow_mul, Nat.mul_comm, pow_mul]
          exact pow_le_pow_left₀ (sq_nonneg _) hrq _
        have hscalar : L / B + 1 = L * r := by
          have heq : L * (r - 1 / B) = 1 := by
            dsimp [L]
            exact one_div_mul_cancel (sub_pos.2 hrB).ne'
          linear_combination -heq
        calc
          _ ≤ L * r^n / B + r^n := add_le_add_right hQ _
          _ = (L / B + 1) * r^n := by ring
          _ = L * r ^ (n + 1) := by rw [hscalar, pow_succ']; ring
  have hst : Tendsto (fun n => squareMean g n x) atTop (𝓝 0) :=
    squeeze_zero_norm (by simpa [Real.norm_eq_abs] using fun n => hrec n x hx)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').const_mul L)
  exact ⟨hmt, by simpa using hst.sub (hmt.pow 2)⟩

end
end OMA.BenfordFragmentation

theorem OMA.solution : type_of% @OMA.S_arxiv_2308_07404.main := by
  exact OMA.BenfordFragmentation.benford

