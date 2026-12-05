import OMAStatements.S_mo_186348

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology
namespace OMA.S_mo_186348

section
theorem avg_shift_le {n : ℕ} {u v : Fin (n+1) → ℝ} {e : ℝ} (h : ∀ i, u i ≤ v i+e) :
    avg u ≤ avg v + e := by
  have s := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at s
  unfold avg
  have hp : (0:ℝ) < n+1 := by positivity
  apply (div_le_iff₀ hp).mpr
  rwa [add_mul,div_mul_cancel₀ _ hp.ne',mul_comm e]

theorem probe_le {X : Type*} [MetricSpace X] (f : Probe X) (x y : X) :
    f.1 x ≤ f.1 y + dist x y := by
  have h := f.2.dist_le_mul x y
  rw [Real.dist_eq,NNReal.coe_one,one_mul,abs_le] at h
  linarith [h.2]

theorem probes_nonempty {X : Type*} [MetricSpace X] : Nonempty (Probe X) :=
  ⟨⟨fun _ => 0,(LipschitzWith.const 0).weaken zero_le⟩⟩

theorem score_bdd {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {n : ℕ} (μ : Measure X) [IsProbabilityMeasure μ] (x : Fin (n+1) → X) :
    BddAbove (Set.range (score μ x)) := by
  let D := Metric.diam (Set.univ : Set X)
  refine ⟨D,?_⟩
  rintro _ ⟨f,rfl⟩
  have hi := f.2.continuous.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have bound (i : Fin (n+1)) : f.1 (x i) ≤ (∫ y, f.1 y ∂μ)+D := by
    have h (y : X) : f.1 (x i)-D ≤ f.1 y := by
      have h1 := probe_le f (x i) y
      have h2 : dist (x i) y ≤ D := Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ _) (Set.mem_univ _)
      linarith
    have h3 := integral_mono (integrable_const (f.1 (x i)-D)) hi h
    simpa [Measure.real,sub_le_iff_le_add] using h3
  have h := avg_shift_le (v := fun _ => ∫ y, f.1 y ∂μ) (e := D) bound
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  simpa [score,avg,sub_le_iff_le_add,add_comm,mul_div_cancel_left₀,hn] using h

theorem wOne_lipschitz {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {n : ℕ} (μ : Measure X) [IsProbabilityMeasure μ] : LipschitzWith 1 (wOne (n := n) μ) := by
  let : Nonempty (Probe X) := probes_nonempty
  apply LipschitzWith.of_le_add_mul
  intro x y
  simp only [NNReal.coe_one,one_mul]
  apply ciSup_le
  intro f
  have h := avg_shift_le (u := fun i => f.1 (x i)) (v := fun i => f.1 (y i))
    (e := dist x y) (fun i => (probe_le f _ _).trans (by gcongr;exact dist_le_pi_dist x y i))
  have hh : score μ y f ≤ wOne μ y := le_ciSup (score_bdd μ y) f
  unfold score at hh ⊢
  linarith
end

section
variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

theorem exists_quantizer (e : ℝ) (he : 0 < e) :
    ∃ (s : Finset X) (q : X → s), Measurable q ∧ ∀ x, dist x (q x : X) ≤ e := by
  classical
  obtain ⟨k,_,hk,hcover⟩ := finite_cover_balls_of_compact (s := (Set.univ : Set X)) isCompact_univ he
  let s := hk.toFinset
  have choose (t : Finset X) : ∃ g : X → X, Measurable g ∧
      ∀ x, (∃ a ∈ t, dist x a < e) → g x ∈ t ∧ dist x (g x) < e := by
    induction t using Finset.induction_on with
    | empty => exact ⟨id,measurable_id,by simp⟩
    | @insert a t ha ih =>
      obtain ⟨g,hg,h⟩ := ih
      let f (x : X) := if x ∈ ball a e then a else g x
      refine ⟨f,measurable_const.ite measurableSet_ball hg,?_⟩
      intro x hx
      by_cases b : x ∈ ball a e
      · simp only [f,if_pos b];exact ⟨Finset.mem_insert_self _ _,b⟩
      · obtain ⟨u,hu,hd⟩ := hx
        have hn : u ≠ a := fun hh => b (hh ▸ hd)
        obtain ⟨hm,hr⟩ := h x ⟨u,(Finset.mem_insert.mp hu).resolve_left hn,hd⟩
        simp only [f,if_neg b];exact ⟨Finset.mem_insert_of_mem hm,hr⟩
  obtain ⟨g,hg,h⟩ := choose s
  have spec (x : X) : g x ∈ s ∧ dist x (g x) < e := by
    have member := hcover (Set.mem_univ x)
    simp only [mem_iUnion] at member
    obtain ⟨z,hz,hd⟩ := member
    exact h x ⟨z,hk.mem_toFinset.mpr hz,hd⟩
  exact ⟨s,fun x => ⟨g x,(spec x).1⟩,hg.subtype_mk,fun x => (spec x).2.le⟩

theorem extend_probe (s : Finset X) (g : Probe s) :
    ∃ f : Probe X, ∀ y : s, f.val y.val = g.val y := by
  classical
  let h (x : X) := if hx : x ∈ s then g.val ⟨x,hx⟩ else 0
  have hl : LipschitzOnWith 1 h (s : Set X) := by
    intro x hx y hy
    change x ∈ s at hx
    change y ∈ s at hy
    simpa [h,hx,hy] using g.property (⟨x,hx⟩ : s) ⟨y,hy⟩
  obtain ⟨f,hf,he⟩ := hl.extend_real
  exact ⟨⟨f,hf⟩,fun y => by simpa [h,y.property] using (he y.property).symm⟩

theorem compare_scores {n : ℕ} (μ : Measure X) [IsProbabilityMeasure μ] (s : Finset X)
    (q : X → s) (hq : Measurable q) (e : ℝ) (h : ∀ x, dist x (q x : X) ≤ e)
    (x : Fin (n+1) → X) (f : Probe X) (g : Probe s) (agree : ∀ y : s, f.val y = g.val y) :
    |score μ x f - score (μ.map q) (q ∘ x) g| ≤ 2*e := by
  let : IsProbabilityMeasure (μ.map q) := Measure.isProbabilityMeasure_map hq.aemeasurable
  have point (y : X) : |f.val y-g.val (q y)| ≤ e := by
    rw [← agree,← Real.dist_eq]
    exact (by simpa using f.property.dist_le_mul y (q y) : dist (f.val y) (f.val (q y)) ≤ dist y (q y : X)).trans (h y)
  have hi := f.2.continuous.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have hj := g.2.continuous.integrable_of_hasCompactSupport (μ := μ.map q) (HasCompactSupport.of_compactSpace _)
  have hj' := (integrable_map_measure g.2.continuous.aestronglyMeasurable hq.aemeasurable).mp hj
  have canon : ∫ z, g.val z ∂(μ.map q) = ∫ y, g.val (q y) ∂μ :=
    integral_map hq.aemeasurable g.2.continuous.aestronglyMeasurable
  have bound := norm_integral_le_of_norm_le_const (μ := μ) (f := fun y => f.val y - (g.val ∘ q) y) (C := e)
    (Filter.Eventually.of_forall (fun y => (point y : ‖f.val y - (g.val ∘ q) y‖ ≤ e)))
  rw [integral_sub hi hj'] at bound
  simp only [Measure.real,measure_univ,ENNReal.toReal_one,mul_one,Real.norm_eq_abs,abs_le] at bound
  have h1 := avg_shift_le (u := fun i => f.val (x i)) (v := fun i => g.val (q (x i))) (e := e) (fun i => by have := (abs_le.mp (point (x i))).2;linarith)
  have h2 := avg_shift_le (u := fun i => g.val (q (x i))) (v := fun i => f.val (x i)) (e := e) (fun i => (show g.val (q (x i)) ≤ f.val (x i)+e by have := (abs_le.mp (point (x i))).1;linarith))
  unfold score
  rw [canon,abs_le]
  change - (2*e) ≤ _ ∧ _ ≤ 2*e
  dsimp only [Function.comp_apply] at *
  constructor <;> linarith

theorem compare_costs {n : ℕ} (μ : Measure X) [IsProbabilityMeasure μ] (s : Finset X)
    (q : X → s) (hq : Measurable q) (e : ℝ) (h : ∀ x, dist x (q x : X) ≤ e)
    (x : Fin (n+1) → X) :
    |wOne μ x - wOne (μ.map q) (q ∘ x)| ≤ 2*e := by
  let : IsProbabilityMeasure (μ.map q) := Measure.isProbabilityMeasure_map hq.aemeasurable
  let : Nonempty (Probe X) := probes_nonempty
  let : Nonempty (Probe s) := probes_nonempty
  have h1 : wOne μ x ≤ wOne (μ.map q) (q ∘ x) + 2*e := by
    apply ciSup_le
    intro f
    let g : Probe s := ⟨fun y => f.val y.val, fun u v => f.2 u.val v.val⟩
    have h2 := abs_le.mp (compare_scores μ s q hq e h x f g (fun _ => rfl))
    have hh : score (μ.map q) (q ∘ x) g ≤ wOne (μ.map q) (q ∘ x) := le_ciSup (score_bdd _ _) _
    linarith
  have h2 : wOne (μ.map q) (q ∘ x) ≤ wOne μ x + 2*e := by
    apply ciSup_le
    intro g
    obtain ⟨f,hf⟩ := extend_probe s g
    have he := abs_le.mp (compare_scores μ s q hq e h x f g hf)
    have hh : score μ x f ≤ wOne μ x := le_ciSup (score_bdd _ _) _
    linarith
  rw [abs_le];constructor <;> linarith
end

section
variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

theorem discrete_formula {n : ℕ} (s : Finset X) (ν : Measure s) [IsProbabilityMeasure ν] :
    expectation n ν = estimate n s (fun j => ν.real {j}) := by
  classical
  unfold expectation estimate
  rw [integral_fintype Integrable.of_finite]
  apply Finset.sum_congr rfl
  intro z _
  have ht : wOne ν z = finiteLP (fun j => ν.real {j}) z := by
    unfold wOne finiteLP score
    congr 1
    funext f
    simp [integral_fintype (μ := ν) (f := f.val) Integrable.of_finite,smul_eq_mul]
  simp only [ht,Measure.real,Measure.pi_singleton,ENNReal.toReal_prod,smul_eq_mul]

theorem expectation_error (n : ℕ) (μ : Measure X) [IsProbabilityMeasure μ] (s : Finset X)
    (q : X → s) (hq : Measurable q) (e : ℝ) (h : ∀ x, dist x (q x : X) ≤ e) :
    |expectation n μ - estimate n s (cellProb μ q)| ≤ 2*e := by
  let ν := μ.map q
  let : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hq.aemeasurable
  let P := (Measure.pi (fun _ : Fin (n+1) => μ))
  let Q := (Measure.pi (fun _ : Fin (n+1) => ν))
  let transform (x : Fin (n+1) → X) := q ∘ x
  have hm : Measurable transform := measurable_pi_lambda _ (fun i => hq.comp (measurable_pi_apply i))
  have mapQ : P.map transform = Q := Measure.pi_map_pi (fun _ => hq.aemeasurable)
  have hw : Continuous (wOne (n := n) μ) := (wOne_lipschitz _).continuous
  have hw' : Continuous (wOne (n := n) ν) := (wOne_lipschitz _).continuous
  have hQ : Integrable (wOne (n := n) ν) (P.map transform) := by
    rw [mapQ];exact Integrable.of_finite
  have hh := (integrable_map_measure hw'.aestronglyMeasurable hm.aemeasurable).mp hQ
  have inteq : expectation n ν = ∫ x, wOne ν (transform x) ∂P := by
    change (∫ v, wOne ν v ∂Q) = _
    rw [← mapQ,integral_map hm.aemeasurable hw'.aestronglyMeasurable]
  have prob : (fun j => ν.real {j}) = cellProb μ q := by
    funext j
    simp [ν,cellProb,Measure.real,Measure.map_apply hq (measurableSet_singleton j)]
  rw [← prob,← discrete_formula,inteq]
  unfold expectation
  change |(∫ x, wOne μ x ∂P) - (∫ x, (wOne ν ∘ transform) x ∂P)| ≤ _
  rw [← integral_sub (hw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hh]
  have bound := norm_integral_le_of_norm_le_const (μ := P) (f := fun x => wOne μ x - (wOne ν ∘ transform) x) (C := 2*e)
    (Filter.Eventually.of_forall (fun x => (compare_costs μ s q hq e h x :
      ‖wOne μ x - (wOne ν ∘ transform) x‖ ≤ 2*e)))
  simpa [Measure.real] using bound

theorem one_sample (μ : Measure X) [IsProbabilityMeasure μ] :
    expectation 0 μ = ∫ x, ∫ y, dist x y ∂μ ∂μ := by
  have ident (v : Fin (0+1) → X) : wOne μ v = ∫ y, dist (v 0) y ∂μ := by
    let : Nonempty (Probe X) := probes_nonempty
    have simpl (f : Probe X) : score μ v f = f.val (v 0) - ∫ y, f.val y ∂μ := by simp [score,avg]
    apply le_antisymm
    · apply ciSup_le
      intro f
      rw [simpl]
      have fi := f.2.continuous.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
      have di := (LipschitzWith.dist_right (v 0)).continuous.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
      have le := integral_mono (integrable_const (f.val (v 0))) (fi.add di) (fun y => probe_le f (v 0) y)
      simp only [Pi.add_apply] at le
      rw [integral_add fi di] at le
      simpa [Measure.real,sub_le_iff_le_add,add_comm] using le
    · let g : Probe X := ⟨fun y => -dist (v 0) y,(LipschitzWith.dist_right (v 0)).neg⟩
      have h : score μ v g ≤ wOne μ v := le_ciSup (score_bdd _ _) g
      simpa [simpl,g,integral_neg] using h
  simp only [expectation,ident]
  have hm : StronglyMeasurable (fun x : X => ∫ y, dist x y ∂μ) :=
    (show Continuous (fun z : X × X => dist z.1 z.2) by fun_prop).stronglyMeasurable.integral_prod_right'
  calc
    _ = ∫ x, (∫ y, dist x y ∂μ) ∂((Measure.pi (fun _ : Fin (0+1) => μ)).map (Function.eval 0)) :=
      (integral_map (measurable_pi_apply 0).aemeasurable hm.aestronglyMeasurable).symm
    _ = _ := by rw [(measurePreserving_eval (μ := fun _ : Fin (0+1) => μ) 0).map_eq]

theorem full : ∀ (X : Type*) [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (n : ℕ),
    expectation 0 μ = (∫ x, ∫ y, dist x y ∂μ ∂μ) ∧
    (∀ e : ℝ, 0 < e → ∃ (s : Finset X) (q : X → s), Measurable q ∧ ∀ x, dist x (q x : X) ≤ e) ∧
    (∀ (s : Finset X) (q : X → s), Measurable q → ∀ e : ℝ, (∀ x, dist x (q x : X) ≤ e) →
      |expectation n μ - estimate n s (cellProb μ q)| ≤ 2*e) ∧
    ∀ (s : ℕ → Finset X) (q : ∀ k, X → s k) (e : ℕ → ℝ),
      (∀ k, Measurable (q k)) → (∀ k x, dist x (q k x : X) ≤ e k) → Tendsto e atTop (𝓝 0) →
      Tendsto (fun k => estimate n (s k) (cellProb μ (q k))) atTop (𝓝 (expectation n μ)) := by
  intro X _ _ _ _ μ _ n
  refine ⟨one_sample μ,exists_quantizer,fun s q hq e h => expectation_error n μ s q hq e h,?_⟩
  intro s q e hm hr he
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (g := fun k => 2*e k) (fun _ => dist_nonneg)
  · intro k
    rw [dist_comm,Real.dist_eq]
    exact expectation_error n μ (s k) (q k) (hm k) (e k) (hr k)
  · simpa using he.const_mul 2
end

end OMA.S_mo_186348

theorem OMA.solution : type_of% @OMA.S_mo_186348.main := by
  exact OMA.S_mo_186348.full
