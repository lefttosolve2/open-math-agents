import OMAStatements.S_mo_232921
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Filter MeasureTheory Set OMA.S_mo_232921
open scoped Topology RealInnerProductSpace Classical

private theorem mixing {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (Y : ℕ → E) (B : ℝ) (hb : 0 < B) (hY : ∀ n, ‖Y n‖ ≤ B)
    (h : ∀ i, Tendsto (fun n => ⟪Y i, Y n⟫) atTop (𝓝 0)) (v : E) :
    Tendsto (fun n => ⟪v, Y n⟫) atTop (𝓝 0) := by
  let K : Submodule ℝ E :=
    { carrier := {u | Tendsto (fun n => ⟪u,Y n⟫) atTop (𝓝 0)}
      zero_mem' := by simp
      add_mem' := by
        intro a b ha hb'
        simp only [mem_ofPred_eq] at *
        simpa [inner_add_left] using ha.add hb'
      smul_mem' := by
        intro c a ha
        simp only [mem_ofPred_eq] at *
        simpa [real_inner_smul_left] using ha.const_mul c }
  let L := K.topologicalClosure
  have : CompleteSpace L := K.isClosed_topologicalClosure.completeSpace_coe
  let z := L.starProjection v
  have hz : z ∈ closure (K : Set E) := L.starProjection_apply_mem _
  have eq (n : ℕ) : ⟪v,Y n⟫ = ⟪z,Y n⟫ := by
    have hh := L.starProjection_inner_eq_zero v (Y n)
      (K.le_topologicalClosure (show Y n ∈ K from h n))
    exact sub_eq_zero.mp (by rw [← inner_sub_left]; exact hh)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨w, hw, hdist⟩ := Metric.mem_closure_iff.mp hz (ε/2/B) (by positivity)
  have hw' : Tendsto (fun n => ⟪w,Y n⟫) atTop (𝓝 0) := hw
  filter_upwards [Metric.tendsto_nhds.mp hw' (ε/2) (by positivity)] with n hn
  rw [eq]
  have h1 : dist ⟪z,Y n⟫ ⟪w,Y n⟫ < ε/2 := by
    rw [Real.dist_eq, ← inner_sub_left]
    rw [dist_eq_norm, lt_div_iff₀ hb] at hdist
    exact (abs_real_inner_le_norm _ _).trans_lt
      ((mul_le_mul_of_nonneg_left (hY n) (norm_nonneg _)).trans_lt hdist)
  exact (dist_triangle _ ⟪w,Y n⟫ _).trans_lt (by linarith)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem discreteClock (Z : ℕ → ℝ → Ω → ℝ) (Y : ℕ → ℝ → Lp ℝ 2 P)
    (B : ℝ) (hb : 0 < B) (hZ : ∀ n x ω, |Z n x ω| ≤ B)
    (hY : ∀ n x, Y n x =ᵐ[P] Z n x)
    (hm : ∀ x i, Tendsto (fun n => ⟪Y i x, Y n x⟫) atTop (𝓝 0))
    (q : SimpleFunc Ω ℝ) :
    (∀ n, Integrable (fun ω => Z n (q ω) ω) P) ∧
    Tendsto (fun n => ∫ ω, Z n (q ω) ω ∂P) atTop (𝓝 0) := by
  let f := fun (x : ℝ) (n : ℕ) => (q ⁻¹' {x}).indicator (Z n x)
  have e (ω : Ω) (n : ℕ) : Z n (q ω) ω = ∑ x ∈ q.range, f x n ω := by
    rw [Finset.sum_eq_single_of_mem (q ω) (q.mem_range_self ω)]
    · simp [f]
    · intro y _ hne
      simp [f, Ne.symm hne]
  have hi (x : ℝ) (n : ℕ) : Integrable (f x n) P :=
    (((Lp.memLp (Y n x)).integrable (by norm_num)).congr (hY n x)).indicator
      (q.measurableSet_fiber x)
  have ht (x : ℝ) : Tendsto (fun n => ∫ ω, f x n ω ∂P) atTop (𝓝 0) := by
    have bound (n : ℕ) : ‖Y n x‖ ≤ B := by
      have hh : ∀ᵐ ω ∂P, ‖Y n x ω‖ ≤ B := by
        filter_upwards [hY n x] with ω ho
        rw [ho, Real.norm_eq_abs]
        exact hZ _ _ _
      simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound hb.le hh
    have hf := q.measurableSet_fiber x
    have inf := measure_ne_top P (q ⁻¹' {x})
    apply (mixing (fun n => Y n x) B hb bound (hm x) (indicatorConstLp 2 hf inf (1:ℝ))).congr'
    filter_upwards with n
    unfold f
    rw [L2.inner_indicatorConstLp_one, integral_indicator hf]
    exact integral_congr_ae (ae_restrict_of_ae (hY n x))
  constructor
  · intro n
    simp_rw [e]
    exact integrable_finsetSum _ fun i _ => hi i n
  · have hh := tendsto_finsetSum q.range fun i _ => ht i
    simp only [Finset.sum_const_zero] at hh
    apply hh.congr'
    filter_upwards with n
    simp_rw [e]
    exact (integral_finsetSum _ fun i _ => hi i n).symm

private noncomputable def fee (B : ℝ) (s : Set Ω) : Ω → ℝ :=
  sᶜ.indicator (fun _ => 2 * B)

private theorem feeInt (B : ℝ) {s : Set Ω} (hs : MeasurableSet s) :
    Integrable (fee B s) P := (integrable_const _).indicator hs.compl

private theorem fees (B : ℝ) (s : ℕ → Set Ω) (hs : ∀ n, MeasurableSet (s n))
    (h : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∈ s n) :
    Tendsto (fun n => ∫ ω, fee B (s n) ω ∂P) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => ∫ ω, fee B (s n) ω ∂P) atTop (𝓝 (∫ _ω, (0:ℝ) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖2*B‖)
      (fun n => (feeInt B (P := P) (hs n)).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun ω => ?_) ?_
    · by_cases hm : ω ∈ s n <;> simp [fee, hm]
    · filter_upwards [h] with ω hω
      apply tendsto_const_nhds.congr'
      filter_upwards [hω] with n hn
      simp [fee, hn]
  simpa using ht

theorem OMA.solution : type_of% @OMA.S_mo_232921.main := by
  intro Ω _ P _ Z Y B k h hB hZ hY hm he hk hh ht hi
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let c := ε / 6
  have hc : 0 < c := by unfold c; positivity
  let small := fun n : ℕ => {ω | |h ω| < (n : ℝ)}
  have ms (n : ℕ) : MeasurableSet (small n) :=
    measurableSet_lt ((continuous_abs.measurable).comp hh) measurable_const
  have hs : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∈ small n :=
    ae_of_all _ fun ω => tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop |h ω|)
  obtain ⟨m,hm'⟩ := ((fees B _ ms hs).eventually (gt_mem_nhds hc)).exists
  obtain ⟨δ,hd,hmod⟩ := he (m+1) (by positivity) c hc
  let d := min 1 (δ/2)
  have dp : 0 < d := by unfold d; positivity
  let close := fun (q : Ω → ℝ) => {ω | |q ω - h ω| < d}
  have mc {q : Ω → ℝ} (hq : Measurable q) : MeasurableSet (close q) :=
    measurableSet_lt (continuous_abs.measurable.comp (hq.sub hh)) measurable_const
  have near (q : ℕ → Ω → ℝ) (mq : ∀ n, Measurable (q n))
      (hq : ∀ᵐ ω ∂P, Tendsto (fun n => q n ω) atTop (𝓝 (h ω))) :
      ∀ᶠ n in atTop, (∫ ω, fee B (close (q n)) ω ∂P) < c := by
    apply (fees B (fun n => close (q n)) (fun n => mc (mq n)) _).eventually (gt_mem_nhds hc)
    filter_upwards [hq] with ω hω
    simpa only [close, mem_ofPred_eq, Real.dist_eq] using Metric.tendsto_nhds.mp hω d dp
  let Q := SimpleFunc.approxOn h hh (Set.univ : Set ℝ) 0 (mem_univ _)
  have hq : ∀ᵐ ω ∂P, Tendsto (fun n => Q n ω) atTop (𝓝 (h ω)) :=
    ae_of_all _ fun _ => SimpleFunc.tendsto_approxOn hh (mem_univ _) (by simp)
  obtain ⟨j,hj⟩ := (near (fun n => Q n) (fun n => (Q n).measurable) hq).exists
  let q := Q j
  obtain ⟨iq,lim⟩ := discreteClock Z Y B hB hZ hY hm q
  filter_upwards [near k hk ht, hmod, Metric.tendsto_nhds.mp lim c hc] with n hn hw hlim
  obtain ⟨W,iw,ew,hw⟩ := hw
  let R := fee B (small m)
  let A := fee B (close q)
  let D := fee B (close (k n))
  have ir : Integrable R P := feeInt B (ms m)
  have ia : Integrable A P := feeInt B (mc q.measurable)
  have id' : Integrable D P := feeInt B (mc (hk n))
  have bound (ω : Ω) : ‖Z n (k n ω) ω - Z n (q ω) ω‖ ≤ W ω + R ω + A ω + D ω := by
    have bw : 0 ≤ W ω := (abs_nonneg _).trans (hw ω 0 0
      (by rw [abs_zero]; positivity) (by rw [abs_zero]; positivity) (by simpa using hd))
    have bc : |Z n (k n ω) ω - Z n (q ω) ω| ≤ 2*B := by
      rw [sub_eq_add_neg]
      apply (abs_add_le _ _).trans
      rw [abs_neg]
      linarith [hZ n (k n ω) ω, hZ n (q ω) ω]
    rw [Real.norm_eq_abs]
    have nn (s : Set Ω) : 0 ≤ fee B s ω := indicator_nonneg (fun _ _ => by positivity) _
    by_cases hr : ω ∈ small m
    case neg =>
      have er : R ω = 2*B := by simp [R,fee,hr]
      linarith [show 0 ≤ A ω from nn _, show 0 ≤ D ω from nn _]
    by_cases ha : ω ∈ close q
    case neg =>
      have ea : A ω = 2*B := by simp [A,fee,ha]
      linarith [show 0 ≤ R ω from nn _, show 0 ≤ D ω from nn _]
    by_cases hd' : ω ∈ close (k n)
    case neg =>
      have ed : D ω = 2*B := by simp [D,fee,hd']
      linarith [show 0 ≤ R ω from nn _, show 0 ≤ A ω from nn _]
    change |h ω| < (m:ℝ) at hr
    change |q ω - h ω| < d at ha
    change |k n ω - h ω| < d at hd'
    have h1 : d ≤ 1 := min_le_left _ _
    have h2 : d ≤ δ/2 := min_le_right _ _
    have hw' := hw ω (k n ω) (q ω)
      (abs_le.mpr (by constructor <;> linarith [(abs_lt.mp hr).1, (abs_lt.mp hr).2,
        (abs_lt.mp hd').1, (abs_lt.mp hd').2]))
      (abs_le.mpr (by constructor <;> linarith [(abs_lt.mp hr).1, (abs_lt.mp hr).2,
        (abs_lt.mp ha).1, (abs_lt.mp ha).2]))
      (abs_lt.mpr (by constructor <;> linarith [(abs_lt.mp hd').1, (abs_lt.mp hd').2,
        (abs_lt.mp ha).1, (abs_lt.mp ha).2]))
    linarith [show 0 ≤ R ω from nn _, show 0 ≤ A ω from nn _, show 0 ≤ D ω from nn _]
  have hbound := norm_integral_le_of_norm_le (((iw.add ir).add ia).add id')
    (ae_of_all P bound)
  rw [integral_sub (hi n) (iq n)] at hbound
  have wr : Integrable (fun ω => W ω + R ω) P := iw.add ir
  have wra : Integrable (fun ω => W ω + R ω + A ω) P := wr.add ia
  simp only [Pi.add_apply, Real.norm_eq_abs] at hbound
  rw [integral_add wra id', integral_add wr ia, integral_add iw ir] at hbound
  rw [Real.dist_eq, sub_zero] at hlim ⊢
  change (∫ ω, R ω ∂P) < c at hm'
  change (∫ ω, A ω ∂P) < c at hj
  change (∫ ω, D ω ∂P) < c at hn
  apply abs_lt.mpr
  constructor <;> linarith [(abs_le.mp hbound).1, (abs_le.mp hbound).2,
    (abs_lt.mp hlim).1, (abs_lt.mp hlim).2, show 6*c = ε by unfold c; ring]
