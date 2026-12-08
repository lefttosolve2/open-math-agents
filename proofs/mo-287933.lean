import OMAStatements.S_mo_287933

open OMA.S_mo_287933 MeasureTheory Set Filter ProbabilityTheory Asymptotics
open scoped RealInnerProductSpace Topology
namespace Galactic
variable {n : ℕ}
abbrev Conf (n : ℕ) := Fin n → DiskData
abbrev Witness (n : ℕ) := E3 × E3 × (Fin n → ℝ)
def OnDisk (d : DiskData) (a v : E3) (t : ℝ) := dist (a + t • v) d.1 ≤ 1 ∧ ⟪a + t • v - d.1, (d.2 : E3)⟫ = 0

lemma count_le_n (d : Conf n) (a v : E3) : piercingCount d a v ≤ n := by
  classical
  simpa [piercingCount] using (Finset.card_filter_le (s := (Finset.univ : Finset (Fin n))) (p := fun i => Pierces (d i) a v))
def counts (d : Conf n) : Set ℕ := {k | ∃ a v : E3, v ≠ 0 ∧ piercingCount d a v = k}
lemma bounded (d : Conf n) : BddAbove (counts d) := by
  refine ⟨n, ?_⟩
  rintro k ⟨a,v,_,rfl⟩
  exact count_le_n d a v
lemma count_le (d : Conf n) (a v : E3) (hv : v ≠ 0) : piercingCount d a v ≤ maxPiercings d := le_csSup (bounded d) (show _ ∈ counts d from ⟨a,v,hv,rfl⟩)
lemma attain (d : Conf n) : ∃ a v : E3, ‖v‖ = 1 ∧ piercingCount d a v = maxPiercings d := by
  classical
  obtain ⟨v, hv⟩ := exists_ne (0 : E3)
  have hn : (counts d).Nonempty := ⟨_,0,v,hv,rfl⟩
  obtain ⟨a,w,hw,he⟩ := (show maxPiercings d ∈ counts d from Nat.sSup_mem hn (bounded d))
  refine ⟨a, ‖w‖⁻¹ • w, by simp [norm_smul, hw], ?_⟩
  rw [← he]
  unfold piercingCount
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t * ‖w‖⁻¹, by simpa [smul_smul] using ht⟩
  · rintro ⟨t, ht⟩
    exact ⟨t * ‖w‖, by simpa [smul_smul, mul_assoc, hw] using ht⟩
lemma max_le_n (d : Conf n) : maxPiercings d ≤ n := by
  obtain ⟨a,v,_,he⟩ := attain d
  exact he ▸ count_le_n d a v

def Feas (d : Conf n) (s : Finset (Fin n)) := ∃ a v : E3, ‖v‖ = 1 ∧ ∀ i ∈ s, Pierces (d i) a v
lemma meas_feas (s : Finset (Fin n)) : MeasurableSet {d : Conf n | Feas d s} := by
  classical
  let F : Set (Conf n × Witness n) := {z | ‖z.2.2.1‖ = 1 ∧ ∀ i ∈ s, OnDisk (z.1 i) z.2.1 z.2.2.1 (z.2.2.2 i)}
  have hc : IsClosed F := by
    apply IsClosed.inter (isClosed_eq (by fun_prop) (by fun_prop))
    change IsClosed {z : Conf n × Witness n | ∀ i ∈ s, OnDisk (z.1 i) z.2.1 z.2.2.1 (z.2.2.2 i)}
    simp only [ofPred_forall]
    apply isClosed_iInter; intro i
    apply isClosed_iInter; intro hi
    unfold OnDisk
    rw [Set.ofPred_and]
    exact (isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop))
  have hs := (isSigmaCompact_univ (X := Conf n × Witness n)).of_isClosed_subset hc (subset_univ _)
  have hm := hs.image continuous_fst
  have he : {d : Conf n | Feas d s} = Prod.fst '' F := by
    ext d
    constructor
    · rintro ⟨a,v,hv,h⟩
      choose! t ht using h
      exact ⟨(d,a,v,t),⟨hv,ht⟩,rfl⟩
    · rintro ⟨⟨d,a,v,t⟩, ⟨hv,ht⟩,rfl⟩
      exact ⟨a,v,hv,fun i hi => ⟨t i,ht i hi⟩⟩
  rw [he]
  obtain ⟨K,hK,heq⟩ := hm
  rw [← heq]
  exact MeasurableSet.iUnion (fun i => (hK i).isClosed.measurableSet)
lemma max_meas : Measurable (maxPiercings (n := n)) := by
  classical
  have hm (k : ℕ) : MeasurableSet {d : Conf n | k ≤ maxPiercings d} := by
    have he : {d : Conf n | k ≤ maxPiercings d} = ⋃ s : {s : Finset (Fin n) // k ≤ s.card}, {d | Feas d s.val} := by
      ext d
      simp only [mem_ofPred_eq,mem_iUnion]
      constructor
      · intro hk
        obtain ⟨a,v,hv,he⟩ := attain d
        exact ⟨⟨_,hk.trans_eq he.symm⟩,a,v,hv,fun i hi => (Finset.mem_filter.mp hi).2⟩
      · rintro ⟨⟨s,hs⟩,a,v,hv,h⟩
        exact hs.trans ((Finset.card_le_card (show s ⊆ Finset.univ.filter (fun i => Pierces (d i) a v) from fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h i hi⟩)).trans (count_le d a v (by intro e; simp [e] at hv)))
    rw [he]
    exact MeasurableSet.iUnion fun s => meas_feas s.val
  apply measurable_to_countable'
  intro k
  convert (hm k).diff (hm (k+1)) using 1
  ext d
  simp only [mem_preimage, mem_singleton_iff, Set.mem_sdiff, mem_ofPred_eq]
  omega

lemma interior_hits (z : DiskData) : z ∈ interior {d : DiskData | Pierces d z.1 (z.2 : E3)} := by
  let v : E3 := z.2
  have hn : ‖v‖ = 1 := by simp [v]
  let den (d : DiskData) := ⟪v, (d.2 : E3)⟫
  let t (d : DiskData) := ⟪d.1 - z.1, (d.2 : E3)⟫ / den d
  have hd : den z ≠ 0 := by simp [den, show (z.2 : E3) = v from rfl, hn]
  have hc : Continuous den := by unfold den; fun_prop
  have ht : ContinuousAt t z := by unfold t; exact ContinuousAt.div (by fun_prop) hc.continuousAt hd
  have hz : t z = 0 := by simp [t]
  have hh : ContinuousAt (fun d : DiskData => dist (z.1 + t d • v) d.1) z := by fun_prop
  have he := hh.eventually_lt (g := fun _ => (1 : ℝ)) continuousAt_const (by simp [hz])
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [he, hc.continuousAt.eventually_ne hd] with d h hd'
  refine ⟨t d, h.le, ?_⟩
  change ⟪z.1 + t d • v - d.1, (d.2 : E3)⟫ = 0
  rw [show z.1 + t d • v - d.1 = t d • v - (d.1 - z.1) by abel, inner_sub_left, real_inner_smul_left]
  change t d * den d - _ = 0
  simp [t, hd']
lemma positive_hits (μ : Measure DiskData) [IsProbabilityMeasure μ] : ∃ a v : E3, ∃ U : Set DiskData, v ≠ 0 ∧ MeasurableSet U ∧ 0 < μ.real U ∧ ∀ d ∈ U, Pierces d a v := by
  obtain ⟨z,hz⟩ := μ.nonempty_support (NeZero.ne μ)
  let S := {d : DiskData | Pierces d z.1 (z.2 : E3)}
  refine ⟨z.1,z.2,interior S, ?_, isOpen_interior.measurableSet, ?_, fun d hd => (interior_subset : interior S ⊆ S) hd⟩
  · exact Metric.ne_of_mem_sphere z.2.property one_ne_zero
  · apply ENNReal.toReal_pos _ (measure_ne_top _ _)
    exact ((Measure.mem_support_iff_forall z).mp hz _ (isOpen_interior.mem_nhds (interior_hits z))).ne'
lemma prob (R : ℝ) (h : 1 < R) : IsProbabilityMeasure ((cond (volume : Measure E3) (Metric.closedBall 0 R)).prod (cond (volume : Measure E3).toSphere Set.univ)) := by
  have hp : 0 < R := by linarith
  have hb : 0 < (volume : Measure E3) (Metric.ball 0 R) := Metric.isOpen_ball.measure_pos _ (Metric.nonempty_ball.mpr hp)
  have : IsProbabilityMeasure (cond (volume : Measure E3) (Metric.closedBall 0 R)) := cond_isProbabilityMeasure_of_finite (hb.trans_le (measure_mono Metric.ball_subset_closedBall)).ne' ((isCompact_closedBall (0 : E3) R).measure_lt_top).ne
  have : IsProbabilityMeasure (cond (volume : Measure E3).toSphere Set.univ) := cond_isProbabilityMeasure (μ := (volume : Measure E3).toSphere) (by exact Measure.measure_univ_ne_zero.mpr ((volume : Measure E3).toSphere_ne_zero))
  infer_instance
lemma exp_bounds (μ : Measure DiskData) [IsProbabilityMeasure μ] (a v : E3) (hv : v ≠ 0) (U : Set DiskData) (hU : MeasurableSet U) (hit : ∀ d ∈ U, Pierces d a v) : let ν := Measure.pi (fun _ : Fin n => μ); (n : ℝ) * μ.real U ≤ (∫ d, (maxPiercings d : ℝ) ∂ν) ∧ (∫ d, (maxPiercings d : ℝ) ∂ν) ≤ n := by
  classical
  let ν := Measure.pi (fun _ : Fin n => μ)
  change _ ≤ (∫ d, (maxPiercings d : ℝ) ∂ν) ∧ _
  have hb (d : Conf n) : (maxPiercings d : ℝ) ≤ n := by exact_mod_cast max_le_n d
  have hm' : Measurable (fun d : Conf n => (maxPiercings d : ℝ)) := (measurable_of_countable (f := fun n : ℕ => (n : ℝ))).comp max_meas
  have hint : Integrable (fun d : Conf n => (maxPiercings d : ℝ)) ν := (integrable_const (n : ℝ)).mono' hm'.aestronglyMeasurable (Eventually.of_forall fun d => by simpa using hb d)
  let A (i : Fin n) : Set (Conf n) := (fun d => d i) ⁻¹' U
  have hA (i : Fin n) : MeasurableSet (A i) := (measurable_pi_apply i) hU
  let f (i : Fin n) := (A i).indicator (fun _ => (1 : ℝ))
  have hi (i : Fin n) : Integrable (f i) ν := (integrable_const _).indicator (hA i)
  have he (i : Fin n) : (∫ d, f i d ∂ν) = μ.real U := by
    rw [show (∫ d, f i d ∂ν) = ν.real (A i) by simp [f,integral_indicator (hA i)]]
    exact congrArg ENNReal.toReal ((measurePreserving_eval (fun _ : Fin n => μ) i).measure_preimage hU.nullMeasurableSet)
  constructor
  · calc
      _ = ∑ i : Fin n, ∫ d, f i d ∂ν := by simp [he]
      _ = ∫ d, ∑ i : Fin n, f i d ∂ν := (integral_finsetSum _ (fun i _ => hi i)).symm
      _ ≤ _ := by
        apply integral_mono (integrable_finsetSum _ (fun i _ => hi i)) hint
        intro d
        calc
          _ = ((Finset.univ.filter (fun i => d i ∈ U)).card : ℝ) := by simp [f,A,Set.indicator_apply,Finset.sum_boole]
          _ ≤ (piercingCount d a v : ℝ) := by
            apply Nat.cast_le.mpr
            apply Finset.card_le_card
            intro i hi
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit (d i) (Finset.mem_filter.mp hi).2⟩
          _ ≤ _ := Nat.cast_le.mpr (count_le d a v hv)
  · simpa using integral_mono hint (integrable_const (n : ℝ)) hb
lemma growth (R : ℝ) (hR : 1 < R) : IsTheta atTop (expectedMax R) (fun n : ℕ => (n : ℝ)) := by
  let μ := (cond (volume : Measure E3) (Metric.closedBall 0 R)).prod (cond (volume : Measure E3).toSphere Set.univ)
  have : IsProbabilityMeasure μ := prob R hR
  obtain ⟨a,v,U,hv,hU,hc,hit⟩ := positive_hits μ
  have h (n : ℕ) : (n : ℝ) * μ.real U ≤ expectedMax R n ∧ expectedMax R n ≤ n := exp_bounds μ a v hv U hU hit
  have h0 (n) : 0 ≤ expectedMax R n := le_trans (mul_nonneg (Nat.cast_nonneg n) hc.le) (h n).1
  constructor
  · apply isBigO_of_le
    intro n
    simpa [Real.norm_eq_abs,abs_of_nonneg (h0 n)] using (h n).2
  · apply IsBigO.of_bound (μ.real U)⁻¹ (Eventually.of_forall ?_)
    intro n
    simp only [Real.norm_eq_abs,abs_of_nonneg (h0 n), Nat.abs_cast]
    rw [inv_mul_eq_div]
    exact (le_div_iff₀ hc).mpr (h n).1

abbrev base (x : LineVar n → ℝ) : E3 := WithLp.toLp 2 fun j => x (Sum.inl j)
abbrev dir (x : LineVar n → ℝ) : E3 := WithLp.toLp 2 fun j => x (Sum.inr (Sum.inl j))
abbrev tm (x : LineVar n → ℝ) (i : Fin n) := x (Sum.inr (Sum.inr i))
lemma sat_iff (d : Conf n) (s : List (Fin n)) (x : LineVar n → ℝ) : Satisfies (piercingSystem d s).1 (piercingSystem d s).2 x ↔ ‖dir x‖ = 1 ∧ ∀ i ∈ s, OnDisk (d i) (base x) (dir x) (tm x i) := by
  classical
  let off (i : Fin n) := base x + tm x i • dir x - (d i).1
  have hn : ‖dir x‖ ^ 2 = ∑ j : Fin 3, x (Sum.inr (Sum.inl j)) ^ 2 := EuclideanSpace.real_norm_sq_eq _
  have hr (i) : ‖off i‖ ^ 2 = ∑ j : Fin 3, (x (Sum.inl j) + tm x i * x (Sum.inr (Sum.inl j)) - (d i).1.ofLp j)^2 := EuclideanSpace.real_norm_sq_eq _
  have hp (i) : ⟪off i, ((d i).2 : E3)⟫ = ∑ j : Fin 3, ((d i).2 : E3).ofLp j * (x (Sum.inl j) + tm x i * x (Sum.inr (Sum.inl j)) - (d i).1.ofLp j) := by rfl
  have h1 : ‖dir x‖ ^ 2 - 1 = 0 ↔ ‖dir x‖ = 1 := by constructor <;> intro h <;> nlinarith [norm_nonneg (dir x)]
  simp [Satisfies,piercingSystem,MvPolynomial.eval_pow,← hn, ← hr, ← hp, h1,OnDisk,dist_eq_norm,off]
  constructor
  · rintro ⟨⟨h,p⟩,r⟩
    exact ⟨h,fun i hi => ⟨r i hi,p i hi⟩⟩
  · rintro ⟨h,f⟩
    exact ⟨⟨h,fun i hi => (f i hi).2⟩,fun i hi => (f i hi).1⟩
lemma best {α β : Type*} (f : α → Option β) (w : α → ℕ) (l : List α) (k : ℕ) (hs : l.Pairwise (fun a b => w b ≤ w a)) (h : ∃ a ∈ l, k ≤ w a ∧ (f a).isSome) : ∃ a ∈ l, ∃ b, l.findSome? f = some b ∧ f a = some b ∧ k ≤ w a := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    obtain ⟨a,ha,hk,hf⟩ := h
    have hh := List.pairwise_cons.mp hs
    cases e : f x with
    | none =>
      have ham : a ∈ xs := by rcases List.mem_cons.mp ha with rfl|h; simp [e] at hf; exact h
      obtain ⟨y,hy,b,he,hey,hky⟩ := ih hh.2 ⟨a,ham,hk,hf⟩
      exact ⟨y,List.mem_cons_of_mem _ hy,b,by simpa [List.findSome?,e] using he,hey,hky⟩
    | some b =>
      refine ⟨x,by simp,b,by simp [List.findSome?,e],e,?_⟩
      rcases List.mem_cons.mp ha with rfl|h
      · exact hk
      · exact hk.trans (hh.1 a h)
lemma algorithm (d : Conf n) (solve : FeasibilitySolver n) (h : SolverCorrect solve) : ∃ a v : E3, searchLine solve d = some (a,v) ∧ v ≠ 0 ∧ piercingCount d a v = maxPiercings d := by
  classical
  let c (p q : List (Fin n)) := decide (q.length ≤ p.length)
  let L := (List.finRange n).sublists.mergeSort c
  let test (s : List (Fin n)) := solve (piercingSystem d s).1 (piercingSystem d s).2
  let f (s : List (Fin n)) := (test s).map (fun x => (base x, dir x))
  have hL : L.Pairwise (fun p q => q.length ≤ p.length) := by
    simpa [L,c] using List.pairwise_mergeSort (le := c) (by simp [c]; omega) (by simp [c]; omega) (List.finRange n).sublists
  have hmem (s : List (Fin n)) : s ∈ L ↔ s.Sublist (List.finRange n) := by simp [L,List.mem_sublists]
  obtain ⟨a,v,hv,he⟩ := attain d
  let s := (List.finRange n).filter (fun i => decide (Pierces (d i) a v))
  have hs : s.Sublist (List.finRange n) := List.filter_sublist
  have hlen : s.length = maxPiercings d := by
    rw [← he, ← List.toFinset_card_of_nodup (hs.nodup (List.nodup_finRange n))]
    unfold piercingCount
    congr 1
    ext i
    simp [s]
  have hit : ∀ i ∈ s, Pierces (d i) a v := by simp [s]
  choose! t ht using hit
  let x : LineVar n → ℝ := Sum.elim a.ofLp (Sum.elim v.ofLp t)
  have hx : Satisfies (piercingSystem d s).1 (piercingSystem d s).2 x := (sat_iff d s x).2 ⟨hv,ht⟩
  have hf : (f s).isSome := by
    have hc := h (piercingSystem d s).1 (piercingSystem d s).2
    change (match test s with | none => _ | some _ => _) at hc
    cases e : test s with
    | none => rw [e] at hc; exact (hc ⟨x,hx⟩).elim
    | some y => simp [f,e]
  obtain ⟨u,hu,⟨b,w⟩,hr,hu',hge⟩ := best f List.length L (maxPiercings d) hL ⟨s,(hmem s).2 hs,hlen.ge,hf⟩
  have hc := h (piercingSystem d u).1 (piercingSystem d u).2
  change (match test u with | none => _ | some _ => _) at hc
  cases e : test u with
  | none => simp [f,e] at hu'
  | some y =>
    rw [e] at hc
    obtain ⟨hy,hh⟩ := (sat_iff d u y).1 hc
    have hv' : dir y ≠ 0 := by intro h0; simp [h0] at hy
    obtain ⟨rfl,rfl⟩ : base y = b ∧ dir y = w := by simpa [f,e] using hu'
    refine ⟨_,_,hr,hv',le_antisymm (count_le d _ _ hv') (hge.trans ?_)⟩
    rw [← List.toFinset_card_of_nodup (((hmem u).1 hu).nodup (List.nodup_finRange n))]
    apply Finset.card_le_card
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,tm y i,hh i (List.mem_toFinset.mp hi)⟩
end Galactic

theorem OMA.solution : type_of% @OMA.S_mo_287933.main := by
  intro R h
  exact ⟨Galactic.growth R h, fun _ d _ => Galactic.algorithm d⟩