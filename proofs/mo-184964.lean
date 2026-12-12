import OMAStatements.S_mo_184964

/-!
Enclose the event of k distinct common zeros using rational trial points
and stable coefficient boxes. Intersect in tolerance before increasing
the search radius, so that no root escapes or coalesces.
Lozio
-/

open MeasureTheory ProbabilityTheory Set Filter Topology OMA.S_mo_184964
open scoped ENNReal NNReal

namespace Lozio184964

variable {N d k : ℕ}

lemma tol_pos (m : ℕ) : 0 < tol m := by unfold tol; positivity

lemma tol_anti : Antitone tol := by
  intro i j hij
  unfold tol
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)

lemma scale_pos (e : Expo N d) (x : Tuple N k) : 0 < scale e x := by
  unfold scale
  positivity

lemma residual_nn (e : Expo N d) (z : Trial N d k) : 0 ≤ residual e z := by
  unfold OMA.S_mo_184964.residual
  positivity

lemma residual_zero (e : Expo N d) (c : Coeff N d) (x : Tuple N k) :
    residual e (c,x) = 0 ↔ ∀ t i, equation e c (x t) i = 0 := by
  unfold OMA.S_mo_184964.residual
  rw [Finset.sum_eq_zero_iff_of_nonneg (by intro i hi; positivity)]
  simp only [Finset.mem_univ,forall_const]
  apply forall_congr'
  intro t
  rw [Finset.sum_eq_zero_iff_of_nonneg (by intro i hi; exact abs_nonneg _)]
  simp

lemma residual_cont (e : Expo N d) : Continuous (residual (k := k) e) := by
  unfold OMA.S_mo_184964.residual equation monoTerm
  fun_prop

lemma scale_cont (e : Expo N d) : Continuous (scale (k := k) e) := by
  unfold scale monoTerm
  fun_prop

lemma change_bound (e : Expo N d) (a c : Coeff N d) (x : Tuple N k) :
    residual e (a,x) ≤ residual e (c,x) + dist a c * scale e x := by
  have one (t : Fin k) (i : Fin N) : |equation e a (x t) i| ≤
      |equation e c (x t) i| + dist a c * ∑ j : Fin d, |monoTerm e (i,j) (x t)| := by
    rw [add_comm, ← sub_le_iff_le_add]
    refine le_trans (abs_sub_abs_le_abs_sub _ _) ?_
    unfold equation
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    apply Finset.sum_le_sum
    intro j _
    rw [← sub_mul,abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    rw [dist_eq_norm]
    exact norm_le_pi_norm (a-c) (i,j)
  unfold OMA.S_mo_184964.residual scale
  dsimp only
  rw [mul_add, mul_one]
  rw [add_comm (dist a c) (_ * _), ← add_assoc]
  refine le_trans ?_ (le_add_of_nonneg_right (dist_nonneg : 0 ≤ dist a c))
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun t _ => ?_)
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _ => one t i)

def trialBox (e : Expo N d) (z : ℕ → Trial N d k) (R m t : ℕ) : Set (Coeff N d) :=
  Metric.ball (z t).1 (radius e R m (z t))

def feasible (e : Expo N d) (k R m : ℕ) : Set (Coeff N d) :=
  {a | ∃ x : Tuple N k, separated R x ∧ residual e (a,x) < tol m}

lemma boxes (e : Expo N d) (z : ℕ → Trial N d k) (hz : DenseRange z) (R m : ℕ) :
    feasible e k R m = ⋃ t, trialBox e z R m t := by
  ext a
  constructor
  · rintro ⟨x,hx,he⟩
    let U : Set (Trial N d k) := {y | separated R y.2 ∧
      dist a y.1 * scale e y.2 < tol m - residual e y}
    have hopen : IsOpen U := by
      change IsOpen ({y : Trial N d k | separated R y.2} ∩
        {y | dist a y.1 * scale e y.2 < tol m - residual e y})
      refine IsOpen.inter ?_ (isOpen_lt
        ((continuous_const.dist continuous_fst).mul ((scale_cont e).comp continuous_snd))
        (continuous_const.sub (residual_cont e)))
      simp only [separated,ofPred_and,ofPred_forall]
      refine IsOpen.inter (isOpen_lt (continuous_snd.norm) continuous_const)
        (isOpen_iInter_of_finite (fun i => isOpen_iInter_of_finite (fun j =>
          isOpen_iInter_of_finite (fun _ => isOpen_lt continuous_const ?_))))
      exact ((continuous_apply i).comp continuous_snd).dist ((continuous_apply j).comp continuous_snd)
    have hmem : (a,x) ∈ U := ⟨hx,by simpa using sub_pos.mpr he⟩
    obtain ⟨t,ht⟩ := hz.exists_mem_open hopen ⟨_,hmem⟩
    apply mem_iUnion.mpr
    refine ⟨t,?_⟩
    rw [trialBox,Metric.mem_ball,radius,if_pos ht.1]
    exact (lt_div_iff₀ (scale_pos e _)).mpr ht.2
  · intro hm
    obtain ⟨t,ht⟩ := mem_iUnion.mp hm
    rw [trialBox,Metric.mem_ball,radius] at ht
    split at ht
    · rename_i h
      have hh := (lt_div_iff₀ (scale_pos e _)).mp ht
      refine ⟨(z t).2,h,(change_bound e a (z t).1 (z t).2).trans_lt ?_⟩
      change residual e (z t) + _ < _
      linarith
    · exact (dist_nonneg.not_gt ht).elim

lemma tol_zero : Tendsto tol atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

lemma eventual_separation (x : Tuple N k) (h : Function.Injective x) :
    ∀ᶠ R in atTop, separated R x := by
  apply Filter.Eventually.and
  · exact tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop ‖x‖)
  · simp only [Filter.eventually_all]
    intro i j hij
    exact tol_zero.eventually (gt_mem_nhds (dist_pos.mpr (h.ne hij)))

lemma events (e : Expo N d) (k : ℕ) :
    atLeast e k = ⋃ R : ℕ, ⋂ m : ℕ, feasible e k R m := by
  ext a
  simp only [atLeast,mem_ofPred_eq,mem_iUnion,mem_iInter]
  constructor
  · rintro ⟨x,hx,he⟩
    obtain ⟨R,hR⟩ := (eventual_separation x hx).exists
    exact ⟨R,fun m => ⟨x,hR,by rw [(residual_zero e a x).mpr he]; exact tol_pos m⟩⟩
  · rintro ⟨R,hR⟩
    change ∀ m : ℕ, ∃ x : Tuple N k, separated R x ∧ residual e (a,x) < tol m at hR
    choose x hx hv using hR
    have hc : ∀ i, x i ∈ Metric.closedBall (0 : Tuple N k) (R : ℝ) :=
      fun i => by rw [Metric.mem_closedBall,dist_zero_right]; exact (hx i).1.le
    obtain ⟨y,_,φ,hφ,hlim⟩ := (isCompact_closedBall _ _).tendsto_subseq hc
    refine ⟨y,?_,(residual_zero e a y).mp ?_⟩
    · intro i j hij
      by_contra hne
      have hl := ge_of_tendsto
        (((continuous_apply i).continuousAt.tendsto.comp hlim).dist
          ((continuous_apply j).continuousAt.tendsto.comp hlim))
        (Filter.Eventually.of_forall (fun t => ((hx (φ t)).2 i j hne).le))
      change tol R ≤ dist (y i) (y j) at hl
      rw [hij,dist_self] at hl
      exact (tol_pos R).not_ge hl
    · have hcont : Continuous fun y : Tuple N k => residual e (a,y) :=
        (residual_cont e).comp (continuous_const.prodMk continuous_id)
      apply le_antisymm _ (residual_nn _ _)
      exact le_of_tendsto_of_tendsto (hcont.continuousAt.tendsto.comp hlim)
        (tol_zero.comp hφ.tendsto_atTop)
        (Filter.Eventually.of_forall (fun i => (hv (φ i)).le))

lemma series (e : Expo N d) (v : Index N d → ℝ≥0)
    (z : ℕ → Trial N d k) (R m L : ℕ) [Nonempty (Index N d)] :
    law v (⋃ t ∈ Finset.range L, trialBox e z R m t) = ENNReal.ofReal (approx e v z R m L) := by
  let μ : Index N d → Measure ℝ := fun i => gaussianReal 0 (v i)
  have he (u : Finset ℕ) :
      (Measure.pi μ).real (⋂ t ∈ u, trialBox e z R m t) =
       ∏ i : Index N d, (μ i).real (⋂ t ∈ u, Metric.ball ((z t).1 i) (radius e R m (z t))) := by
    have eq : (⋂ t ∈ u, trialBox e z R m t) =
        univ.pi (fun i => ⋂ t ∈ u, Metric.ball ((z t).1 i) (radius e R m (z t))) := by
      ext a
      simp only [trialBox,ball_pi',mem_iInter,Set.mem_pi,mem_univ,forall_const]
      exact ⟨fun h i t ht => h t ht i,fun h t ht i => h i t ht⟩
    rw [eq,measureReal_def,Measure.pi_pi,ENNReal.toReal_prod]
    rfl
  change Measure.pi μ _ = _
  rw [← ENNReal.ofReal_toReal (measure_ne_top (Measure.pi μ)
    (⋃ t ∈ Finset.range L, trialBox e z R m t)),← measureReal_def]
  rw [measureReal_biUnion_eq_sum_powerset (μ := Measure.pi μ) (s := trialBox e z R m)
    (t := Finset.range L) (fun _ _ => measurableSet_ball)]
  simp_rw [he]
  rfl

lemma exact_law (e : Expo N d) (v : Index N d → ℝ≥0)
    (z : ℕ → Trial N d k) (hz : DenseRange z) (R m : ℕ) [Nonempty (Index N d)] :
    law v (feasible e k R m) = ⨆ L : ℕ, ENNReal.ofReal (approx e v z R m L) := by
  let s (L : ℕ) := ⋃ t ∈ Finset.range L, trialBox e z R m t
  have hs : Monotone s := by
    intro i j hij a ha
    obtain ⟨t,ht,hh⟩ := mem_iUnion₂.mp ha
    exact mem_iUnion₂.mpr ⟨t,Finset.range_mono hij ht,hh⟩
  have hall : (⋃ t, trialBox e z R m t) = ⋃ L, s L := by
    refine le_antisymm ?_ ?_
    · apply iUnion_subset
      intro t a ha
      exact mem_iUnion.mpr ⟨t+1,mem_iUnion₂.mpr ⟨t,Finset.mem_range.mpr (by omega),ha⟩⟩
    · exact iUnion_subset (fun L => iUnion₂_subset (fun t _ => subset_iUnion _ t))
  rw [boxes e z hz R m,hall,hs.measure_iUnion]
  exact congrArg iSup (funext fun L => series e v z R m L)

end Lozio184964

open Lozio184964

theorem OMA.solution : type_of% @OMA.S_mo_184964.main := by
  intro N d k hN hd e v z hz
  let _ : Nonempty (Index N d) := ⟨⟨⟨0,hN⟩,⟨0,hd⟩⟩⟩
  let _ : IsProbabilityMeasure (law v) := by unfold law; infer_instance
  have hm (R m : ℕ) : MeasurableSet (feasible e k R m) := by
    rw [boxes e z hz R m]
    exact MeasurableSet.iUnion (fun _ => measurableSet_ball)
  have hdown (R : ℕ) : Antitone (feasible e k R) := by
    rintro i j hij a ⟨x,hx,he⟩
    exact ⟨x,hx,he.trans_le (tol_anti hij)⟩
  have hup : Monotone (fun R : ℕ => ⋂ m, feasible e k R m) := by
    intro R T hRT a ha
    refine mem_iInter.mpr (fun m => ?_)
    obtain ⟨x,⟨hx,hh⟩,he⟩ := mem_iInter.mp ha m
    exact ⟨x,⟨hx.trans_le (by exact_mod_cast hRT),
      fun i j hne => (tol_anti hRT).trans_lt (hh i j hne)⟩,he⟩
  rw [events e k]
  refine ⟨MeasurableSet.iUnion (fun R => MeasurableSet.iInter (hm R)),?_⟩
  rw [hup.measure_iUnion]
  apply congrArg iSup
  funext R
  rw [(hdown R).measure_iInter (fun m => (hm R m).nullMeasurableSet)
    ⟨0,measure_ne_top _ _⟩]
  exact congrArg iInf (funext (fun m => exact_law e v z hz R m))
