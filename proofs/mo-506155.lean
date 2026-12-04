import OMAStatements.S_mo_506155

open scoped NNReal
open OMA.S_mo_506155

private structure DiscreteReal where
  val : ℝ

noncomputable instance : MetricSpace DiscreteReal := by
  classical
  exact
    { dist := fun x y => if x = y then 0 else 1
      dist_self := by simp
      dist_comm := by
        intro x y
        by_cases h : x = y
        · subst y; rfl
        · simp [h, Ne.symm h]
      dist_triangle := by
        intro x y z
        split_ifs <;> first | linarith | grind
      eq_of_dist_eq_zero := by
        intro x y h
        by_contra hne
        simp [hne] at h }

private theorem discreteReal_one_le {x y : DiscreteReal} (h : x ≠ y) : 1 ≤ dist x y := by
  classical
  change 1 ≤ if x = y then 0 else 1
  simp [h]

instance : DiscreteTopology DiscreteReal :=
  DiscreteTopology.of_forall_le_dist zero_lt_one (fun _ _ h => discreteReal_one_le h)

instance : CompleteSpace DiscreteReal := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu 1 zero_lt_one
  refine ⟨u N, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  by_contra h
  exact (not_lt_of_ge (discreteReal_one_le (Ne.symm h))) (hN n hn N le_rfl)

theorem OMA.solution : type_of% @OMA.S_mo_506155.main := by
  intro a b y₀ hab f T k hT hk hcontract
  let t₀ : Set.Icc a b := ⟨a, le_rfl, hab⟩
  let embed : Paths a b → Paths a b × DiscreteReal := fun u => (u, ⟨u t₀⟩)
  let m : MetricSpace (Paths a b) :=
    MetricSpace.induced embed (fun _ _ h => congrArg Prod.fst h) inferInstance
  have hRange : Set.range embed = {p | p.1 t₀ = p.2.val} := by
    ext p
    constructor
    · rintro ⟨u, rfl⟩
      rfl
    · intro hp
      rcases p with ⟨u, ⟨r⟩⟩
      change u t₀ = r at hp
      exact ⟨u, by simp [embed, hp]⟩
  have hClosed : IsClosed (Set.range embed) := by
    rw [hRange]
    exact isClosed_eq
      (by fun_prop)
      (continuous_of_discreteTopology.comp continuous_snd)
  have hInitial (u : Paths a b) : (T u) t₀ = y₀ := by
    rw [hT]
    exact ODE.picard_apply₀
  have hembed : @IsUniformInducing _ _ m.toUniformSpace inferInstance embed := by
    refine @IsUniformInducing.mk _ _ m.toUniformSpace inferInstance embed ?_
    rfl
  refine ⟨m, ?_, ?_, ?_⟩
  · exact @IsUniformInducing.completeSpace _ _ m.toUniformSpace inferInstance embed
      hembed hClosed.isComplete
  · let old : TopologicalSpace (Paths a b) := inferInstance
    have hEmbedCont : @Continuous _ _ m.toUniformSpace.toTopologicalSpace inferInstance embed :=
      continuous_induced_dom
    have hFine : @Continuous (Paths a b) (Paths a b) m.toUniformSpace.toTopologicalSpace old id :=
      @Continuous.comp _ _ _ m.toUniformSpace.toTopologicalSpace _ old embed Prod.fst
        continuous_fst hEmbedCont
    refine lt_of_le_of_ne (continuous_id_iff_le.mp hFine) ?_
    intro heq
    have hTagNew : @Continuous (Paths a b) DiscreteReal m.toUniformSpace.toTopologicalSpace _
        (fun u => (embed u).2) :=
      @Continuous.comp _ _ _ m.toUniformSpace.toTopologicalSpace _ _ embed Prod.snd
        continuous_snd hEmbedCont
    have hTag : @Continuous (Paths a b) DiscreteReal old _ (fun u => (embed u).2) :=
      Eq.mp (congrArg (fun t => @Continuous (Paths a b) DiscreteReal t _ (fun u => (embed u).2)) heq) hTagNew
    have hConst : @Continuous ℝ (Paths a b) _ old (ContinuousMap.const (Set.Icc a b)) :=
      ContinuousMap.continuous_const'
    have hOpen := (isOpen_discrete ({⟨y₀⟩} : Set DiscreteReal)).preimage (hTag.comp hConst)
    apply not_isOpen_singleton y₀
    convert hOpen using 1
    ext r
    simp [embed, ContinuousMap.const_apply, DiscreteReal.mk.injEq]
  · refine ⟨hk, (@lipschitzWith_iff_dist_le_mul _ _ m.toPseudoMetricSpace m.toPseudoMetricSpace k T).mpr ?_⟩
    intro u v
    change dist (embed (T u)) (embed (T v)) ≤ (k : ℝ) * dist (embed u) (embed v)
    change max (dist (T u) (T v)) (dist (DiscreteReal.mk ((T u) t₀))
      (DiscreteReal.mk ((T v) t₀))) ≤ (k : ℝ) * max (dist u v)
      (dist (DiscreteReal.mk (u t₀)) (DiscreteReal.mk (v t₀)))
    rw [hInitial, hInitial, dist_self, max_eq_left dist_nonneg]
    exact (hcontract u v).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) k.coe_nonneg)
