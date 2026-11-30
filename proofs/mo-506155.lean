import OMAStatements.S_mo_506155

open OMA.S_mo_506155 Set Filter
open scoped Topology NNReal

theorem OMA.solution : type_of% @OMA.S_mo_506155.main := by
  classical
  intro a b y₀ hab f T k hT hk hcontract
  let t₀ : Icc a b := ⟨a, le_rfl, hab⟩
  let jump (u v : Paths a b) : ℝ := if u t₀ = v t₀ then 0 else 1
  let d (u v : Paths a b) := dist u v + jump u v
  have hj (u v : Paths a b) : 0 ≤ jump u v := by
    unfold jump
    split <;> norm_num
  have hle (u v : Paths a b) : dist u v ≤ d u v := le_add_of_nonneg_right (hj u v)
  have heq (u v : Paths a b) (h : d u v < 1) : u t₀ = v t₀ := by
    by_contra hn
    have hnonneg : 0 ≤ dist u v := dist_nonneg
    simp [d, jump, hn] at h
    linarith
  let m : MetricSpace (Paths a b) :=
    { dist := d
      dist_self := fun u => by simp [d, jump]
      dist_comm := fun u v => by simp [d, jump, dist_comm, eq_comm]
      dist_triangle := fun u v w => by
        have htri := dist_triangle u v w
        have hstep : jump u w ≤ jump u v + jump v w := by
          by_cases huv : u t₀ = v t₀ <;> by_cases hvw : v t₀ = w t₀
          · simp [jump, huv, hvw]
          · simp [jump, huv, hvw]
          · simp [jump, hvw]
          · by_cases huw : u t₀ = w t₀ <;> norm_num [jump, huv, hvw, Ne.symm hvw, huw]
        change d u w ≤ d u v + d v w
        dsimp [d]
        linarith
      eq_of_dist_eq_zero := fun {u v} h =>
        dist_le_zero.mp (by simpa [h] using hle u v) }
  have hzero (u : Paths a b) : T u t₀ = y₀ := by
    rw [hT]
    exact ODE.picard_apply₀
  refine ⟨m, ?_, ?_, ?_⟩
  · apply @Metric.complete_of_cauchySeq_tendsto _ m.toPseudoMetricSpace
    intro u hu
    have hc : CauchySeq u := Metric.cauchySeq_iff.mpr fun ε hε => by
      obtain ⟨N, hN⟩ := (@Metric.cauchySeq_iff _ _ m.toPseudoMetricSpace _ _ u).mp hu ε hε
      exact ⟨N, fun i hi j hj' => (hle _ _).trans_lt (hN i hi j hj')⟩
    obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hc
    obtain ⟨N, hN⟩ := (@Metric.cauchySeq_iff _ _ m.toPseudoMetricSpace _ _ u).mp hu 1 zero_lt_one
    have he : ∀ n ≥ N, u n t₀ = u N t₀ :=
      fun n hn => heq _ _ (hN n hn N le_rfl)
    have hv₀ : v t₀ = u N t₀ :=
      (isClosed_eq (continuous_eval_const t₀) continuous_const).mem_of_tendsto hv
        (eventually_atTop.mpr ⟨N, he⟩)
    refine ⟨v, (@Metric.tendsto_atTop _ _ m.toPseudoMetricSpace _ _ _ _).mpr fun ε hε => ?_⟩
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hv ε hε
    refine ⟨max N K, fun n hn => ?_⟩
    change d (u n) v < ε
    simpa [d, jump, (he n ((le_max_left N K).trans hn)).trans hv₀.symm]
      using hK n ((le_max_right N K).trans hn)
  · apply lt_of_le_of_ne
    · apply continuous_id_iff_le.mp
      exact (@Metric.continuous_iff _ _ m.toPseudoMetricSpace _).2
        fun u ε hε => ⟨ε, hε, fun v hv => (hle v u).trans_lt hv⟩
    · intro htop
      let S : Set (Paths a b) := {u | u t₀ = 0}
      have hnew : @IsOpen _ m.toUniformSpace.toTopologicalSpace S :=
        (@Metric.isOpen_iff _ m.toPseudoMetricSpace _).2 fun u hu =>
          ⟨1, zero_lt_one, fun v hv => (heq v u hv).trans hu⟩
      have hold : IsOpen S := by
        change @IsOpen _ (inferInstance : TopologicalSpace (Paths a b)) S
        rw [← htop]
        exact hnew
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hold 0 (show (0 : Paths a b) ∈ S by simp [S])
      let v : Paths a b := ContinuousMap.const _ (r / 2)
      have hv : dist v 0 < r := by
        refine lt_of_le_of_lt ((ContinuousMap.dist_le (by positivity : 0 ≤ r / 2)).2 ?_) (by linarith)
        intro t
        simp [v, abs_of_pos hr]
      have hbad : r / 2 = 0 := hball (show v ∈ Metric.ball 0 r from hv)
      linarith
  · refine ⟨hk, (@LipschitzWith.of_dist_le_mul _ _ m.toPseudoMetricSpace
      m.toPseudoMetricSpace _ _) ?_⟩
    intro u v
    change d (T u) (T v) ≤ k * d u v
    simpa [d, jump, hzero] using (hcontract u v).trans (mul_le_mul_of_nonneg_left (hle u v) k.coe_nonneg)
