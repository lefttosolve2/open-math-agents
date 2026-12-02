import OMAStatements.S_mo_291572

-- Problem: Surface/Volume-Ratio of an epsilon-extension of a compact subset S in R^n
-- Upstream: formal-conjectures statements/mo-291572.lean:0 (declaration OMA.S_mo_291572.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Refute EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.Mo291572

abbrev E2 := EuclideanSpace ℝ (Fin 2)

lemma finrank_E2 : Module.finrank ℝ E2 = 2 := by
  rw [(EuclideanSpace.equiv (Fin 2) ℝ).toLinearEquiv.finrank_eq]
  simp

lemma parallel_union {n : ℕ} (A B : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ) :
    OMA.S_mo_291572.parallel (A ∪ B) r =
      OMA.S_mo_291572.parallel A r ∪ OMA.S_mo_291572.parallel B r := by
  exact Set.biUnion_union A B (fun x => Metric.closedBall x r)

lemma parallel_singleton {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    OMA.S_mo_291572.parallel {x} r = Metric.closedBall x r := by
  exact Set.biUnion_singleton x (fun y => Metric.closedBall y r)

lemma parallel_closedBall {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) {R r : ℝ}
    (hR : 0 ≤ R) (hr : 0 ≤ r) :
    OMA.S_mo_291572.parallel (Metric.closedBall x R) r = Metric.closedBall x (R + r) := by
  ext y
  simp only [OMA.S_mo_291572.parallel, Set.mem_iUnion, Metric.mem_closedBall, exists_prop]
  constructor
  · rintro ⟨z, hz, hyz⟩
    calc
      dist y x ≤ dist y z + dist z x := dist_triangle y z x
      _ ≤ r + R := add_le_add hyz hz
      _ = R + r := add_comm r R
  · intro hyx
    by_cases hle : dist y x ≤ R
    · exact ⟨y, hle, by simpa using hr⟩
    · push Not at hle
      have hpos : 0 < ‖y - x‖ := by
        rw [← dist_eq_norm]
        linarith
      let t : ℝ := R / ‖y - x‖
      let z : EuclideanSpace ℝ (Fin n) := x + t • (y - x)
      refine ⟨z, ?_, ?_⟩
      · rw [dist_eq_norm]
        have hz : z - x = t • (y - x) := by simp [z]
        rw [hz, norm_smul, Real.norm_of_nonneg (div_nonneg hR hpos.le),
          div_mul_cancel₀ _ hpos.ne']
      · rw [dist_eq_norm]
        have hyz : y - z = (1 - t) • (y - x) := by
          dsimp only [z]
          module
        have ht1 : t ≤ 1 := (div_le_one hpos).mpr (by rw [← dist_eq_norm]; exact hle.le)
        rw [hyz, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht1)]
        have hcalc : (1 - t) * ‖y - x‖ = ‖y - x‖ - R := by
          dsimp only [t]
          field_simp [hpos.ne']
        rw [hcalc, ← dist_eq_norm]
        linarith

noncomputable def p0 : E2 := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![10, 0]

lemma norm_p0_ge : (10 : ℝ) ≤ ‖p0‖ := by
  have hle : ‖p0 0‖ ≤ ‖p0‖ := PiLp.norm_apply_le p0 0
  have hp : p0 0 = 10 := by
    simp [p0]
  rw [hp] at hle
  simpa using hle

lemma disjoint_balls {r₁ r₂ : ℝ} (hsum : r₁ + r₂ < 10) :
    Disjoint (Metric.closedBall (0 : E2) r₁) (Metric.closedBall p0 r₂) := by
  rw [Set.disjoint_left]
  intro y hy1 hy2
  rw [Metric.mem_closedBall] at hy1 hy2
  have htri : dist p0 (0 : E2) ≤ dist p0 y + dist y 0 := dist_triangle p0 y 0
  rw [dist_comm p0 y] at htri
  have h10 : (10 : ℝ) ≤ dist p0 (0 : E2) := by
    simpa [dist_zero_right] using norm_p0_ge
  linarith

noncomputable def c2 : ℝ :=
  (MeasureTheory.volume (Metric.ball (0 : E2) 1)).toReal

lemma c2_pos : 0 < c2 := by
  refine ENNReal.toReal_pos ?_ (MeasureTheory.measure_ball_lt_top.ne)
  have hpos : 0 < MeasureTheory.volume (Metric.ball (0 : E2) 1) :=
    Metric.isOpen_ball.measure_pos MeasureTheory.volume ⟨0, Metric.mem_ball_self zero_lt_one⟩
  exact hpos.ne'

lemma vol_closedBall_E2 (x : E2) {r : ℝ} (hr : 0 ≤ r) :
    MeasureTheory.volume (Metric.closedBall x r) =
      ENNReal.ofReal (r ^ 2) * MeasureTheory.volume (Metric.ball (0 : E2) 1) := by
  have h := MeasureTheory.Measure.addHaar_closedBall (MeasureTheory.volume : MeasureTheory.Measure E2) x hr
  rw [finrank_E2] at h
  exact h

lemma vol_union_balls {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hsum : r₁ + r₂ < 10) :
    OMA.S_mo_291572.vol (Metric.closedBall (0 : E2) r₁ ∪ Metric.closedBall p0 r₂) =
      (r₁ ^ 2 + r₂ ^ 2) * c2 := by
  unfold OMA.S_mo_291572.vol c2
  rw [MeasureTheory.measure_union (disjoint_balls hsum) Metric.isClosed_closedBall.measurableSet]
  rw [vol_closedBall_E2 0 hr₁, vol_closedBall_E2 p0 hr₂]
  have hfin : MeasureTheory.volume (Metric.ball (0 : E2) 1) ≠ ⊤ :=
    MeasureTheory.measure_ball_lt_top.ne
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)]
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg r₁), ENNReal.toReal_ofReal (sq_nonneg r₂)]
  ring

noncomputable def S0 : Set E2 := Metric.closedBall (0 : E2) 1 ∪ {p0}

lemma parallel_S0 {r : ℝ} (hr : 0 ≤ r) :
    OMA.S_mo_291572.parallel S0 r =
      Metric.closedBall (0 : E2) (1 + r) ∪ Metric.closedBall p0 r := by
  unfold S0
  rw [parallel_union, parallel_closedBall 0 zero_le_one hr, parallel_singleton]

lemma parallel_parallel_S0 {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 ≤ ε) :
    OMA.S_mo_291572.parallel (OMA.S_mo_291572.parallel S0 r) ε =
      Metric.closedBall (0 : E2) (1 + r + ε) ∪ Metric.closedBall p0 (r + ε) := by
  rw [parallel_S0 hr, parallel_union,
    parallel_closedBall 0 (by linarith) hε, parallel_closedBall p0 hr hε]

lemma content_S0_zero :
    OMA.S_mo_291572.content (OMA.S_mo_291572.parallel S0 0) = ((2 * c2 : ℝ) : EReal) := by
  unfold OMA.S_mo_291572.content
  have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  apply Filter.Tendsto.liminf_eq
  have hreal :
      Filter.Tendsto
        (fun ε : ℝ =>
          (OMA.S_mo_291572.vol (OMA.S_mo_291572.parallel (OMA.S_mo_291572.parallel S0 0) ε) -
            OMA.S_mo_291572.vol (OMA.S_mo_291572.parallel S0 0)) / ε)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * c2)) := by
    have hlim : Filter.Tendsto (fun ε : ℝ => (2 + 2 * ε) * c2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * c2)) := by
      have hc : Continuous (fun ε : ℝ => (2 + 2 * ε) * c2) := by fun_prop
      have h0 : Filter.Tendsto (fun ε : ℝ => (2 + 2 * ε) * c2)
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds ((2 + 2 * 0) * c2)) :=
        (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      simpa using h0
    refine (Filter.tendsto_congr' ?_).mpr hlim
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with ε hε
    rcases hε with ⟨hε0, hε1⟩
    rw [parallel_parallel_S0 le_rfl hε0.le, parallel_S0 le_rfl,
      vol_union_balls (by linarith) (by linarith) (by linarith),
      vol_union_balls (by linarith) le_rfl (by linarith)]
    field_simp [hε0.ne']
    ring
  exact (continuous_coe_real_ereal.continuousAt.tendsto).comp hreal

lemma content_S0_one :
    OMA.S_mo_291572.content (OMA.S_mo_291572.parallel S0 1) = ((6 * c2 : ℝ) : EReal) := by
  unfold OMA.S_mo_291572.content
  have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  apply Filter.Tendsto.liminf_eq
  have hreal :
      Filter.Tendsto
        (fun ε : ℝ =>
          (OMA.S_mo_291572.vol (OMA.S_mo_291572.parallel (OMA.S_mo_291572.parallel S0 1) ε) -
            OMA.S_mo_291572.vol (OMA.S_mo_291572.parallel S0 1)) / ε)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (6 * c2)) := by
    have hlim : Filter.Tendsto (fun ε : ℝ => (6 + 2 * ε) * c2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (6 * c2)) := by
      have hc : Continuous (fun ε : ℝ => (6 + 2 * ε) * c2) := by fun_prop
      have h0 : Filter.Tendsto (fun ε : ℝ => (6 + 2 * ε) * c2)
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds ((6 + 2 * 0) * c2)) :=
        (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      simpa using h0
    refine (Filter.tendsto_congr' ?_).mpr hlim
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with ε hε
    rcases hε with ⟨hε0, hε1⟩
    rw [parallel_parallel_S0 zero_le_one hε0.le, parallel_S0 zero_le_one,
      vol_union_balls (by linarith) (by linarith) (by linarith),
      vol_union_balls (by linarith) zero_le_one (by linarith)]
    field_simp [hε0.ne']
    ring
  exact (continuous_coe_real_ereal.continuousAt.tendsto).comp hreal

end OMA.Mo291572

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_291572.main) := by
  intro hmain
  have hcomp : IsCompact OMA.Mo291572.S0 :=
    (isCompact_closedBall (0 : OMA.Mo291572.E2) 1).union isCompact_singleton
  have hne : OMA.Mo291572.S0.Nonempty := ⟨OMA.Mo291572.p0, Or.inr rfl⟩
  have hvol0 : OMA.S_mo_291572.vol (OMA.S_mo_291572.parallel OMA.Mo291572.S0 0) =
      OMA.Mo291572.c2 := by
    rw [OMA.Mo291572.parallel_S0 le_rfl,
      OMA.Mo291572.vol_union_balls (by linarith) le_rfl (by linarith)]
    ring
  have hvol1 : OMA.S_mo_291572.vol (OMA.S_mo_291572.parallel OMA.Mo291572.S0 1) =
      5 * OMA.Mo291572.c2 := by
    rw [OMA.Mo291572.parallel_S0 zero_le_one,
      OMA.Mo291572.vol_union_balls (by linarith) zero_le_one (by linarith)]
    ring
  have hc : 0 < OMA.Mo291572.c2 := OMA.Mo291572.c2_pos
  have hle : OMA.S_mo_291572.ratio OMA.Mo291572.S0 1 ≤
      OMA.S_mo_291572.ratio OMA.Mo291572.S0 0 :=
    hmain 2 (by norm_num) OMA.Mo291572.S0 hcomp hne 0 1 le_rfl zero_le_one
      (by rw [hvol0]; exact hc) (by rw [hvol1]; linarith)
  unfold OMA.S_mo_291572.ratio at hle
  rw [OMA.Mo291572.content_S0_one, OMA.Mo291572.content_S0_zero, hvol1, hvol0] at hle
  have hexp : (((2 - 1 : ℕ) : ℝ) / (2 : ℕ)) = (1 : ℝ) / 2 := by norm_num
  have hsqrt : ∀ x : ℝ, x.rpow ((1 : ℝ) / 2) = Real.sqrt x := fun x => (Real.sqrt_eq_rpow x).symm
  rw [hexp, hsqrt, hsqrt, ← EReal.coe_div, ← EReal.coe_div] at hle
  have hlt : (2 * OMA.Mo291572.c2) / Real.sqrt OMA.Mo291572.c2 <
      (6 * OMA.Mo291572.c2) / Real.sqrt (5 * OMA.Mo291572.c2) := by
    rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr hc) (Real.sqrt_pos.mpr (by linarith))]
    have hsq : Real.sqrt (5 * OMA.Mo291572.c2) < 3 * Real.sqrt OMA.Mo291572.c2 := by
      nlinarith [Real.sq_sqrt (show 0 ≤ 5 * OMA.Mo291572.c2 by linarith),
        Real.sq_sqrt hc.le, Real.sqrt_nonneg (5 * OMA.Mo291572.c2),
        Real.sqrt_nonneg OMA.Mo291572.c2]
    nlinarith
  exact not_lt_of_ge hle (EReal.coe_lt_coe_iff.mpr hlt)
