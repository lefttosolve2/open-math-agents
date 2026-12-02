import OMAStatements.S_mo_291572
import Mathlib

namespace OMA.W209A

open MeasureTheory Filter Metric Set
open scoped Topology

abbrev E2 := EuclideanSpace ℝ (Fin 2)

theorem par_ball (z : E2) {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 ≤ ε) :
    OMA.S_mo_291572.parallel (closedBall z R) ε = closedBall z (R + ε) := by
  ext y
  simp only [OMA.S_mo_291572.parallel, mem_iUnion, mem_closedBall, exists_prop]
  constructor
  · rintro ⟨x, hx, hy⟩
    linarith [dist_triangle y x z]
  · intro hy
    by_cases h : dist y z ≤ R
    · exact ⟨y, h, by simp [hε]⟩
    · push Not at h
      have hd : 0 < dist y z := lt_of_le_of_lt hR h
      refine ⟨AffineMap.lineMap z y (R / dist y z), ?_, ?_⟩
      · rw [dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg (by positivity), dist_comm z y,
          div_mul_cancel₀ _ hd.ne']
      · rw [dist_comm, dist_lineMap_right, Real.norm_eq_abs, dist_comm z y]
        have h1 : R / dist y z ≤ 1 := (div_le_one hd).2 h.le
        rw [abs_of_nonneg (by linarith), sub_mul, one_mul, div_mul_cancel₀ _ hd.ne']
        linarith

theorem par_union (A B : Set E2) (r : ℝ) :
    OMA.S_mo_291572.parallel (A ∪ B) r =
      OMA.S_mo_291572.parallel A r ∪ OMA.S_mo_291572.parallel B r := by
  simp only [OMA.S_mo_291572.parallel, Set.biUnion_union]

noncomputable def pp : E2 := EuclideanSpace.single 0 10

theorem dist_pp : dist (0 : E2) pp = 10 := by
  rw [dist_comm, dist_zero_right, pp, PiLp.norm_single]
  norm_num

noncomputable def cc : ℝ := volume.real (closedBall (0 : E2) 1)

theorem cc_pos : 0 < cc := by
  unfold cc
  rw [measureReal_def]
  exact ENNReal.toReal_pos (measure_closedBall_pos _ _ zero_lt_one).ne' measure_closedBall_lt_top.ne

theorem vol_ball (x : E2) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall x r) = r ^ 2 * cc := by
  rw [Measure.addHaar_real_closedBall' volume x hr, finrank_euclideanSpace_fin]
  rfl

theorem vol_two {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (h : A + B < 10) :
    OMA.S_mo_291572.vol (closedBall (0 : E2) A ∪ closedBall pp B) = (A ^ 2 + B ^ 2) * cc := by
  unfold OMA.S_mo_291572.vol
  rw [← measureReal_def, measureReal_union (closedBall_disjoint_closedBall (by rw [dist_pp]; exact h))
    measurableSet_closedBall measure_closedBall_lt_top.ne measure_closedBall_lt_top.ne,
    vol_ball _ hA, vol_ball _ hB]
  ring

noncomputable def SS : Set E2 := closedBall (0 : E2) 1 ∪ closedBall pp 0

theorem par_SS {r : ℝ} (hr : 0 ≤ r) :
    OMA.S_mo_291572.parallel SS r = closedBall (0 : E2) (1 + r) ∪ closedBall pp r := by
  rw [SS, par_union, par_ball _ zero_le_one hr, par_ball _ le_rfl hr, zero_add]

theorem content_eq {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    OMA.S_mo_291572.content (OMA.S_mo_291572.parallel SS r) = ((cc * (2 + 4 * r) : ℝ) : EReal) := by
  unfold OMA.S_mo_291572.content
  apply Tendsto.liminf_eq
  have hev : (fun ε : ℝ => ((((OMA.S_mo_291572.vol (OMA.S_mo_291572.parallel
      (OMA.S_mo_291572.parallel SS r) ε) - OMA.S_mo_291572.vol
      (OMA.S_mo_291572.parallel SS r)) / ε : ℝ)) : EReal)) =ᶠ[𝓝[>] 0]
      fun ε : ℝ => ((cc * (2 + 4 * r + 2 * ε) : ℝ) : EReal) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with ε hε
    obtain ⟨h0, h1⟩ := hε
    rw [par_SS hr, par_union, par_ball _ (by linarith) h0.le, par_ball _ hr h0.le,
      vol_two (by linarith) (by linarith) (by linarith),
      vol_two (by linarith) (by linarith) (by linarith)]
    congr 1
    field_simp
    ring
  rw [tendsto_congr' hev]
  apply (continuous_coe_real_ereal.tendsto _).comp
  have : Tendsto (fun ε : ℝ => cc * (2 + 4 * r + 2 * ε)) (𝓝 0) (𝓝 (cc * (2 + 4 * r))) := by
    have hc : Continuous (fun ε : ℝ => cc * (2 + 4 * r + 2 * ε)) := by fun_prop
    simpa using hc.tendsto 0
  exact this.mono_left nhdsWithin_le_nhds

theorem ratio_eq {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    OMA.S_mo_291572.ratio SS r =
      ((cc * (2 + 4 * r) / Real.sqrt (cc * ((1 + r) ^ 2 + r ^ 2)) : ℝ) : EReal) := by
  unfold OMA.S_mo_291572.ratio
  rw [content_eq hr hr1, EReal.coe_div, par_SS hr, vol_two (by linarith) hr (by linarith),
    Real.sqrt_eq_rpow]
  congr 3
  · ring
  · norm_num

end OMA.W209A

open OMA.W209A in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_291572.main) := by
  intro h
  have hc := cc_pos
  have key := h 2 (by norm_num) SS
    (by
      unfold SS
      exact (isCompact_closedBall _ _).union (isCompact_closedBall _ _))
    ⟨0, by simp [SS]⟩ 0 1 le_rfl zero_le_one
    (by
      rw [par_SS le_rfl, vol_two (by norm_num) le_rfl (by norm_num)]
      positivity)
    (by
      rw [par_SS zero_le_one, vol_two (by norm_num) zero_le_one (by norm_num)]
      positivity)
  rw [ratio_eq zero_le_one le_rfl, ratio_eq le_rfl zero_le_one, EReal.coe_le_coe_iff] at key
  have e1 : cc * ((1 + 1) ^ 2 + 1 ^ 2) = 5 * cc := by ring
  have e0 : cc * ((1 + 0) ^ 2 + 0 ^ 2) = cc := by ring
  rw [e1, e0, Real.sqrt_mul (by norm_num)] at key
  have hs := Real.sqrt_pos.2 hc
  have h5 : (0:ℝ) < Real.sqrt 5 := by positivity
  have h55 := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have hcc := Real.sq_sqrt hc.le
  rw [div_le_div_iff₀ (by positivity) hs] at key
  nlinarith [mul_pos hs hc, mul_pos (mul_pos hs hc) h5]
