import OMAStatements.S_mo_169091

open Set Filter Metric
open scoped Pointwise Topology

theorem OMA.solution : type_of% @OMA.S_mo_169091.main := by
  intro X V _ _ _ _ _ _ T C hT hC hscale hmeet
  let S : Set (WeakDual ℝ X) := T '' sphere 0 1
  have hS : IsCompact S := (isCompact_sphere (0 : V) 1).image T.continuous
  have hclosed : IsClosed (C + S) := hC.add_right_of_isCompact hS
  have hnot : (0 : WeakDual ℝ X) ∉ C + S := by
    rintro ⟨c, hc, _, ⟨v, hv, rfl⟩, he⟩
    have hec : c = T (-v) := by
      rw [map_neg]
      exact eq_neg_of_add_eq_zero_left he
    have hc0 := hmeet c hc ⟨-v, hec.symm⟩
    have hv0 : v = 0 := by
      apply hT
      simpa [hc0] using he
    simp [hv0] at hv
  obtain ⟨U, ⟨hU, hbal⟩, hsub⟩ :=
    (nhds_basis_balanced ℝ (WeakDual ℝ X)).mem_iff.mp (hclosed.isOpen_compl.mem_nhds hnot)
  rw [← closure_subset_iff_isClosed]
  intro p hp
  have hnear : {r : ℝ | r • p ∈ interior U} ∈ 𝓝 (0 : ℝ) := by
    apply (continuous_id.smul continuous_const).continuousAt
    simpa using (interior_mem_nhds.mpr hU)
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp hnear
  let r := ε / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hrp : r • p ∈ interior U := hεsub (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr]
    dsimp [r]
    linarith)
  have hU' : U ∈ 𝓝 (r • p) := mem_interior_iff_mem_nhds.mp hrp
  have hevent : ∀ᶠ q in 𝓝 p, r • q ∈ U :=
    (continuous_const_smul r).continuousAt hU'
  let B := T '' closedBall (0 : V) r⁻¹
  have hB : IsCompact B := (isCompact_closedBall (0 : V) r⁻¹).image T.continuous
  have hBC : IsClosed (C + B) := hC.add_right_of_isCompact hB
  have hsmall : p ∈ C + B := by
    rw [← hBC.closure_eq]
    apply mem_closure_iff_frequently.mpr
    apply (mem_closure_iff_frequently.mp hp).mp
    filter_upwards [hevent] with q hq hmem
    obtain ⟨c, hc, _, ⟨v, rfl⟩, rfl⟩ := hmem
    refine ⟨c, hc, T v, ⟨v, ?_, rfl⟩, rfl⟩
    change dist v 0 ≤ r⁻¹
    rw [dist_zero_right]
    by_contra! hh
    have hw : 1 < ‖r • v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_comm, ← div_lt_iff₀ hr] 
      simpa [one_div] using hh
    let t : ℝ := ‖r • v‖⁻¹
    have ht : 0 < t := inv_pos.mpr (lt_trans zero_lt_one hw)
    have htn : ‖t‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_pos ht]
      exact inv_le_one_of_one_le₀ hw.le
    have hW : t • (r • v) ∈ sphere (0 : V) 1 := by
      rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      exact inv_mul_cancel₀ (lt_trans zero_lt_one hw).ne'
    have hbad : t • (r • (c + T v)) ∈ C + S := by
      refine ⟨t • (r • c), hscale t ht _ (hscale r hr _ hc), T (t • (r • v)), ⟨_, hW, rfl⟩, ?_⟩
      simp only [map_smul, smul_add]
    exact hsub (hbal.smul_mem htn hq) hbad
  obtain ⟨c, hc, _, ⟨v, _, rfl⟩, he⟩ := hsmall
  exact ⟨c, hc, T v, mem_range_self v, he⟩
