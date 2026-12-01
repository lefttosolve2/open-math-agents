import OMAStatements.S_mo_152261

open Set Filter MeasureTheory
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_152261.main := by
  classical
  intro B N a
  obtain ⟨z, hzN, hz2, hzB⟩ := ((eventually_ge_atTop N).and
    ((eventually_ge_atTop 2).and ((Real.tendsto_log_atTop.comp
      tendsto_natCast_atTop_atTop).eventually_gt_atTop B))).exists
  let nodes := (Finset.Ico 1 z).image (fun d : ℕ ↦ Real.log d / Real.log z)
  let G (x : ℝ) : ℝ := if x ∈ nodes then 0 else 1
  refine ⟨z, hzN, hz2, G, ⟨nodes, ?_⟩, ?_, ?_⟩
  · intro x hx
    have ho : (↑nodes : Set ℝ)ᶜ ∈ 𝓝 x := nodes.finite_toSet.isClosed.isOpen_compl.mem_nhds hx
    filter_upwards [ho] with y hy
    simp [G, hx, show y ∉ nodes from hy]
  · intro x
    have h0 (y : ℝ) : 0 ≤ G y := by unfold G; split <;> norm_num
    have h1 (y : ℝ) : G y ≤ 1 := by unfold G; split <;> norm_num
    by_cases hx : x ∈ nodes
    · have hm : IsLocalMin G x := Filter.Eventually.of_forall (fun y ↦ by simpa [G, hx] using h0 y)
      simp [hm.deriv_eq_zero, G, hx]
    · have hm : IsLocalMax G x := Filter.Eventually.of_forall (fun y ↦ by simpa [G, hx] using h1 y)
      simp [hm.deriv_eq_zero, G, hx]
  · have hsum : (∑ d ∈ Finset.Ico 1 z, a d * G (Real.log d / Real.log z)) = 0 :=
      Finset.sum_eq_zero fun d hd ↦ by
        have : Real.log d / Real.log z ∈ nodes := Finset.mem_image_of_mem _ hd
        simp [G,this]
    have he : ∫ x in (0:ℝ)..1, G x = ∫ _ in (0:ℝ)..1, (1:ℝ) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [nodes.finite_toSet.countable.ae_notMem volume] with x hx
      simp [G, show x ∉ nodes from hx]
    have hz : 0 ≤ Real.log z := Real.log_nonneg (by exact_mod_cast (show 1 ≤ z by omega))
    simpa [hsum, he, abs_of_nonneg hz] using hzB
