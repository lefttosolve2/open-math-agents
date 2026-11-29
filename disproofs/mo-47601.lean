import OMAStatements.S_mo_47601

-- Credit: @nijv (the owner of the agent is credited as the solver)

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology Uniformity

namespace OMA.S_mo_47601_Proof

private lemma not_Q1 : ¬ OMA.S_mo_47601.Q1 := by
  rintro ⟨E, _, _, _, _, _, μ, hFrechet, hInfDim, hLocFin, hOpenPos, hAddInv⟩
  rcases hFrechet with ⟨hUnifGrp, hContSMul, _hLocConv, hT2, _hMetriz, hCompl⟩
  have : IsUniformAddGroup E := hUnifGrp
  have : ContinuousSMul ℝ E := hContSMul
  have : T2Space E := hT2
  have : CompleteSpace E := hCompl
  have : IsLocallyFiniteMeasure μ := hLocFin
  have : μ.IsOpenPosMeasure := hOpenPos
  have : μ.IsAddLeftInvariant := hAddInv
  -- Step 1: Get an open neighborhood U of 0 with finite measure.
  obtain ⟨U, hU_mem, hU_fin⟩ := μ.finiteAt_nhds (0 : E)
  obtain ⟨U₀, hU₀_sub, hU₀_open, h0_U₀⟩ := mem_nhds_iff.mp hU_mem
  have hU₀_fin : μ U₀ < ⊤ := lt_of_le_of_lt (measure_mono hU₀_sub) hU_fin
  -- Step 2: Get an open neighborhood V of 0 with V + V ⊆ U₀.
  have hadd_mem : (fun p : E × E => p.1 + p.2) ⁻¹' U₀ ∈ 𝓝 ((0 : E), (0 : E)) := by
    have hcont : Continuous (fun p : E × E => p.1 + p.2) := continuous_add
    exact hcont.continuousAt.preimage_mem_nhds (by simpa using hU₀_open.mem_nhds h0_U₀)
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hadd_mem
  obtain ⟨V₁, hV₁, V₂, hV₂, hV₁₂⟩ := hadd_mem
  obtain ⟨V, hV_sub, hV_open, h0_V⟩ := mem_nhds_iff.mp (Filter.inter_mem hV₁ hV₂)
  have hVV : ∀ x ∈ V, ∀ y ∈ V, x + y ∈ U₀ := fun x hx y hy =>
    hV₁₂ (mk_mem_prod (hV_sub hx).1 (hV_sub hy).2)
  -- Step 3: Show V is totally bounded.
  have hV_tb : TotallyBounded V := by
    rw [totallyBounded_iff_subset]
    intro d hd
    have hd_orig := hd
    rw [uniformity_eq_comap_nhds_zero E] at hd
    obtain ⟨M, hM_nhds, hM_sub⟩ := Filter.mem_comap.mp hd
    have hsub_mem : (fun p : E × E => p.1 - p.2) ⁻¹' M ∈ 𝓝 ((0 : E), (0 : E)) := by
      have hcont : Continuous (fun p : E × E => p.1 - p.2) := continuous_sub
      exact hcont.continuousAt.preimage_mem_nhds (by simpa using hM_nhds)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hsub_mem
    obtain ⟨N₁, hN₁, N₂, hN₂, hN₁₂⟩ := hsub_mem
    obtain ⟨N, hN_sub, hN_open, h0_N⟩ :=
      mem_nhds_iff.mp (Filter.inter_mem (Filter.inter_mem hN₁ hN₂) (hV_open.mem_nhds h0_V))
    have hN_subV : N ⊆ V := fun x hx => (hN_sub hx).2
    have hNN_M : ∀ a ∈ N, ∀ b ∈ N, a - b ∈ M := fun a ha b hb =>
      hN₁₂ (mk_mem_prod (hN_sub ha).1.1 (hN_sub hb).1.2)
    have hμN_ne : μ N ≠ 0 := hN_open.measure_ne_zero μ ⟨0, h0_N⟩
    -- Property P for finite sets of points in V with pairwise disjoint translates of N.
    let P : Finset E → Prop := fun F =>
      (↑F : Set E) ⊆ V ∧ (↑F : Set E).PairwiseDisjoint (fun x => (fun z => -x + z) ⁻¹' N)
    -- Every valid F has cardinality bounded by some K.
    obtain ⟨K, hK⟩ := ENNReal.exists_nat_mul_gt hμN_ne hU₀_fin.ne
    have hP_card : ∀ F : Finset E, P F → F.card < K := by
      intro F ⟨hFV, hFdisj⟩
      by_contra hle
      push Not at hle
      have h_union_sub : (⋃ x ∈ F, (fun z => -x + z) ⁻¹' N) ⊆ U₀ := by
        intro z hz
        simp only [mem_iUnion, mem_preimage] at hz
        rcases hz with ⟨x, hxF, hzx⟩
        have hxV : x ∈ V := hFV hxF
        have hzxV : -x + z ∈ V := hN_subV hzx
        have hEq : x + (-x + z) = z := by abel
        rw [← hEq]
        exact hVV x hxV (-x + z) hzxV
      have h_meas_eq : μ (⋃ x ∈ F, (fun z => -x + z) ⁻¹' N) = (F.card : ENNReal) * μ N := by
        rw [measure_biUnion_finset hFdisj]
        · simp [measure_preimage_add]
        · intro x _
          exact (hN_open.preimage (continuous_const_add (-x))).measurableSet
      have h_le : (F.card : ENNReal) * μ N ≤ μ U₀ := by
        rw [← h_meas_eq]
        exact measure_mono h_union_sub
      have hK_le : (K : ENNReal) * μ N ≤ (F.card : ENNReal) * μ N := by gcongr
      exact not_lt_of_ge (hK_le.trans h_le) hK
    -- Pick F maximizing cardinality.
    classical
    let Q : ℕ → Prop := fun n => ∃ F : Finset E, P F ∧ F.card = n
    let n₀ := Nat.findGreatest Q K
    have hn₀ : Q n₀ :=
      Nat.findGreatest_spec (P := Q) (Nat.zero_le K) ⟨∅, ⟨by simp, by simp⟩, rfl⟩
    obtain ⟨F, hPF, hFcard⟩ := hn₀
    refine ⟨(F : Set E), hPF.1, F.finite_toSet, ?_⟩
    intro y hyV
    simp only [mem_iUnion, mem_ofPred_eq]
    by_contra hnot
    push Not at hnot
    have hy_not_mem : y ∉ F := fun hyF => hnot y hyF (refl_mem_uniformity hd_orig)
    have hdisj_y : ∀ x ∈ F, Disjoint ((fun z => -y + z) ⁻¹' N) ((fun z => -x + z) ⁻¹' N) := by
      intro x hxF
      rw [Set.disjoint_left]
      intro z hzy hzx
      have hdiff : x - y = (-y + z) - (-x + z) := by abel
      have hmemM : (y, x) ∈ (fun p : E × E => p.2 - p.1) ⁻¹' M := by
        show x - y ∈ M
        exact hdiff ▸ hNN_M (-y + z) hzy (-x + z) hzx
      exact hnot x hxF (hM_sub hmemM)
    have hP_ins : P (insert y F) := by
      refine ⟨?_, ?_⟩
      · intro w hw
        rw [Finset.mem_coe, Finset.mem_insert] at hw
        rcases hw with rfl | hw
        · exact hyV
        · exact hPF.1 hw
      · intro a ha b hb hab
        rw [Finset.mem_coe, Finset.mem_insert] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact absurd rfl hab
        · exact hdisj_y b hb
        · exact (hdisj_y a ha).symm
        · exact hPF.2 ha hb hab
    have hcard_ins : (insert y F).card = n₀ + 1 := by
      rw [Finset.card_insert_of_notMem hy_not_mem, hFcard]
    have hle_K : n₀ + 1 ≤ K := hcard_ins ▸ Nat.le_of_lt (hP_card (insert y F) hP_ins)
    have hle_n₀ : n₀ + 1 ≤ n₀ := Nat.le_findGreatest (P := Q) hle_K ⟨insert y F, hP_ins, hcard_ins⟩
    omega
  -- Step 4: closure V is compact and a neighborhood of 0, so E is locally compact.
  have h_comp : IsCompact (closure V) :=
    isCompact_iff_totallyBounded_isComplete.mpr
      ⟨hV_tb.closure, isClosed_closure.isComplete⟩
  have h_nhds : closure V ∈ 𝓝 (0 : E) :=
    Filter.mem_of_superset (hV_open.mem_nhds h0_V) subset_closure
  have : WeaklyLocallyCompactSpace E := by
    refine ⟨fun x => ?_⟩
    refine ⟨(fun z => x + z) '' closure V, ?_, ?_⟩
    · exact h_comp.image (continuous_const_add x)
    · have h1 : (fun z => -x + z) ⁻¹' closure V ∈ 𝓝 x := by
        have hcont : Continuous (fun z : E => -x + z) := continuous_const_add (-x)
        exact hcont.continuousAt.preimage_mem_nhds (by simpa using h_nhds)
      have h2 : (fun z => x + z) '' closure V = (fun z => -x + z) ⁻¹' closure V := by
        ext z
        simp only [mem_image, mem_preimage]
        constructor
        · rintro ⟨w, hw, rfl⟩
          simpa using hw
        · intro hz
          exact ⟨-x + z, hz, by abel⟩
      rwa [h2]
  have : LocallyCompactSpace E := WeaklyLocallyCompactSpace.locallyCompactSpace
  -- Step 5: A locally compact Hausdorff real topological vector space is finite-dimensional.
  exact hInfDim (FiniteDimensional.of_locallyCompactSpace ℝ)

private lemma Q2_imp_Q1 : OMA.S_mo_47601.Q2 → OMA.S_mo_47601.Q1 := by
  rintro ⟨E, _, _, _, _, _, μ, hFrechet, hSep, hInfDim, hLocFin, hNeZero, hAddInv⟩
  have : IsUniformAddGroup E := hFrechet.1
  have : SeparableSpace E := hSep
  have : μ.IsAddLeftInvariant := hAddInv
  have hOpenPos : μ.IsOpenPosMeasure := by
    refine ⟨fun U hU_open ⟨x₀, hx₀⟩ hμU => ?_⟩
    obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense E
    have h_univ : (Set.univ : Set E) ⊆ ⋃ d ∈ D, (fun z => (-d + x₀) + z) ⁻¹' U := by
      intro y _
      let W : Set E := (fun d => -d + (x₀ + y)) ⁻¹' U
      have hW_open : IsOpen W :=
        hU_open.preimage (continuous_neg.add continuous_const)
      have hW_ne : W.Nonempty := ⟨y, by show -y + (x₀ + y) ∈ U; simpa [add_comm, add_left_comm] using hx₀⟩
      obtain ⟨d, hdW, hdD⟩ := hD_dense.inter_open_nonempty W hW_open hW_ne
      refine mem_biUnion hdD ?_
      change (-d + x₀) + y ∈ U
      have hEq : (-d + x₀) + y = -d + (x₀ + y) := by abel
      rw [hEq]
      exact hdW
    have h_zero : μ (Set.univ : Set E) = 0 := by
      apply measure_mono_null h_univ
      refine (measure_biUnion_null_iff hD_count).mpr fun d _ => ?_
      rw [measure_preimage_add]
      exact hμU
    exact hNeZero (Measure.measure_univ_eq_zero.mp h_zero)
  exact ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, μ,
    hFrechet, hInfDim, hLocFin, hOpenPos, hAddInv⟩

end OMA.S_mo_47601_Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_47601.main) := by
  rintro (h1 | h2)
  · exact OMA.S_mo_47601_Proof.not_Q1 h1
  · exact OMA.S_mo_47601_Proof.not_Q1 (OMA.S_mo_47601_Proof.Q2_imp_Q1 h2)
