import OMAStatements.S_arxiv_1905_09516

open Filter MeasureTheory OMA.S_arxiv_1905_09516

private lemma iter_hom_one {G : Type*} [Group G] (φ : G →* G) :
    ∀ i : ℕ, (φ^[i]) (1 : G) = 1
  | 0 => rfl
  | i + 1 => by
      rw [Function.iterate_succ_apply', iter_hom_one φ i, map_one]

private lemma cotrajectory_mem_nhds {G : Type*} [Group G] [TopologicalSpace G]
    (φ : G →* G) (hφ : Continuous φ) (U : CompactNeighborhoods G) (n : ℕ) :
    cotrajectory φ U.val n ∈ nhds (1 : G) := by
  unfold cotrajectory
  rw [Filter.biInter_finset_mem]
  intro i _
  have hcont : Continuous (φ^[i]) := hφ.iterate i
  have h1 : (φ^[i]) (1 : G) = 1 := iter_hom_one φ i
  have hmem : U.val ∈ nhds ((φ^[i]) (1 : G)) := by
    rw [h1]
    exact U.property.2
  exact hcont.continuousAt.preimage_mem_nhds hmem

private lemma cotrajectory_subset_self {G : Type*} (φ : G → G) (U : Set G) (n : ℕ) :
    cotrajectory φ U n ⊆ U := by
  intro x hx
  unfold cotrajectory at hx
  simp only [Set.mem_iInter, Finset.mem_range] at hx
  exact hx 0 (Nat.zero_lt_succ n)

private lemma cotrajectory_mono {G : Type*} (φ : G → G) {U V : Set G} (hUV : U ⊆ V) (n : ℕ) :
    cotrajectory φ U n ⊆ cotrajectory φ V n := by
  intro x hx
  unfold cotrajectory at hx ⊢
  simp only [Set.mem_iInter] at hx ⊢
  intro i hi
  exact hUV (hx i hi)

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_09516.main := by
  intro G _ _ _ _ _ _ _ μ _ φ hφ
  have hanti : ∀ U V : CompactNeighborhoods G, U.val ⊆ V.val →
      localEntropy μ φ V.val ≤ localEntropy μ φ U.val := by
    intro U V hUV
    unfold localEntropy
    refine Filter.limsup_le_limsup (Eventually.of_forall fun n => ?_)
    dsimp only
    rw [← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_div, ← EReal.coe_div, EReal.coe_le_coe_iff]
    have hpos_den : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hpos_den)
    refine neg_le_neg ?_
    have hV_lt_top : μ (cotrajectory φ V.val n) < ⊤ :=
      lt_of_le_of_lt (measure_mono (cotrajectory_subset_self φ V.val n)) V.property.1.measure_lt_top
    have hU_lt_top : μ (cotrajectory φ U.val n) < ⊤ :=
      lt_of_le_of_lt (measure_mono (cotrajectory_subset_self φ U.val n)) U.property.1.measure_lt_top
    have hU_nhds : cotrajectory φ U.val n ∈ nhds (1 : G) :=
      cotrajectory_mem_nhds φ hφ U n
    have hU_pos_enn : 0 < μ (cotrajectory φ U.val n) := by
      have h1 : (1 : G) ∈ interior (cotrajectory φ U.val n) := mem_interior_iff_mem_nhds.mpr hU_nhds
      have hne : (interior (cotrajectory φ U.val n)).Nonempty := ⟨1, h1⟩
      exact lt_of_lt_of_le (isOpen_interior.measure_pos μ hne) (measure_mono interior_subset)
    have hU_pos : 0 < μ.real (cotrajectory φ U.val n) :=
      ENNReal.toReal_pos (ne_of_gt hU_pos_enn) (ne_of_lt hU_lt_top)
    have hmono_real : μ.real (cotrajectory φ U.val n) ≤ μ.real (cotrajectory φ V.val n) :=
      measureReal_mono (cotrajectory_mono φ hUV n) (ne_of_lt hV_lt_top)
    exact Real.log_le_log hU_pos hmono_real
  refine ⟨hanti, ?_⟩
  intro B hB
  apply le_antisymm
  · refine iSup_le fun U => ?_
    obtain ⟨V, hVB, hVU⟩ := hB U
    exact le_trans (hanti V U hVU) (le_iSup (fun W : B => localEntropy μ φ W.val.val) ⟨V, hVB⟩)
  · refine iSup_le fun V => ?_
    exact le_iSup (fun U : CompactNeighborhoods G => localEntropy μ φ U.val) V.val
