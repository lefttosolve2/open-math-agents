import OMAStatements.S_mo_384536

namespace OMA.P_mo_384536

open OMA.S_mo_384536 MeasureTheory Set Filter Topology
open scoped ENNReal

private lemma continuousOn_union_singleton {X Y : Type*} [MetricSpace X] [TopologicalSpace Y]
    {f : X → Y} {K : Set X} (hK : IsCompact K) (hf : ContinuousOn f K) (x₀ : X) :
    ContinuousOn f (K ∪ {x₀}) := by
  by_cases hx₀ : x₀ ∈ K
  · rwa [union_eq_left.mpr (singleton_subset_iff.mpr hx₀)]
  · intro x hx
    rcases hx with hxK | rfl
    · have hnhds : K ∈ 𝓝[K ∪ {x₀}] x := by
        have hopen : IsOpen ({x₀}ᶜ : Set X) := isClosed_singleton.isOpen_compl
        have hmem : ({x₀}ᶜ : Set X) ∈ 𝓝 x := hopen.mem_nhds (fun h => hx₀ (h ▸ hxK))
        have hsub : (K ∪ {x₀}) ∩ {x₀}ᶜ ⊆ K := by
          intro y hy
          rcases hy.1 with hyK | hy0
          · exact hyK
          · exact (hy.2 hy0).elim
        exact Filter.mem_of_superset (inter_mem_nhdsWithin (K ∪ {x₀}) hmem) hsub
      exact (hf x hxK).mono_left (nhdsWithin_le_iff.mpr hnhds)
    · have hnhds : ({x} : Set X) ∈ 𝓝[K ∪ {x}] x := by
        have hopen : IsOpen (Kᶜ : Set X) := hK.isClosed.isOpen_compl
        have hmem : Kᶜ ∈ 𝓝 x := hopen.mem_nhds hx₀
        have hsub : (K ∪ {x}) ∩ Kᶜ ⊆ {x} := by
          intro y hy
          rcases hy.1 with hyK | hy0
          · exact (hy.2 hyK).elim
          · exact hy0
        exact Filter.mem_of_superset (inter_mem_nhdsWithin (K ∪ {x}) hmem) hsub
      have hsing : ContinuousWithinAt f {x} x := continuousWithinAt_singleton
      exact hsing.mono_left (nhdsWithin_le_iff.mpr hnhds)

theorem solution : type_of% @OMA.S_mo_384536.main := by
  intro X Y _ _ _ _ _ _ _ μ _ f g _ _
  dsimp only
  set D : X → ℝ≥0∞ := fun x => edist (f x) (g x)
  set SP : Set ℝ≥0∞ := {δ : ℝ≥0∞ | 0 < δ ∧ ∀ K, Good μ f g δ K → ∀ x ∈ K, D x ≤ δ}
  set SM : Set ℝ≥0∞ := {δ : ℝ≥0∞ | 0 < δ ∧ ∃ K, Good μ f g δ K ∧ ∀ x ∈ K, D x ≤ δ}
  set SF : Set ℝ≥0∞ := {δ : ℝ≥0∞ | 0 < δ ∧ μ {x | δ < D x} < δ}
  constructor
  · intro hgood
    constructor
    · apply le_antisymm
      · refine le_of_forall_pos_le_add fun ε hε => ?_
        by_cases htop : (⨆ x, D x) = ⊤
        · simp [htop]
        · have hmem : (⨆ x, D x) + ε ∈ SP := by
            refine ⟨lt_of_lt_of_le hε le_add_self, ?_⟩
            intro K _ x _
            exact le_trans (le_iSup D x) le_self_add
          exact sInf_le hmem
      · refine iSup_le fun x₀ => ?_
        refine le_sInf ?_
        intro δ hδ
        obtain ⟨K, hK⟩ := hgood δ hδ.1
        have hK' : Good μ f g δ (K ∪ {x₀}) := by
          refine ⟨hK.1.union isCompact_singleton,
            continuousOn_union_singleton hK.1 hK.2.1 x₀,
            continuousOn_union_singleton hK.1 hK.2.2.1 x₀, ?_⟩
          calc
            μ (K ∪ {x₀})ᶜ ≤ μ Kᶜ := measure_mono (compl_subset_compl.mpr subset_union_left)
            _ < δ := hK.2.2.2
        exact hδ.2 (K ∪ {x₀}) hK' x₀ (Or.inr rfl)
    · apply le_antisymm
      · refine le_sInf ?_
        intro δ hδ
        refine ENNReal.le_of_forall_pos_le_add fun ε hε hδ_ne => ?_
        have hmem : δ + (ε : ℝ≥0∞) ∈ SM := by
          have hpos : 0 < δ + (ε : ℝ≥0∞) := lt_of_lt_of_le hδ.1 le_self_add
          have hgap : μ {x | δ < D x} < δ + (ε : ℝ≥0∞) :=
            lt_of_lt_of_le hδ.2 le_self_add
          have hsub_pos : 0 < (ε : ℝ≥0∞) := ENNReal.coe_pos.mpr hε
          obtain ⟨K₀, hK₀⟩ := hgood (ε : ℝ≥0∞) hsub_pos
          let K : Set X := K₀ ∩ {x | D x ≤ δ}
          have hcontD : ContinuousOn D K₀ :=
            continuous_edist.comp_continuousOn (hK₀.2.1.prodMk hK₀.2.2.1)
          have hK_comp : IsCompact K := by
            have hcl_sub : IsClosed {x : K₀ | D x.val ≤ δ} :=
              isClosed_le hcontD.domRestrict continuous_const
            have hcomp_sub : IsCompact {x : K₀ | D x.val ≤ δ} :=
              (isCompact_iff_compactSpace.mp hK₀.1).isCompact_univ.of_isClosed_subset
                hcl_sub (subset_univ _)
            have himg : (Subtype.val : K₀ → X) '' {x : K₀ | D x.val ≤ δ} = K := by
              ext x
              simp only [mem_image, mem_ofPred_eq, Subtype.exists, exists_and_right,
                exists_eq_right, K, mem_inter_iff]
              tauto
            rw [← himg]
            exact hcomp_sub.image continuous_subtype_val
          have hKc : Kᶜ = K₀ᶜ ∪ {x | δ < D x} := by
            ext x
            simp only [K, compl_inter, mem_union, mem_compl_iff, mem_ofPred_eq, not_le]
          have hmeas : μ Kᶜ < δ + (ε : ℝ≥0∞) := by
            calc
              μ Kᶜ = μ (K₀ᶜ ∪ {x | δ < D x}) := by rw [hKc]
              _ ≤ μ K₀ᶜ + μ {x | δ < D x} := measure_union_le _ _
              _ < (ε : ℝ≥0∞) + δ := ENNReal.add_lt_add hK₀.2.2.2 hδ.2
              _ = δ + (ε : ℝ≥0∞) := add_comm _ _
          refine ⟨hpos, K, ⟨hK_comp, hK₀.2.1.mono inter_subset_left,
            hK₀.2.2.1.mono inter_subset_left, hmeas⟩, ?_⟩
          intro x hx
          exact le_trans hx.2 le_self_add
        exact sInf_le hmem
      · refine le_sInf ?_
        intro δ hδ
        rcases hδ with ⟨hδpos, K, hK, hle⟩
        have hsub : {x | δ < D x} ⊆ Kᶜ := fun x hx hxK => not_le_of_gt hx (hle x hxK)
        have hmem : δ ∈ SF := ⟨hδpos, lt_of_le_of_lt (measure_mono hsub) hK.2.2.2⟩
        exact sInf_le hmem
  · intro δ hδpos hno
    constructor
    · refine le_antisymm ?_ bot_le
      refine le_of_forall_pos_le_add fun ε hε => ?_
      rw [zero_add]
      let η : ℝ≥0∞ := min δ ε
      have hη_pos : 0 < η := lt_min hδpos hε
      have hη_le_δ : η ≤ δ := min_le_left _ _
      have hη_le_ε : η ≤ ε := min_le_right _ _
      have hmem : η ∈ SP := by
        refine ⟨hη_pos, fun K hK => ?_⟩
        exfalso
        exact hno ⟨K, hK.1, hK.2.1, hK.2.2.1, lt_of_lt_of_le hK.2.2.2 hη_le_δ⟩
      exact le_trans (sInf_le hmem) hη_le_ε
    · refine le_sInf ?_
      intro η hη
      by_contra hlt
      push Not at hlt
      rcases hη with ⟨_, K, hK, _⟩
      exact hno ⟨K, hK.1, hK.2.1, hK.2.2.1, lt_trans hK.2.2.2 hlt⟩

end OMA.P_mo_384536

theorem OMA.solution : type_of% @OMA.S_mo_384536.main :=
  OMA.P_mo_384536.solution
