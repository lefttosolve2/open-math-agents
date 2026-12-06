import OMAStatements.S_mo_384536
import Mathlib

open MeasureTheory Set
open scoped ENNReal

namespace P14J6M384536

open OMA.S_mo_384536

theorem good_mono {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace X]
    (μ : Measure X) (f g : X → Y) {δ δ' : ℝ≥0∞} {K : Set X} (h : Good μ f g δ K) (hle : δ ≤ δ') :
    Good μ f g δ' K :=
  ⟨h.1, h.2.1, h.2.2.1, lt_of_lt_of_le h.2.2.2 hle⟩

theorem good_insert {X Y : Type*} [MetricSpace X] [TopologicalSpace Y] [MeasurableSpace X]
    (μ : Measure X) (f g : X → Y) {δ : ℝ≥0∞} {K : Set X} (h : Good μ f g δ K) (x : X) :
    Good μ f g δ (K ∪ {x}) := by
  refine ⟨h.1.union isCompact_singleton,
    h.2.1.union_of_isClosed (continuousOn_singleton _ _) h.1.isClosed isClosed_singleton,
    h.2.2.1.union_of_isClosed (continuousOn_singleton _ _) h.1.isClosed isClosed_singleton, ?_⟩
  exact lt_of_le_of_lt (measure_mono (compl_subset_compl.2 subset_union_left)) h.2.2.2

theorem sInf_eq (s : ℝ≥0∞) : sInf {δ : ℝ≥0∞ | 0 < δ ∧ s ≤ δ} = s := by
  apply le_antisymm
  · apply le_of_forall_gt_imp_ge_of_dense
    intro a ha
    exact sInf_le ⟨lt_of_le_of_lt (by positivity) ha, ha.le⟩
  · exact le_sInf fun δ hδ => hδ.2

end P14J6M384536

open P14J6M384536 OMA.S_mo_384536 in
theorem OMA.solution : type_of% @OMA.S_mo_384536.main := by
  intro X Y _ _ _ _ _ _ _ μ _ f g hf hg
  dsimp only
  constructor
  · intro hgood
    constructor
    · have hset : {δ : ℝ≥0∞ | 0 < δ ∧ ∀ K, Good μ f g δ K → ∀ x ∈ K, edist (f x) (g x) ≤ δ} =
          {δ | 0 < δ ∧ (⨆ x, edist (f x) (g x)) ≤ δ} := by
        ext δ
        simp only [Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hδ, h⟩
          refine ⟨hδ, iSup_le fun x => ?_⟩
          obtain ⟨K, hK⟩ := hgood δ hδ
          exact h _ (good_insert μ f g hK x) x (Or.inr rfl)
        · rintro ⟨hδ, h⟩
          exact ⟨hδ, fun K _ x _ => le_trans (le_iSup (fun x => edist (f x) (g x)) x) h⟩
      rw [hset, sInf_eq]
    · congr 1
      ext δ
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hδ, K, hK, hD⟩
        refine ⟨hδ, lt_of_le_of_lt (measure_mono ?_) hK.2.2.2⟩
        intro x hx
        intro hxK
        exact absurd (hD x hxK) (not_le.2 hx)
      · rintro ⟨hδ, hm⟩
        set m := μ {x | δ < edist (f x) (g x)} with hmdef
        have hε : 0 < δ - m := tsub_pos_of_lt hm
        obtain ⟨K, hK⟩ := hgood (δ - m) hε
        have hcont : ContinuousOn (fun x => edist (f x) (g x)) K := continuous_edist.comp_continuousOn (hK.2.1.prodMk hK.2.2.1)
        have hcl : IsClosed (K ∩ (fun x => edist (f x) (g x)) ⁻¹' Iic δ) :=
          hcont.preimage_isClosed_of_isClosed hK.1.isClosed isClosed_Iic
        refine ⟨hδ, K ∩ (fun x => edist (f x) (g x)) ⁻¹' Iic δ,
          ⟨hK.1.of_isClosed_subset hcl inter_subset_left, hK.2.1.mono inter_subset_left,
            hK.2.2.1.mono inter_subset_left, ?_⟩, fun x hx => hx.2⟩
        have hsub : (K ∩ (fun x => edist (f x) (g x)) ⁻¹' Iic δ)ᶜ ⊆
            Kᶜ ∪ {x | δ < edist (f x) (g x)} := by
          intro x hx
          by_cases hxK : x ∈ K
          · right
            simp only [Set.mem_ofPred_eq]
            by_contra hle
            push Not at hle
            exact hx ⟨hxK, hle⟩
          · left
            exact hxK
        calc μ (K ∩ (fun x => edist (f x) (g x)) ⁻¹' Iic δ)ᶜ
            ≤ μ (Kᶜ ∪ {x | δ < edist (f x) (g x)}) := measure_mono hsub
          _ ≤ μ Kᶜ + m := measure_union_le _ _
          _ < δ := lt_tsub_iff_right.1 hK.2.2.2
  · intro δ hδ hno
    constructor
    · apply le_antisymm ?_ (by simp)
      apply le_of_forall_gt_imp_ge_of_dense
      intro a ha
      apply sInf_le_of_le (b := min a δ)
      · exact ⟨lt_min ha hδ, fun K hK => absurd ⟨K, good_mono μ f g hK (min_le_right _ _)⟩ hno⟩
      · exact min_le_left _ _
    · apply le_sInf
      rintro δ' ⟨hδ', K, hK, -⟩
      by_contra hlt
      push Not at hlt
      exact hno ⟨K, good_mono μ f g hK hlt.le⟩
