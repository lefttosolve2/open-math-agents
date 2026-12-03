import OMAStatements.S_mo_384536
import Mathlib

namespace OMA.P_mo_384536

open MeasureTheory Set OMA.S_mo_384536
open scoped ENNReal

lemma good_mono {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace X]
    {μ : Measure X} {f g : X → Y} {δ δ' : ℝ≥0∞} {K : Set X}
    (h : Good μ f g δ K) (hle : δ ≤ δ') : Good μ f g δ' K :=
  ⟨h.1, h.2.1, h.2.2.1, lt_of_lt_of_le h.2.2.2 hle⟩

lemma eq_zero_of_forall_pos_le {a : ℝ≥0∞} (h : ∀ ε : ℝ≥0∞, 0 < ε → a ≤ ε) : a = 0 := by
  by_contra hne
  have hP : 0 < a := pos_iff_ne_zero.mpr hne
  obtain ⟨ε, hε0, hεP⟩ := exists_between hP
  exact absurd (h ε hε0) (not_le.mpr hεP)

lemma partII {X Y : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    (μ : Measure X) (f g : X → Y) (δ : ℝ≥0∞) (hδ : 0 < δ)
    (hno : ¬ ∃ K, Good μ f g δ K) :
    sInf {δ : ℝ≥0∞ | 0 < δ ∧ ∀ K, Good μ f g δ K → ∀ x ∈ K, edist (f x) (g x) ≤ δ} = 0 ∧
    δ ≤ sInf {δ : ℝ≥0∞ | 0 < δ ∧ ∃ K, Good μ f g δ K ∧ ∀ x ∈ K, edist (f x) (g x) ≤ δ} := by
  constructor
  · apply eq_zero_of_forall_pos_le
    intro ε hε
    have hmem : min ε δ ∈
        {δ : ℝ≥0∞ | 0 < δ ∧ ∀ K, Good μ f g δ K → ∀ x ∈ K, edist (f x) (g x) ≤ δ} := by
      refine ⟨lt_min hε hδ, fun K hK => ?_⟩
      exact absurd ⟨K, good_mono hK (min_le_right _ _)⟩ hno
    exact (sInf_le hmem).trans (min_le_left _ _)
  · apply le_sInf
    rintro δ' ⟨_, K, hK, _⟩
    by_contra hlt
    exact hno ⟨K, good_mono hK (not_le.mp hlt).le⟩

lemma partIa {X Y : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    (μ : Measure X) (f g : X → Y)
    (hall : ∀ δ > 0, ∃ K, Good μ f g δ K) :
    sInf {δ : ℝ≥0∞ | 0 < δ ∧ ∀ K, Good μ f g δ K → ∀ x ∈ K, edist (f x) (g x) ≤ δ} =
      ⨆ x, edist (f x) (g x) := by
  apply le_antisymm
  · rcases eq_or_ne (⨆ x, edist (f x) (g x)) 0 with h0 | hne
    · rw [h0]
      apply le_of_eq
      apply eq_zero_of_forall_pos_le
      intro ε hε
      apply sInf_le
      refine ⟨hε, fun K _ x _ => ?_⟩
      calc edist (f x) (g x) ≤ ⨆ x, edist (f x) (g x) :=
            le_iSup (fun x => edist (f x) (g x)) x
        _ = 0 := h0
        _ ≤ ε := bot_le
    · apply sInf_le
      exact ⟨pos_iff_ne_zero.mpr hne, fun K _ x _ => le_iSup (fun x => edist (f x) (g x)) x⟩
  · apply le_sInf
    rintro δ ⟨hδ, hprop⟩
    apply iSup_le
    intro x
    obtain ⟨K₀, hK₀⟩ := hall δ hδ
    by_cases hx : x ∈ K₀
    · exact hprop K₀ hK₀ x hx
    · have hgood : Good μ f g δ (K₀ ∪ {x}) := by
        refine ⟨hK₀.1.union isCompact_singleton, ?_, ?_, ?_⟩
        · exact hK₀.2.1.union_of_isClosed (continuousOn_singleton f x) hK₀.1.isClosed
            isClosed_singleton
        · exact hK₀.2.2.1.union_of_isClosed (continuousOn_singleton g x) hK₀.1.isClosed
            isClosed_singleton
        · exact lt_of_le_of_lt (measure_mono (compl_subset_compl.mpr subset_union_left))
            hK₀.2.2.2
      exact hprop _ hgood x (Or.inr rfl)

lemma partIb {X Y : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (f g : X → Y)
    (hall : ∀ δ > 0, ∃ K, Good μ f g δ K) :
    sInf {δ : ℝ≥0∞ | 0 < δ ∧ ∃ K, Good μ f g δ K ∧ ∀ x ∈ K, edist (f x) (g x) ≤ δ} =
      sInf {δ : ℝ≥0∞ | 0 < δ ∧ μ {x | δ < edist (f x) (g x)} < δ} := by
  refine congrArg sInf (Set.ext fun δ => ⟨?_, ?_⟩)
  · rintro ⟨hδ, K, hK, hD⟩
    refine ⟨hδ, lt_of_le_of_lt (measure_mono ?_) hK.2.2.2⟩
    intro x hx hxK
    exact absurd (hD x hxK) (not_le.mpr hx)
  · rintro ⟨hδ, hm⟩
    refine ⟨hδ, ?_⟩
    have hmtop : μ {x | δ < edist (f x) (g x)} ≠ ⊤ := measure_ne_top μ _
    obtain ⟨K₁, hK₁⟩ := hall (δ - μ {x | δ < edist (f x) (g x)}) (tsub_pos_of_lt hm)
    have hDc : ContinuousOn (fun x => edist (f x) (g x)) K₁ :=
      continuous_edist.comp_continuousOn (hK₁.2.1.prodMk hK₁.2.2.1)
    have hcl : IsClosed (K₁ ∩ (fun x => edist (f x) (g x)) ⁻¹' Set.Iic δ) :=
      hDc.preimage_isClosed_of_isClosed hK₁.1.isClosed isClosed_Iic
    refine ⟨K₁ ∩ (fun x => edist (f x) (g x)) ⁻¹' Set.Iic δ,
      ⟨hK₁.1.of_isClosed_subset hcl inter_subset_left, hK₁.2.1.mono inter_subset_left,
        hK₁.2.2.1.mono inter_subset_left, ?_⟩, fun x hx => hx.2⟩
    have hsub : (K₁ ∩ (fun x => edist (f x) (g x)) ⁻¹' Set.Iic δ)ᶜ ⊆
        K₁ᶜ ∪ {x | δ < edist (f x) (g x)} := by
      intro x hx
      by_cases hxK : x ∈ K₁
      · right
        by_contra hnot
        have hle : edist (f x) (g x) ≤ δ := not_lt.mp hnot
        exact hx ⟨hxK, hle⟩
      · left
        exact hxK
    calc μ (K₁ ∩ (fun x => edist (f x) (g x)) ⁻¹' Set.Iic δ)ᶜ
        ≤ μ (K₁ᶜ ∪ {x | δ < edist (f x) (g x)}) := measure_mono hsub
      _ ≤ μ K₁ᶜ + μ {x | δ < edist (f x) (g x)} := measure_union_le _ _
      _ < (δ - μ {x | δ < edist (f x) (g x)}) + μ {x | δ < edist (f x) (g x)} :=
          ENNReal.add_lt_add_right hmtop hK₁.2.2.2
      _ = δ := tsub_add_cancel_of_le hm.le

end OMA.P_mo_384536

theorem OMA.solution : type_of% @OMA.S_mo_384536.main := by
  intro X Y _ _ _ _ _ _ _ μ _ f g _ _ D P M F
  exact ⟨fun h => ⟨OMA.P_mo_384536.partIa μ f g h, OMA.P_mo_384536.partIb μ f g h⟩,
    fun δ hδ h => OMA.P_mo_384536.partII μ f g δ hδ h⟩
