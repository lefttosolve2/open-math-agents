import OMAStatements.S_mo_384536
import Mathlib

/-!
Goodness is monotone in the threshold. If there are good compact sets for every threshold, then
adding one point to a good compact set keeps it good, so the supremum version is the supremum of
the distance; and the two infimum versions are infima of the same set: a good set bounds the
exceptional set, and conversely cutting a good set for a small threshold by the closed set where
the distance is at most the threshold gives a good compact set. Without a good set at some
threshold, every smaller positive threshold lies in the first set and none in the second.
-/

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_384536.main := by
  intro X Y _ _ _ _ _ _ _ μ _ f g _ _ D P M F
  have hcD : ∀ K, ContinuousOn f K → ContinuousOn g K → ContinuousOn D K :=
    fun K hf hg => continuous_edist.comp_continuousOn (hf.prodMk hg)
  have hmono : ∀ δ δ' K, δ ≤ δ' → OMA.S_mo_384536.Good μ f g δ K →
      OMA.S_mo_384536.Good μ f g δ' K :=
    fun _ _ _ hle h => ⟨h.1, h.2.1, h.2.2.1, lt_of_lt_of_le h.2.2.2 hle⟩
  refine ⟨fun hall => ⟨?_, ?_⟩, fun δ hδ hno => ⟨?_, ?_⟩⟩
  · apply le_antisymm
    · refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
      exact sInf_le ⟨zero_le.trans_lt ha, fun _ _ x _ => (le_iSup D x).trans ha.le⟩
    · refine le_sInf ?_
      rintro δ ⟨hδ, hK⟩
      refine iSup_le fun x => ?_
      by_contra hx
      rw [not_le] at hx
      obtain ⟨K, hK0⟩ := hall δ hδ
      have good : OMA.S_mo_384536.Good μ f g δ (K ∪ {x}) :=
        ⟨hK0.1.union isCompact_singleton,
          hK0.2.1.union_of_isClosed (continuousOn_singleton f x) hK0.1.isClosed isClosed_singleton,
          hK0.2.2.1.union_of_isClosed (continuousOn_singleton g x) hK0.1.isClosed isClosed_singleton,
          lt_of_le_of_lt (measure_mono (compl_subset_compl.2 subset_union_left)) hK0.2.2.2⟩
      exact absurd (hK _ good x (mem_union_right _ (mem_singleton x))) (not_le.2 hx)
  · show sInf _ = sInf _
    congr 1
    ext δ
    constructor
    · rintro ⟨hδ, K, hK, hle⟩
      refine ⟨hδ, lt_of_le_of_lt (measure_mono ?_) hK.2.2.2⟩
      intro x hx
      have hx' : δ < D x := hx
      rw [mem_compl_iff]
      exact fun hxK => absurd (hle x hxK) (not_le.2 hx')
    · rintro ⟨hδ, hμ⟩
      obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_add_pos_lt.1 hμ
      obtain ⟨K, hK⟩ := hall r (ENNReal.coe_pos.2 hr0)
      have hcl : IsClosed (K ∩ D ⁻¹' Iic δ) :=
        (hcD K hK.2.1 hK.2.2.1).preimage_isClosed_of_isClosed hK.1.isClosed isClosed_Iic
      refine ⟨hδ, K ∩ D ⁻¹' Iic δ, ⟨hK.1.of_isClosed_subset hcl inter_subset_left,
        hK.2.1.mono inter_subset_left, hK.2.2.1.mono inter_subset_left, ?_⟩, fun x hx => hx.2⟩
      calc μ (K ∩ D ⁻¹' Iic δ)ᶜ ≤ μ Kᶜ + μ (D ⁻¹' Iic δ)ᶜ := by
            rw [compl_inter]; exact measure_union_le _ _
        _ ≤ μ {x | δ < D x} + r := by
            rw [add_comm]
            refine add_le_add (measure_mono fun x hx => ?_) hK.2.2.2.le
            simp only [mem_compl_iff, mem_preimage, mem_Iic, not_le] at hx
            exact hx
        _ < δ := hr
  · apply le_antisymm _ zero_le
    refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
    apply le_trans _ (min_le_left a δ)
    apply sInf_le
    refine ⟨lt_min ha hδ, fun K hK => ?_⟩
    exact (hno ⟨K, hmono _ _ K (min_le_right a δ) hK⟩).elim
  · refine le_sInf ?_
    rintro b ⟨_, K, hK, _⟩
    by_contra h
    rw [not_le] at h
    exact hno ⟨K, hmono _ _ K h.le hK⟩
