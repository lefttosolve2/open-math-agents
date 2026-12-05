import OMAReductions.R_Erdos501_erdos_501_R1

/-!
Bridge from the open-set form of Erdős 501 to the original statement. Given bounded sets
`A x` of outer measure `< 1`, outer regularity of Lebesgue measure gives open supersets of
measure `< 1`; intersecting with a bounding interval `Ioo (-R) R` keeps them open, bounded
and of measure `< 1`. The open-set hypothesis yields an injective sequence `f`, and its
range is an infinite independent set for `A` since `A y ⊆ U y`.
-/

namespace OMABridge501

open MeasureTheory

lemma exists_open_bounded (A : Set ℝ) (hb : Bornology.IsBounded A)
    (hm : volume.toOuterMeasure A < 1) :
    ∃ U : Set ℝ, ∃ R : ℝ, A ⊆ U ∧ IsOpen U ∧ U ⊆ Set.Ioo (-R) R ∧ volume U < 1 := by
  have hm' : volume A < 1 := hm
  obtain ⟨V, hAV, hVo, hV⟩ := Set.exists_isOpen_lt_of_lt A 1 hm'
  obtain ⟨R, hR⟩ := hb.subset_ball 0
  have hball : Metric.ball (0 : ℝ) R = Set.Ioo (-R) R := by
    rw [Real.ball_eq_Ioo]; simp
  refine ⟨V ∩ Set.Ioo (-R) R, R, ?_, hVo.inter isOpen_Ioo, Set.inter_subset_right, ?_⟩
  · exact Set.subset_inter hAV (hball ▸ hR)
  · exact lt_of_le_of_lt (measure_mono Set.inter_subset_left) hV

end OMABridge501

theorem OMA.solution : OMA.R_Erdos501_erdos_501_R1.H1 := by
  intro h A hb hm
  choose U R hAU hUo hUR hUm using fun x => OMABridge501.exists_open_bounded (A x) (hb x) (hm x)
  obtain ⟨f, hf, hind⟩ := h U R hUo hUR hUm
  refine ⟨Set.range f, Set.infinite_range_of_injective hf, ?_⟩
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne hmem
  have hij : i ≠ j := fun e => hne (e ▸ rfl)
  exact hind i j hij (hAU (f j) hmem)
