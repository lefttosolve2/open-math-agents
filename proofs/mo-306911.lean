import OMAStatements.S_mo_306911
import Mathlib

/-!
The probability of an ultrafilter is the indicator of membership, so it determines the ultrafilter
and is finitely additive (an ultrafilter contains exactly one of two disjoint sets whose union it
contains). If `X` is discrete, `pure : X → Ultrafilter X` extends to the Stone–Čech compactification
and gives a left inverse of the extended unit. Conversely, any ultrafilter converging to `x` is sent
to the image of `x`, so injectivity forces it to be `pure x`, whence `𝓝 x = pure x`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_306911.main := by
  intro X _
  have hp1 : ∀ (u : Ultrafilter X) (s : Set X), s ∈ u →
      OMA.S_mo_306911.probability u s = 1 := by
    intro u s h
    unfold OMA.S_mo_306911.probability
    exact if_pos h
  have hp0 : ∀ (u : Ultrafilter X) (s : Set X), s ∉ u →
      OMA.S_mo_306911.probability u s = 0 := by
    intro u s h
    unfold OMA.S_mo_306911.probability
    exact if_neg h
  have hmem : ∀ (u : Ultrafilter X) (s : Set X),
      s ∈ u ↔ OMA.S_mo_306911.probability u s = 1 := by
    intro u s
    constructor
    · exact hp1 u s
    · intro h
      by_contra h'
      rw [hp0 u s h'] at h
      exact zero_ne_one h
  refine ⟨?_, ?_, ?_⟩
  · intro u v huv
    apply Ultrafilter.ext
    intro s
    rw [hmem u s, hmem v s, huv]
  · intro u
    refine ⟨hp0 u ∅ Ultrafilter.empty_notMem,
      hp1 u Set.univ (Ultrafilter.mem_coe.mp Filter.univ_mem), ?_⟩
    intro s t hst
    by_cases hs : s ∈ u
    · have ht : t ∉ u := by
        intro ht
        have h := Ultrafilter.mem_coe.mp
          (Filter.inter_mem (Ultrafilter.mem_coe.mpr hs) (Ultrafilter.mem_coe.mpr ht))
        rw [Set.disjoint_iff_inter_eq_empty.mp hst] at h
        exact Ultrafilter.empty_notMem h
      rw [hp1 u _ (Ultrafilter.union_mem_iff.mpr (Or.inl hs)), hp1 u s hs, hp0 u t ht]
    · by_cases ht : t ∈ u
      · rw [hp1 u _ (Ultrafilter.union_mem_iff.mpr (Or.inr ht)), hp0 u s hs, hp1 u t ht]
      · have hu : s ∪ t ∉ u := fun h => (Ultrafilter.union_mem_iff.mp h).elim hs ht
        rw [hp0 u _ hu, hp0 u s hs, hp0 u t ht]
  · constructor
    · intro hinj
      rw [discreteTopology_iff_nhds]
      intro x
      apply le_antisymm _ (pure_le_nhds x)
      rw [Filter.le_iff_ultrafilter]
      intro g hg
      have h1 : Ultrafilter.extend (stoneCechUnit : X → StoneCech X) g = stoneCechUnit x := by
        rw [ultrafilter_extend_eq_iff, Ultrafilter.coe_map]
        exact (Filter.map_mono hg).trans (continuous_stoneCechUnit.tendsto x)
      have h2 : Ultrafilter.extend (stoneCechUnit : X → StoneCech X) (pure x) =
          stoneCechUnit x := ultrafilter_extend_pure _ x
      have h3 : g = pure x := hinj (h1.trans h2.symm)
      rw [h3, Ultrafilter.coe_pure]
    · intro _
      have hc : Continuous (pure : X → Ultrafilter X) := continuous_of_discreteTopology
      have heq : stoneCechExtend hc ∘ Ultrafilter.extend (stoneCechUnit : X → StoneCech X) =
          id := by
        apply denseRange_pure.equalizer
          ((continuous_stoneCechExtend hc).comp (continuous_ultrafilter_extend _)) continuous_id
        funext x
        simp
      exact Function.LeftInverse.injective (congrFun heq)
