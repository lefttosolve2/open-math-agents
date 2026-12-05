import OMAStatements.S_mo_306911
import Mathlib

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_306911.main := by
  intro X _
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) the probability determines the ultrafilter
    intro u v h
    apply Ultrafilter.ext
    intro s
    have hs := congrFun h s
    unfold OMA.S_mo_306911.probability at hs
    by_cases h1 : s ∈ u <;> by_cases h2 : s ∈ v <;> simp_all
  · -- (2) two-valued finitely additive probability
    intro u
    refine ⟨?_, ?_, ?_⟩
    · simp [OMA.S_mo_306911.probability]
    · have huniv : Set.univ ∈ u := Filter.univ_mem (f := (u : Filter X))
      simp [OMA.S_mo_306911.probability, huniv]
    · intro s t hst
      have hnot : ¬ (s ∈ u ∧ t ∈ u) := by
        rintro ⟨hs, ht⟩
        have hmem := Filter.inter_mem hs ht
        rw [Set.disjoint_iff_inter_eq_empty.mp hst] at hmem
        exact Ultrafilter.empty_notMem hmem
      by_cases h1 : s ∈ u <;> by_cases h2 : t ∈ u <;>
        simp_all [OMA.S_mo_306911.probability, Ultrafilter.union_mem_iff]
  · -- (3, forward) injectivity forces every singleton to be a neighbourhood
    intro hinj
    rw [discreteTopology_iff_singleton_mem_nhds]
    intro x
    by_contra hx
    have hne : (𝓝 x ⊓ 𝓟 ({x}ᶜ : Set X)).NeBot := by
      rw [Filter.neBot_iff]
      intro h
      rw [Filter.inf_principal_eq_bot, compl_compl] at h
      exact hx h
    obtain ⟨u, hu⟩ := Filter.exists_ultrafilter_le (𝓝 x ⊓ 𝓟 ({x}ᶜ : Set X))
    have hu1 : (u : Filter X) ≤ 𝓝 x := hu.trans inf_le_left
    have hu2 : ({x}ᶜ : Set X) ∈ u := Filter.le_principal_iff.mp (hu.trans inf_le_right)
    have e1 : Ultrafilter.extend (stoneCechUnit : X → StoneCech X) u = stoneCechUnit x := by
      rw [ultrafilter_extend_eq_iff, Ultrafilter.coe_map]
      exact (continuous_stoneCechUnit.tendsto x).mono_left hu1
    have e2 : Ultrafilter.extend (stoneCechUnit : X → StoneCech X) (pure x) = stoneCechUnit x :=
      ultrafilter_extend_pure _ x
    have huv : u = pure x := hinj (e1.trans e2.symm)
    rw [huv] at hu2
    simp at hu2
  · -- (3, backward) for discrete X the extension has a continuous left inverse
    intro hd
    have hg : Continuous (pure : X → Ultrafilter X) := continuous_of_discreteTopology
    have hcomp : stoneCechExtend hg ∘ Ultrafilter.extend (stoneCechUnit : X → StoneCech X)
        = id := by
      apply Continuous.ext_on denseRange_pure
        ((continuous_stoneCechExtend hg).comp (continuous_ultrafilter_extend _)) continuous_id
      rintro _ ⟨x, rfl⟩
      simp
    exact Function.LeftInverse.injective (congrFun hcomp)
