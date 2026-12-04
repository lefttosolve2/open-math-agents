import OMAStatements.S_mo_306911

open Filter Set Topology

namespace OMA.S_mo_306911

private lemma part1 (X : Type*) :
    Function.Injective (probability : Ultrafilter X → Set X → ℕ) := by
  intro u v huv
  ext s
  have hs := congrFun huv s
  classical
  simp only [probability] at hs
  by_cases hu : s ∈ u <;> by_cases hv : s ∈ v <;> simp [hu, hv] at hs ⊢

private lemma part2 (X : Type*) (u : Ultrafilter X) :
    probability u ∅ = 0 ∧ probability u Set.univ = 1 ∧
      ∀ s t : Set X, Disjoint s t →
        probability u (s ∪ t) = probability u s + probability u t := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · simp [probability]
  · have huniv : (Set.univ : Set X) ∈ u := Filter.univ_mem
    simp [probability, huniv]
  · intro s t hst
    simp only [probability, Ultrafilter.union_mem_iff]
    by_cases hs : s ∈ u
    · have ht : t ∉ u := fun ht => by
        have hinter : s ∩ t ∈ u := u.inter_mem hs ht
        rw [hst.inter_eq] at hinter
        exact Ultrafilter.empty_notMem hinter
      simp [hs, ht]
    · by_cases ht : t ∈ u <;> simp [hs, ht]

private lemma tendsto_extend_of_compact {X Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (g : X → Y) (u : Ultrafilter X) :
    Tendsto g u (𝓝 (Ultrafilter.extend g u)) := by
  have h1 : Tendsto (Ultrafilter.extend g) (𝓝 u) (𝓝 (Ultrafilter.extend g u)) :=
    (continuous_ultrafilter_extend g).continuousAt.tendsto
  have h2 : Tendsto (pure : X → Ultrafilter X) (u : Filter X) (𝓝 u) :=
    Ultrafilter.tendsto_pure_self u
  have hcomp := h1.comp h2
  rwa [ultrafilter_extend_extends g] at hcomp

private lemma part3 (X : Type*) [TopologicalSpace X] :
    Function.Injective (Ultrafilter.extend (stoneCechUnit : X → StoneCech X)) ↔
      DiscreteTopology X := by
  constructor
  · intro hinj
    rw [discreteTopology_iff_nhds_ne]
    intro x
    by_contra hne
    have : (𝓝[≠] x).NeBot := ⟨hne⟩
    let u : Ultrafilter X := Ultrafilter.of (𝓝[≠] x)
    have hu_le : (u : Filter X) ≤ 𝓝[≠] x := Ultrafilter.of_le (𝓝[≠] x)
    have hu_ne : u ≠ pure x := by
      intro hEq
      have hcompl : ({x}ᶜ : Set X) ∈ 𝓝[≠] x := self_mem_nhdsWithin
      have hmem : ({x}ᶜ : Set X) ∈ u := hu_le hcompl
      rw [hEq] at hmem
      exact hmem rfl
    have hu_nhds : (u : Filter X) ≤ 𝓝 x := hu_le.trans nhdsWithin_le_nhds
    have ht1 : Tendsto (stoneCechUnit : X → StoneCech X) u (𝓝 (stoneCechUnit x)) :=
      (continuous_stoneCechUnit.continuousAt (x := x)).tendsto.mono_left hu_nhds
    have ht2 : Tendsto (stoneCechUnit : X → StoneCech X) u
        (𝓝 (Ultrafilter.extend stoneCechUnit u)) :=
      tendsto_extend_of_compact stoneCechUnit u
    have heq_ext : Ultrafilter.extend stoneCechUnit u = stoneCechUnit x :=
      tendsto_nhds_unique ht2 ht1
    have hpure : Ultrafilter.extend (stoneCechUnit : X → StoneCech X) (pure x) = stoneCechUnit x :=
      congrFun (ultrafilter_extend_extends (stoneCechUnit : X → StoneCech X)) x
    exact hu_ne (hinj (heq_ext.trans hpure.symm))
  · intro hdisc u v huv
    classical
    ext s
    have hmem_iff : ∀ a b : Ultrafilter X,
        Ultrafilter.extend (stoneCechUnit : X → StoneCech X) a =
          Ultrafilter.extend (stoneCechUnit : X → StoneCech X) b →
        s ∈ a → s ∈ b := by
      intro a b hab hsa
      by_contra hsb
      have hsc : sᶜ ∈ b := (Ultrafilter.compl_mem_iff_notMem).mpr hsb
      let f : X → Bool := fun x => decide (x ∈ s)
      have hf : Continuous f := continuous_of_discreteTopology
      let F : StoneCech X → Bool := stoneCechExtend hf
      have hF : Continuous F := continuous_stoneCechExtend hf
      have hFa : Tendsto (F ∘ stoneCechUnit) a (𝓝 (F (Ultrafilter.extend stoneCechUnit a))) :=
        (hF.continuousAt.tendsto).comp (tendsto_extend_of_compact stoneCechUnit a)
      have hFb : Tendsto (F ∘ stoneCechUnit) b (𝓝 (F (Ultrafilter.extend stoneCechUnit b))) :=
        (hF.continuousAt.tendsto).comp (tendsto_extend_of_compact stoneCechUnit b)
      have hF_ext : F ∘ stoneCechUnit = f := stoneCechExtend_extends hf
      rw [hF_ext] at hFa hFb
      have hfa_const : Tendsto f a (𝓝 true) := by
        refine tendsto_nhds_of_eventually_eq ?_
        filter_upwards [hsa] with x hx
        simp [f, hx]
      have hfb_const : Tendsto f b (𝓝 false) := by
        refine tendsto_nhds_of_eventually_eq ?_
        filter_upwards [hsc] with x hx
        have hx' : x ∉ s := hx
        simp [f, hx']
      have h1 : F (Ultrafilter.extend stoneCechUnit a) = true :=
        tendsto_nhds_unique hFa hfa_const
      have h2 : F (Ultrafilter.extend stoneCechUnit b) = false :=
        tendsto_nhds_unique hFb hfb_const
      rw [hab, h2] at h1
      cases h1
    exact ⟨hmem_iff u v huv, hmem_iff v u huv.symm⟩

private lemma solution_proof :
    ∀ (X : Type*) [TopologicalSpace X],
      Function.Injective (probability : Ultrafilter X → Set X → ℕ) ∧
      (∀ (u : Ultrafilter X), probability u ∅ = 0 ∧ probability u Set.univ = 1 ∧
        ∀ s t : Set X, Disjoint s t →
          probability u (s ∪ t) = probability u s + probability u t) ∧
      (Function.Injective (Ultrafilter.extend (stoneCechUnit : X → StoneCech X)) ↔
        DiscreteTopology X) :=
  fun X _ => ⟨part1 X, part2 X, part3 X⟩

end OMA.S_mo_306911

theorem OMA.solution : type_of% @OMA.S_mo_306911.main :=
  OMA.S_mo_306911.solution_proof
