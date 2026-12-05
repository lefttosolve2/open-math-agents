import OMAStatements.S_mo_306911
open OMA.S_mo_306911
open scoped BigOperators
namespace OMAAux_S_mo_306911
open scoped BigOperators
theorem main_aux : ∀ (X : Type*) [TopologicalSpace X],
    Function.Injective (probability : Ultrafilter X → Set X → ℕ) ∧
    (∀ (u : Ultrafilter X), probability u ∅ = 0 ∧ probability u Set.univ = 1 ∧
      ∀ s t : Set X, Disjoint s t →
        probability u (s ∪ t) = probability u s + probability u t) ∧
    (Function.Injective (Ultrafilter.extend (stoneCechUnit : X → StoneCech X)) ↔
      DiscreteTopology X)  := by
  intro X _
  have h1 : ∀ (u : Ultrafilter X) (s : Set X), probability u s = 1 ↔ s ∈ u := by
    intro u s
    unfold probability
    by_cases h : s ∈ u <;> simp [h]
  refine ⟨fun u v h => ?_, fun u => ⟨?_, ?_, fun s t hst => ?_⟩, ?_⟩
  · apply Ultrafilter.coe_injective
    ext s
    change s ∈ u ↔ s ∈ v
    rw [← h1, ← h1, h]
  · simp [probability]
  · exact (h1 u _).mpr Filter.univ_mem
  · classical
    have h2 : ¬ (s ∈ u ∧ t ∈ u) := by
      rintro ⟨a, b⟩
      have := Filter.inter_mem (f := (u : Filter X)) a b
      rw [hst.inter_eq] at this
      exact u.empty_notMem this
    unfold probability
    rw [Ultrafilter.union_mem_iff]
    by_cases a : s ∈ u <;> by_cases b : t ∈ u <;> simp [a, b]
    exact h2 ⟨a, b⟩
  · constructor
    · intro hinj
      refine discreteTopology_iff_nhds.mpr fun x => ?_
      refine le_antisymm ?_ (pure_le_nhds x)
      refine Filter.le_iff_ultrafilter.mpr fun u hu => ?_
      have a : Ultrafilter.extend (stoneCechUnit : X → StoneCech X) u = stoneCechUnit x := by
        have t : Filter.Tendsto (stoneCechUnit : X → StoneCech X) u (nhds (stoneCechUnit x)) :=
          (continuous_stoneCechUnit.tendsto x).mono_left hu
        exact ultrafilter_extend_eq_iff.mpr t
      have b : Ultrafilter.extend (stoneCechUnit : X → StoneCech X) (pure x) = stoneCechUnit x :=
        congrFun (ultrafilter_extend_extends _) x
      have := hinj (a.trans b.symm)
      rw [this]
      exact le_rfl
    · intro hd
      have hc : Continuous (pure : X → Ultrafilter X) := continuous_of_discreteTopology
      have key : (stoneCechExtend hc) ∘ (Ultrafilter.extend (stoneCechUnit : X → StoneCech X)) = id := by
        refine denseRange_pure.equalizer ((continuous_stoneCechExtend hc).comp (continuous_ultrafilter_extend _)) continuous_id ?_
        funext x
        have e := congrFun (ultrafilter_extend_extends (stoneCechUnit : X → StoneCech X)) x
        simp only [Function.comp_apply] at e
        simp only [Function.comp_apply, e, id_eq]
        exact congrFun (stoneCechExtend_extends hc) x
      exact Function.LeftInverse.injective (g := stoneCechExtend hc) (congrFun key)
end OMAAux_S_mo_306911

theorem OMA.solution : type_of% @OMA.S_mo_306911.main := by exact @OMAAux_S_mo_306911.main_aux
