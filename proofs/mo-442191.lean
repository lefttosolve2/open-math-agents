import OMAStatements.S_mo_442191

namespace D8Powerset
open Set Filter
open OMA.S_mo_442191

lemma whole (X : Type) [TopologicalSpace X] [Infinite X] :
    ∃ t : TopologicalSpace (Set X),t ≠ ⊤ ∧ ContinuousSetOperations X t := by
  classical
  let f : Set X → Bool := fun S => decide (S ∈ Filter.hyperfilter X)
  have hs (x : X) : f {x}=false := by
    simp only [f,decide_eq_false_iff_not]
    exact (Set.finite_singleton x).notMem_hyperfilter
  have h0 : f ∅=false := by simp [f]
  have h1 : f univ=true := by
    simp only [f,decide_eq_true_eq]
    exact Filter.univ_mem
  have hu (S T : Set X) : f (S ∪ T)= (f S || f T) := by
    simp [f,Ultrafilter.union_mem_iff]
  have hi (S T : Set X) : f (S ∩ T)= (f S && f T) := by
    have he : (S ∩ T ∈ Filter.hyperfilter X) ↔
        (S ∈ Filter.hyperfilter X ∧ T ∈ Filter.hyperfilter X) := Filter.inter_mem_iff
    simp only [f,he]
    by_cases hS : S ∈ Filter.hyperfilter X <;> by_cases hT : T ∈ Filter.hyperfilter X <;> simp [hS,hT]
  have hd (S T : Set X) : f (S \ T)= (f S && !(f T)) := by
    simp [f,Ultrafilter.sdiff_mem_iff]
  let t := TopologicalSpace.induced f (inferInstance : TopologicalSpace Bool)
  letI : TopologicalSpace (Set X) := t
  have hf : Continuous f := continuous_induced_dom
  have hb (g : Bool × Bool → Bool) :
      Continuous (fun ab : Set X × Set X => g (f ab.1,f ab.2)) :=
    (continuous_of_discreteTopology : Continuous g).comp
      ((hf.comp continuous_fst).prodMk (hf.comp continuous_snd))
  refine ⟨t,?_,?_⟩
  · intro ht
    have ho : IsOpen (f ⁻¹' {true}) := hf.isOpen_preimage _ (isOpen_discrete _)
    have ho' : @IsOpen (Set X) ⊤ (f ⁻¹' {true}) := by
      change @IsOpen (Set X) t _ at ho
      rw [ht] at ho
      exact ho
    have hor : f ⁻¹' {true}=∅ ∨ f ⁻¹' {true}=univ := by
      simpa only [TopologicalSpace.isOpen_top_iff] using ho'
    have hm1 : (univ : Set X) ∈ f ⁻¹' {true} := by simp [h1]
    have hm0 : (∅ : Set X) ∉ f ⁻¹' {true} := by simp [h0]
    rcases hor with he | he
    · rw [he] at hm1
      exact hm1
    · rw [he] at hm0
      exact hm0 (mem_univ _)
  · change Continuous (fun x : X => ({x} : Set X)) ∧
      Continuous (fun ab : Set X × Set X => ab.1 ∪ ab.2) ∧
      Continuous (fun ab : Set X × Set X => ab.1 ∩ ab.2) ∧
      Continuous (fun ab : Set X × Set X => ab.1 \ ab.2)
    refine ⟨?_,?_,?_,?_⟩
    · apply continuous_induced_rng.mpr
      have he : f ∘ (fun x : X => ({x} : Set X))=(fun _ => false) := funext hs
      rw [he]
      exact continuous_const
    · apply continuous_induced_rng.mpr
      simpa only [Function.comp_def,hu] using hb (fun b => b.1 || b.2)
    · apply continuous_induced_rng.mpr
      simpa only [Function.comp_def,hi] using hb (fun b => b.1 && b.2)
    · apply continuous_induced_rng.mpr
      simpa only [Function.comp_def,hd] using hb (fun b => b.1 && !b.2)
end D8Powerset
theorem OMA.solution : type_of% @OMA.S_mo_442191.main := D8Powerset.whole
