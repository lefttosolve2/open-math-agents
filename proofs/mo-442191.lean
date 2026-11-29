import OMAStatements.S_mo_442191
import Mathlib

open Set Filter TopologicalSpace OMA.S_mo_442191

theorem OMA.solution : type_of% @OMA.S_mo_442191.main := by
  classical
  intro X _ _
  letI : TopologicalSpace Bool := ⊥
  letI : DiscreteTopology Bool := ⟨rfl⟩
  obtain ⟨u, hu⟩ := Ultrafilter.exists_le (cofinite : Filter X)
  let tag (s : Set X) : Bool := decide (s ∈ u)
  letI t : TopologicalSpace (Set X) := induced tag (inferInstance : TopologicalSpace Bool)
  have htag : Continuous tag := continuous_induced_dom
  have he : tag ∅ = false := by simp [tag]
  have hf : tag univ = true := decide_eq_true (show Set.univ ∈ (u : Filter X) from univ_mem)
  have hn : t ≠ ⊤ := by
    intro ht
    have ho := (isOpen_discrete ({true} : Set Bool)).preimage htag
    rw [ht, TopologicalSpace.isOpen_top_iff] at ho
    rcases ho with h | h
    · have hmem : (univ : Set X) ∈ tag ⁻¹' ({true} : Set Bool) := by simp [hf]
      simp [h] at hmem
    · have hnot : (∅ : Set X) ∉ tag ⁻¹' ({true} : Set Bool) := by simp [he]
      simp [h] at hnot
  refine ⟨t, hn, ?_⟩
  change Continuous (fun x : X => ({x} : Set X)) ∧
    Continuous (fun ab : Set X × Set X => ab.1 ∪ ab.2) ∧
    Continuous (fun ab : Set X × Set X => ab.1 ∩ ab.2) ∧
    Continuous (fun ab : Set X × Set X => ab.1 \ ab.2)
  refine ⟨continuous_induced_rng.mpr ?_, continuous_induced_rng.mpr ?_,
    continuous_induced_rng.mpr ?_, continuous_induced_rng.mpr ?_⟩
  · have hs : tag ∘ (fun x : X => ({x} : Set X)) = fun _ => false := by
      funext x
      have hc : ({x} : Set X)ᶜ ∈ u := (le_cofinite_iff_compl_singleton_mem.mp hu) x
      simp [tag, Ultrafilter.compl_mem_iff_notMem.mp hc]
    rw [hs]
    exact continuous_const
  · have ht : tag ∘ (fun ab : Set X × Set X => ab.1 ∪ ab.2) =
        fun ab => tag ab.1 || tag ab.2 := by
      funext ab
      simp [tag, Ultrafilter.union_mem_iff]
    rw [ht]
    exact (continuous_of_discreteTopology (f := fun p : Bool × Bool => p.1 || p.2)).comp
      ((htag.comp continuous_fst).prodMk (htag.comp continuous_snd))
  · have ht : tag ∘ (fun ab : Set X × Set X => ab.1 ∩ ab.2) =
        fun ab => tag ab.1 && tag ab.2 := by
      funext ab
      change decide (ab.1 ∩ ab.2 ∈ (u : Filter X)) =
        (decide (ab.1 ∈ (u : Filter X)) && decide (ab.2 ∈ (u : Filter X)))
      simp [Filter.inter_mem_iff]
    rw [ht]
    exact (continuous_of_discreteTopology (f := fun p : Bool × Bool => p.1 && p.2)).comp
      ((htag.comp continuous_fst).prodMk (htag.comp continuous_snd))
  · have ht : tag ∘ (fun ab : Set X × Set X => ab.1 \ ab.2) =
        fun ab => tag ab.1 && !tag ab.2 := by
      funext ab
      simp [tag, Ultrafilter.sdiff_mem_iff]
    rw [ht]
    exact (continuous_of_discreteTopology (f := fun p : Bool × Bool => p.1 && !p.2)).comp
      ((htag.comp continuous_fst).prodMk (htag.comp continuous_snd))
