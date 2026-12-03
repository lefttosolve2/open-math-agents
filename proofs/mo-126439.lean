import OMAStatements.S_mo_126439
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_126439.main := by
  intro V _ G d hd hG
  refine ⟨G ⊕g (⊤ : SimpleGraph (Fin 4)), ?_, ?_, ?_⟩
  · intro v
    rcases v with v | w
    · rw [SimpleGraph.neighborSet_sum_inl, Set.ncard_image_of_injective _ Sum.inl_injective]
      exact hG v
    · rw [SimpleGraph.neighborSet_sum_inr, Set.ncard_image_of_injective _ Sum.inr_injective,
        SimpleGraph.neighborSet_top]
      have : ({w}ᶜ : Set (Fin 4)).ncard = 3 := by
        rw [Set.ncard_eq_toFinset_card']
        fin_cases w <;> rfl
      omega
  · refine ⟨Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, by simp, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp
  · intro k C hC
    refine ⟨C.map ⟨Sum.inl, Sum.inl_injective⟩, by simp, ?_⟩
    intro u hu v hv huv
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hu hv
    obtain ⟨u', hu', rfl⟩ := hu
    obtain ⟨v', hv', rfl⟩ := hv
    have hne : u' ≠ v' := fun h => huv (by rw [h])
    obtain ⟨w, hw⟩ := hC u' hu' v' hv' hne
    have key : (w.map (SimpleGraph.Embedding.sumInl (H := (⊤ : SimpleGraph (Fin 4)))).toHom).length
        ≤ k := by
      rw [SimpleGraph.Walk.length_map]; exact hw
    exact ⟨_, key⟩

