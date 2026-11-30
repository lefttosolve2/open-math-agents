import OMAStatements.S_mo_126439

open SimpleGraph

theorem OMA.solution : type_of% @OMA.S_mo_126439.main := by
  classical
  intro V _ G d hd hG
  let K : SimpleGraph (Fin 4) := ⊤
  let H := G ⊕g K
  refine ⟨H, ?_, ?_, ?_⟩
  · have hleft (v : V) : H.neighborSet (.inl v) = Sum.inl '' G.neighborSet v := by
      ext w
      cases w <;> simp [H, SimpleGraph.mem_neighborSet]
    have hright (v : Fin 4) : H.neighborSet (.inr v) = Sum.inr '' K.neighborSet v := by
      ext w
      cases w <;> simp [H, SimpleGraph.mem_neighborSet]
    rintro (v | v)
    · rw [hleft, Set.ncard_image_of_injective _ Sum.inl_injective]
      exact hG v
    · rw [hright, Set.ncard_image_of_injective _ Sum.inr_injective]
      have ht : K.neighborSet v = {v}ᶜ := by
        ext w
        simp [K, ne_comm]
      rw [ht, Set.ncard_compl, Set.ncard_singleton]
      simpa using hd
  · refine ⟨.inr 0, .inr 1, .inr 2, .inr 3, ?_⟩
    simp [H, K]

  · intro k C hC
    let emb : V ↪ V ⊕ Fin 4 := ⟨Sum.inl, Sum.inl_injective⟩
    let incl : G →g H := (SimpleGraph.Embedding.sumInl (G := G) (H := K)).toHom
    refine ⟨C.map emb, Finset.card_map _, ?_⟩
    intro u hu v hv hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨w, hw⟩ := hC a ha b hb (fun he => hne (congrArg emb he))
    exact ⟨w.map incl, (Walk.length_map incl w).trans_le hw⟩
