import OMAStatements.S_mo_448440

open OMA.S_mo_448440
theorem OMA.solution : type_of% @OMA.S_mo_448440.main := by
  intro G _ _ hb H hlt r hr
  have first : IsProperRetract H (⊤ : Subgroup G) :=
    ⟨hlt, r.comp (⊤ : Subgroup G).subtype, hr⟩
  have extend : ∀ k ∈ retractChainLengths H,
      k+1 ∈ retractChainLengths (⊤ : Subgroup G) := by
    rintro k ⟨hk, f, hf, hf'⟩
    refine ⟨by omega, (fun i => Nat.casesOn i ⊤ f), rfl, ?_⟩
    rintro (_ | i) hi
    · change IsProperRetract (f 0) ⊤
      rwa [hf]
    · exact hf' i (by omega)
  obtain ⟨b, bound⟩ := hb
  have hs : retractChainLengths H ⊆ Set.Iic b := by
    intro k hk
    exact (Nat.le_succ k).trans (bound (extend k hk))
  have hne : (retractChainLengths H).Nonempty :=
    ⟨1, by decide, (fun _ => H), rfl, fun i hi => by omega⟩
  have hm := hne.csSup_mem ((Set.finite_Iic b).subset hs)
  exact le_csSup ⟨b,bound⟩ (extend _ hm)
