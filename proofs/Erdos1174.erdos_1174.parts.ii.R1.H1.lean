import OMAReductions.R_Erdos1174_erdos_1174_parts_ii_R1

-- Credit: @Oceanswave
/-! `SimpleGraph` reconstruction, `Set.Countable ↔ #S ≤ ℵ₀`, and injective sequence
monochromatic `K_{ℵ₀}` bridge (`Erdos1174.erdos_1174.parts.ii.R1.H1`). -/

open Cardinal
open scoped Cardinal

theorem OMA.solution : OMA.R_Erdos1174_erdos_1174_parts_ii_R1.H1 := by
  rintro ⟨V, E, hirr, hsymm, hcnt, hcol⟩
  refine ⟨V, ⟨E, ⟨hsymm⟩, ⟨hirr⟩⟩, ?_, ?_⟩
  · intro S hclq
    have hS : S.Countable := hcnt S (fun x hx y hy hne => hclq hx hy hne)
    exact Cardinal.le_aleph0_iff_set_countable.mpr hS
  · intro c
    obtain ⟨f, hinj, hclique, k, hmono⟩ := hcol (fun x y => c s(x, y)) (fun x y => by rw [Sym2.eq_swap])
    refine ⟨Set.range f, ?_, Set.infinite_range_of_injective hinj, k, ?_⟩
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
      exact hclique i j (fun h => hne (congrArg f h))
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
      exact hmono i j (fun h => hne (congrArg f h))
