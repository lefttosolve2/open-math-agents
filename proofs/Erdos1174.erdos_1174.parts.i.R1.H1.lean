import OMAReductions.R_Erdos1174_erdos_1174_parts_i_R1

-- Credit: @Oceanswave
/-! `SimpleGraph` construction, 4-clique unpacking, and symmetric `Sym2` coloring bridge
(`Erdos1174.erdos_1174.parts.i.R1.H1`). -/

open scoped Classical

theorem OMA.solution : OMA.R_Erdos1174_erdos_1174_parts_i_R1.H1 := by
  rintro ⟨V, E, hsym, hirr, hno4, hram⟩
  let G : SimpleGraph V := { Adj := E, symm := ⟨hsym⟩, loopless := ⟨hirr⟩ }
  refine ⟨V, G, ?_, ?_⟩
  · intro s ⟨hs_clq, hs_card⟩
    let e : Fin 4 ≃ s := (Fintype.equivFinOfCardEq (by simpa using hs_card)).symm
    let a := (e 0).1
    let b := (e 1).1
    let c := (e 2).1
    let d := (e 3).1
    have hadj : ∀ i j : Fin 4, i ≠ j → E (e i).1 (e j).1 := fun i j hij =>
      hs_clq (e i).2 (e j).2 (fun h => hij (e.injective (Subtype.ext h)))
    exact hno4 a b c d
      (hadj 0 1 (by decide)) (hadj 0 2 (by decide)) (hadj 0 3 (by decide))
      (hadj 1 2 (by decide)) (hadj 1 3 (by decide)) (hadj 2 3 (by decide))
  · intro c
    obtain ⟨x, y, z, hxy, hyz, hxz, hc1, hc2⟩ :=
      hram (fun u v => c s(u, v)) (fun u v => congrArg c (Sym2.eq_swap))
    exact ⟨x, y, z, hxy, hyz, hxz, hc1, hc2⟩
