import OMAReductions.R_Erdos810_erdos_810_R1

-- Step Erdos810.erdos_810.R1.H1
-- Credit: @xor2k

open scoped Classical

theorem OMA.solution : OMA.R_Erdos810_erdos_810_R1.H1 := by
  intro m n hm hmn G color hcol
  let G' : SimpleGraph (Fin n) := {
    Adj := fun u v => ∃ (hu : u.1 < m) (hv : v.1 < m), G.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩
    symm := ⟨fun _ _ ⟨hu, hv, hadj⟩ => ⟨hv, hu, hadj.symm⟩⟩
    loopless := ⟨fun u ⟨hu, _, hadj⟩ => G.loopless.irrefl ⟨u.1, hu⟩ hadj⟩
  }
  let color' : Fin n → Fin n → Fin n := fun u v =>
    if h : u.1 < m ∧ v.1 < m then Fin.castLE hmn (color ⟨u.1, h.1⟩ ⟨v.1, h.2⟩)
    else ⟨0, by omega⟩
  refine ⟨G', color', ?_, ?_⟩
  · have hcard_eq : G.edgeFinset.card = G'.edgeFinset.card := by
      refine Finset.card_bij (fun e _ => Sym2.map (Fin.castLE hmn) e) ?_ ?_ ?_
      · intro e he
        induction e using Sym2.ind with
        | _ u v =>
          rw [SimpleGraph.mem_edgeFinset] at he ⊢
          change G'.Adj (Fin.castLE hmn u) (Fin.castLE hmn v)
          exact ⟨u.2, v.2, he⟩
      · intro e₁ _ e₂ _ heq
        exact Sym2.map.injective (Fin.castLE_injective hmn) heq
      · intro e' he'
        induction e' using Sym2.ind with
        | _ u v =>
          rw [SimpleGraph.mem_edgeFinset] at he'
          obtain ⟨hu, hv, hadj⟩ := he'
          refine ⟨s(⟨u.1, hu⟩, ⟨v.1, hv⟩), SimpleGraph.mem_edgeFinset.mpr hadj, ?_⟩
          simp [Sym2.map_mk]
    rw [← SimpleGraph.coe_edgeFinset, ← SimpleGraph.coe_edgeFinset,
      Set.ncard_coe_finset, Set.ncard_coe_finset, hcard_eq]
  · refine ⟨?_, ?_⟩
    · intro a b ⟨ha, hb, hadj⟩
      simp only [color', dif_pos (And.intro ha hb), dif_pos (And.intro hb ha)]
      exact congrArg (Fin.castLE hmn) (hcol.1 _ _ hadj)
    · intro a b c d ⟨hdist, ⟨ha, hb, hab⟩, ⟨_, hc, hbc⟩, ⟨_, hd, hcd⟩, ⟨_, _, hda⟩⟩
      let a0 : Fin m := ⟨a.1, ha⟩
      let b0 : Fin m := ⟨b.1, hb⟩
      let c0 : Fin m := ⟨c.1, hc⟩
      let d0 : Fin m := ⟨d.1, hd⟩
      have hfin_ne : ∀ (x y : Fin n) (hx : x.1 < m) (hy : y.1 < m), x ≠ y →
          (⟨x.1, hx⟩ : Fin m) ≠ ⟨y.1, hy⟩ := fun x y hx hy hne h =>
        hne (Fin.ext (congrArg (fun z : Fin m => z.1) h))
      have hc4 : Erdos810.IsC4 G a0 b0 c0 d0 :=
        ⟨⟨hfin_ne a b ha hb hdist.1, hfin_ne a c ha hc hdist.2.1,
          hfin_ne a d ha hd hdist.2.2.1, hfin_ne b c hb hc hdist.2.2.2.1,
          hfin_ne b d hb hd hdist.2.2.2.2.1, hfin_ne c d hc hd hdist.2.2.2.2.2⟩,
          hab, hbc, hcd, hda⟩
      have hr := hcol.2 a0 b0 c0 d0 hc4
      have hinj := Fin.castLE_injective hmn
      simp only [color', dif_pos (And.intro ha hb), dif_pos (And.intro hb hc),
        dif_pos (And.intro hc hd), dif_pos (And.intro hd ha)]
      exact ⟨hinj.ne hr.1, hinj.ne hr.2.1, hinj.ne hr.2.2.1,
        hinj.ne hr.2.2.2.1, hinj.ne hr.2.2.2.2.1, hinj.ne hr.2.2.2.2.2⟩
