import OMAReductions.R_Erdos810_erdos_810_R1

-- Credit: @Oceanswave
/-! Isolated-vertex padding preserving edge count and `C_4`-rainbow coloring (`Erdos810.erdos_810.R1.H1`). -/

open scoped Classical

theorem OMA.solution : OMA.R_Erdos810_erdos_810_R1.H1 := by
  intro m n hm hmn G color hcol
  let G' : SimpleGraph (Fin n) :=
    { Adj := fun u v => ∃ (hu : u.1 < m) (hv : v.1 < m), G.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩
      symm := ⟨by rintro u v ⟨hu, hv, hadj⟩; exact ⟨hv, hu, G.adj_symm hadj⟩⟩
      loopless := ⟨by rintro u ⟨hu, _, hadj⟩; exact G.loopless.irrefl ⟨u.1, hu⟩ hadj⟩ }
  let color' : Fin n → Fin n → Fin n := fun u v =>
    if h : u.1 < m ∧ v.1 < m then Fin.castLE hmn (color ⟨u.1, h.1⟩ ⟨v.1, h.2⟩) else ⟨0, by omega⟩
  refine ⟨G', color', ?_, ?_, ?_⟩
  · let f : Sym2 (Fin m) → Sym2 (Fin n) := Sym2.map (Fin.castLE hmn)
    have hfinj : Function.Injective f := Sym2.map.injective (Fin.castLE_injective hmn)
    have himg : f '' G.edgeSet = G'.edgeSet := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [Set.mem_image, SimpleGraph.mem_edgeSet]
        constructor
        · rintro ⟨e0, he0, hfe⟩
          induction e0 using Sym2.ind with
          | _ a b =>
            have hab : G.Adj a b := he0
            have hsym : s(Fin.castLE hmn a, Fin.castLE hmn b) = s(u, v) := hfe
            rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨a.2, b.2, hab⟩
            · exact ⟨b.2, a.2, G.adj_symm hab⟩
        · rintro ⟨hu, hv, hadj⟩
          refine ⟨s(⟨u.1, hu⟩, ⟨v.1, hv⟩), hadj, ?_⟩
          rfl
    rw [← himg, Set.ncard_image_of_injective _ hfinj]
  · intro u v ⟨hu, hv, hadj⟩
    simp only [color', dif_pos (And.intro hu hv), dif_pos (And.intro hv hu)]
    rw [hcol.1 ⟨u.1, hu⟩ ⟨v.1, hv⟩ hadj]
  · intro a b c d ⟨hdist, hab, hbc, hcd, hda⟩
    obtain ⟨ha, hb, hab'⟩ := hab
    obtain ⟨_, hc, hbc'⟩ := hbc
    obtain ⟨_, hd, hcd'⟩ := hcd
    obtain ⟨_, _, hda'⟩ := hda
    let a0 : Fin m := ⟨a.1, ha⟩
    let b0 : Fin m := ⟨b.1, hb⟩
    let c0 : Fin m := ⟨c.1, hc⟩
    let d0 : Fin m := ⟨d.1, hd⟩
    have hdist0 : Erdos810.PairwiseDistinct4 a0 b0 c0 d0 :=
      ⟨fun h => hdist.1 (Fin.ext (congrArg (Fin.val (n := m)) h)),
       fun h => hdist.2.1 (Fin.ext (congrArg (Fin.val (n := m)) h)),
       fun h => hdist.2.2.1 (Fin.ext (congrArg (Fin.val (n := m)) h)),
       fun h => hdist.2.2.2.1 (Fin.ext (congrArg (Fin.val (n := m)) h)),
       fun h => hdist.2.2.2.2.1 (Fin.ext (congrArg (Fin.val (n := m)) h)),
       fun h => hdist.2.2.2.2.2 (Fin.ext (congrArg (Fin.val (n := m)) h))⟩
    have hc4 : Erdos810.IsC4 G a0 b0 c0 d0 := ⟨hdist0, hab', hbc', hcd', hda'⟩
    have hr := hcol.2 a0 b0 c0 d0 hc4
    have hinj := Fin.castLE_injective hmn
    simp only [color', dif_pos (And.intro ha hb), dif_pos (And.intro hb hc),
      dif_pos (And.intro hc hd), dif_pos (And.intro hd ha)]
    refine ⟨fun h => hr.1 (hinj h), fun h => hr.2.1 (hinj h), fun h => hr.2.2.1 (hinj h),
      fun h => hr.2.2.2.1 (hinj h), fun h => hr.2.2.2.2.1 (hinj h),
      fun h => hr.2.2.2.2.2 (hinj h)⟩
