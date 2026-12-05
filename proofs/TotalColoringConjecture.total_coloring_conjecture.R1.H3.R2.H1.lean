import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R2

-- Step TotalColoringConjecture.total_coloring_conjecture.R1.H3.R2.H1: hypothesis H1 of reduction TotalColoringConjecture.total_coloring_conjecture.R1.H3.R2
-- Credit: @Greenwoodyy

/-! Extending a total colouring with D + 2 colours (D ≥ 6) across the one or two edges at a
vertex of degree one or two: each new edge sees at most D forbidden colours, and the vertex
itself at most four. -/

open SimpleGraph

namespace WBTotal

theorem totalColorable_mono {V : Type*} (G : SimpleGraph V) {m n : ℕ} (h : m ≤ n)
    (hc : G.TotalColorable m) : G.TotalColorable n := by
  obtain ⟨c, h1, h2, h3⟩ := hc
  refine ⟨fun x => Fin.castLE h (c x), ?_, ?_, ?_⟩
  · intro u v huv hEq; exact h1 u v huv (Fin.castLE_injective h hEq)
  · intro e f hef hx hEq; exact h2 e f hef hx (Fin.castLE_injective h hEq)
  · intro v e hv hEq; exact h3 v e hv (Fin.castLE_injective h hEq)

theorem exists_notMem_of_card_lt {n : ℕ} (S : Finset (Fin n)) (h : S.card < n) :
    ∃ b, b ∉ S := by
  by_contra hc
  push Not at hc
  have hsub : (Finset.univ : Finset (Fin n)) ⊆ S := fun x _ => hc x
  have := Finset.card_le_card hsub
  simp at this
  omega

theorem extend {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (v : V)
    (hD : 6 ≤ D) (hmax : G.maxDegree ≤ D) (hpos : 0 < G.degree v) (hdeg : G.degree v ≤ 2)
    (c' : V ⊕ (G.deleteIncidenceSet v).edgeSet → Fin (D + 2))
    (hc' : (G.deleteIncidenceSet v).IsTotalColoring c') :
    G.TotalColorable (D + 2) := by
  classical
  obtain ⟨hc1, hc2, hc3⟩ := hc'
  have memGd : ∀ e : G.edgeSet, v ∉ (e : Sym2 V) → (e : Sym2 V) ∈ (G.deleteIncidenceSet v).edgeSet := by
    intro e he
    rw [edgeSet_deleteIncidenceSet]
    exact ⟨e.2, fun hi => he hi.2⟩
  let g : V → V → Fin (D + 2) := fun u w =>
    if h : (G.deleteIncidenceSet v).Adj u w then c' (Sum.inr ⟨s(u, w), h⟩) else 0
  let forb : V → Finset (Fin (D + 2)) := fun u =>
    insert (c' (Sum.inl u)) (((G.deleteIncidenceSet v).neighborFinset u).image (g u))
  have forb_card : ∀ u, G.Adj v u → (forb u).card ≤ D := by
    intro u hu
    have hsub : (G.deleteIncidenceSet v).neighborFinset u ⊆ (G.neighborFinset u).erase v := by
      intro w hw
      rw [mem_neighborFinset, deleteIncidenceSet_adj] at hw
      rw [Finset.mem_erase, mem_neighborFinset]
      exact ⟨hw.2.2, hw.1⟩
    have h1 : ((G.deleteIncidenceSet v).neighborFinset u).card ≤ G.degree u - 1 := by
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem ((mem_neighborFinset _ _ _).mpr hu.symm),
        card_neighborFinset_eq_degree] at this
      exact this
    have h2 : G.degree u ≤ D := (G.degree_le_maxDegree u).trans hmax
    have h3 : 0 < G.degree u := (G.degree_pos_iff_exists_adj u).mpr ⟨v, hu.symm⟩
    calc (forb u).card ≤ (((G.deleteIncidenceSet v).neighborFinset u).image (g u)).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ ((G.deleteIncidenceSet v).neighborFinset u).card + 1 := by
          have := Finset.card_image_le (s := (G.deleteIncidenceSet v).neighborFinset u) (f := g u)
          omega
      _ ≤ D := by omega
  have g_mem : ∀ u (e : (G.deleteIncidenceSet v).edgeSet), u ∈ (e : Sym2 V) → c' (Sum.inr e) ∈ forb u := by
    intro u e hu
    have hspec := Sym2.other_spec hu
    have hadj : (G.deleteIncidenceSet v).Adj u (Sym2.Mem.other hu) := by
      rw [← mem_edgeSet, hspec]; exact e.2
    apply Finset.mem_insert_of_mem
    rw [Finset.mem_image]
    refine ⟨Sym2.Mem.other hu, (mem_neighborFinset _ _ _).mpr hadj, ?_⟩
    have he : (⟨s(u, Sym2.Mem.other hu), hadj⟩ : (G.deleteIncidenceSet v).edgeSet) = e := Subtype.ext hspec
    simp only [g, dif_pos hadj, he]
  have inl_mem : ∀ u, c' (Sum.inl u) ∈ forb u := fun u => Finset.mem_insert_self _ _
  obtain ⟨u1, hu1⟩ : ∃ u1, G.Adj v u1 := (G.degree_pos_iff_exists_adj v).mp hpos
  obtain ⟨b1, hb1⟩ := exists_notMem_of_card_lt (forb u1) (by have := forb_card u1 hu1; omega)
  have hsec : ∀ u, ∃ b, G.Adj v u → b ∉ forb u ∧ b ≠ b1 := by
    intro u
    by_cases hu : G.Adj v u
    · obtain ⟨b, hb⟩ := exists_notMem_of_card_lt (insert b1 (forb u))
        (by have := forb_card u hu; have := Finset.card_insert_le b1 (forb u); omega)
      refine ⟨b, fun _ => ⟨fun h => hb (Finset.mem_insert_of_mem h), fun h => hb ?_⟩⟩
      rw [h]; exact Finset.mem_insert_self _ _
    · exact ⟨b1, fun h => absurd h hu⟩
  choose f2 hf2 using hsec
  let f : V → Fin (D + 2) := fun u => if u = u1 then b1 else f2 u
  have hf_forb : ∀ u, G.Adj v u → f u ∉ forb u := by
    intro u hu
    by_cases h : u = u1
    · subst h; simp only [f, if_pos rfl]; exact hb1
    · simp only [f, if_neg h]; exact (hf2 u hu).1
  have three : ∀ u w, G.Adj v u → G.Adj v w → u ≠ u1 → w ≠ u1 → u = w := by
    intro u w hu hw hu1' hw1'
    by_contra huw
    have hsub : ({u1, u, w} : Finset V) ⊆ G.neighborFinset v := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simpa
    have hc := Finset.card_le_card hsub
    rw [card_neighborFinset_eq_degree, Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨Ne.symm hu1', Ne.symm hw1'⟩), Finset.card_pair huw] at hc
    omega
  have hf_inj : ∀ u w, G.Adj v u → G.Adj v w → f u = f w → u = w := by
    intro u w hu hw hfe
    by_cases h1 : u = u1 <;> by_cases h2 : w = u1
    · rw [h1, h2]
    · exfalso
      simp only [f, if_pos h1, if_neg h2] at hfe
      exact (hf2 w hw).2 hfe.symm
    · exfalso
      simp only [f, if_neg h1, if_pos h2] at hfe
      exact (hf2 u hu).2 hfe
    · exact three u w hu hw h1 h2
  let S : Finset (Fin (D + 2)) :=
    (G.neighborFinset v).image (fun u => c' (Sum.inl u)) ∪ (G.neighborFinset v).image f
  obtain ⟨a, ha⟩ := exists_notMem_of_card_lt S (by
    have h1 := Finset.card_union_le ((G.neighborFinset v).image (fun u => c' (Sum.inl u)))
      ((G.neighborFinset v).image f)
    have h2 := Finset.card_image_le (s := G.neighborFinset v) (f := fun u => c' (Sum.inl u))
    have h3 := Finset.card_image_le (s := G.neighborFinset v) (f := f)
    rw [card_neighborFinset_eq_degree] at h2 h3
    have hS : S.card = ((G.neighborFinset v).image (fun u => c' (Sum.inl u)) ∪
      (G.neighborFinset v).image f).card := rfl
    omega)
  have ha1 : ∀ u, G.Adj v u → a ≠ c' (Sum.inl u) := by
    intro u hu h
    apply ha
    rw [h]
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ ((mem_neighborFinset _ _ _).mpr hu))
  have ha2 : ∀ u, G.Adj v u → a ≠ f u := by
    intro u hu h
    apply ha
    rw [h]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ ((mem_neighborFinset _ _ _).mpr hu))
  have other_adj : ∀ (e : G.edgeSet) (h : v ∈ (e : Sym2 V)), G.Adj v (Sym2.Mem.other h) := by
    intro e h
    rw [← mem_edgeSet, Sym2.other_spec h]; exact e.2
  let col : V ⊕ G.edgeSet → Fin (D + 2) := Sum.elim
    (fun w => if w = v then a else c' (Sum.inl w))
    (fun e => if h : v ∈ (e : Sym2 V) then f (Sym2.Mem.other h)
      else c' (Sum.inr ⟨e, memGd e h⟩))
  refine ⟨col, ?_, ?_, ?_⟩
  · intro u w huw
    by_cases hu : u = v <;> by_cases hw : w = v
    · subst hu; subst hw; exact (G.ne_of_adj huw rfl).elim
    · subst hu
      simp only [col, Sum.elim_inl, if_neg hw, if_true]
      exact ha1 w huw
    · subst hw
      simp only [col, Sum.elim_inl, if_neg hu, if_true]
      exact (ha1 u huw.symm).symm
    · simp only [col, Sum.elim_inl, if_neg hu, if_neg hw]
      exact hc1 u w (deleteIncidenceSet_adj.mpr ⟨huw, hu, hw⟩)
  · intro e e' hne ⟨x, hxe, hxe'⟩
    by_cases he : v ∈ (e : Sym2 V) <;> by_cases he' : v ∈ (e' : Sym2 V)
    · simp only [col, Sum.elim_inr, dif_pos he, dif_pos he']
      intro hfe
      have := hf_inj _ _ (other_adj e he) (other_adj e' he') hfe
      apply hne
      apply Subtype.ext
      rw [← Sym2.other_spec he, ← Sym2.other_spec he', this]
    · simp only [col, Sum.elim_inr, dif_pos he, dif_neg he']
      have hxv : x ≠ v := fun h => he' (h ▸ hxe')
      have hxo : x = Sym2.Mem.other he := by
        have := hxe
        rw [← Sym2.other_spec he, Sym2.mem_iff] at this
        rcases this with h | h
        · exact absurd h hxv
        · exact h
      have hm := g_mem (Sym2.Mem.other he) ⟨e', memGd e' he'⟩ (by rw [← hxo]; exact hxe')
      intro hfe
      exact hf_forb _ (other_adj e he) (hfe ▸ hm)
    · simp only [col, Sum.elim_inr, dif_neg he, dif_pos he']
      have hxv : x ≠ v := fun h => he (h ▸ hxe)
      have hxo : x = Sym2.Mem.other he' := by
        have := hxe'
        rw [← Sym2.other_spec he', Sym2.mem_iff] at this
        rcases this with h | h
        · exact absurd h hxv
        · exact h
      have hm := g_mem (Sym2.Mem.other he') ⟨e, memGd e he⟩ (by rw [← hxo]; exact hxe)
      intro hfe
      exact hf_forb _ (other_adj e' he') (hfe ▸ hm)
    · simp only [col, Sum.elim_inr, dif_neg he, dif_neg he']
      refine hc2 ⟨e, memGd e he⟩ ⟨e', memGd e' he'⟩ ?_ ⟨x, hxe, hxe'⟩
      intro h
      apply hne
      have hv := congrArg Subtype.val h
      exact Subtype.ext hv
  · intro x e hx
    by_cases hxv : x = v
    · subst hxv
      simp only [col, Sum.elim_inl, Sum.elim_inr, dif_pos hx, if_true]
      exact ha2 _ (other_adj e hx)
    · by_cases he : v ∈ (e : Sym2 V)
      · simp only [col, Sum.elim_inl, Sum.elim_inr, if_neg hxv, dif_pos he]
        have hxo : x = Sym2.Mem.other he := by
          have := hx
          rw [← Sym2.other_spec he, Sym2.mem_iff] at this
          rcases this with h | h
          · exact absurd h hxv
          · exact h
        intro hfe
        apply hf_forb _ (other_adj e he)
        rw [← hfe, ← hxo]
        exact inl_mem x
      · simp only [col, Sum.elim_inl, Sum.elim_inr, if_neg hxv, dif_neg he]
        exact hc3 x ⟨e, memGd e he⟩ hx

theorem H1_proof : ∀ {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (v : V),
    6 ≤ D → G.maxDegree ≤ D → 0 < G.degree v → G.degree v ≤ 2 →
    (G.deleteIncidenceSet v).totalChromaticNumber ≤ D + 2 →
    G.totalChromaticNumber ≤ D + 2 := by
  intro V _ _ G _ D v hD hmax hpos hdeg hGd
  classical
  have hne : {n | (G.deleteIncidenceSet v).TotalColorable n}.Nonempty :=
    ⟨_, (G.deleteIncidenceSet v).totalColorable_card_add_card⟩
  have hmem := Nat.sInf_mem hne
  have hcol : (G.deleteIncidenceSet v).TotalColorable (D + 2) :=
    totalColorable_mono _ hGd hmem
  obtain ⟨c', hc'⟩ := hcol
  exact Nat.sInf_le (extend G D v hD hmax hpos hdeg c' hc')

end WBTotal

theorem OMA.solution : OMA.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R2.H1 := by
  intro V _ _ G _ D v hD hmax hpos hdeg h
  exact WBTotal.H1_proof G D v hD hmax hpos hdeg h
