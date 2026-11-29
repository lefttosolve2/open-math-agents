import OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R3

-- Step SumnerUniversalTournamentConjecture.sumner_conjecture.R3.H1: hypothesis H1 of reduction SumnerUniversalTournamentConjecture.sumner_conjecture.R3
-- Credit: @dogaozden

/-- Insert a new vertex into a directed path of a tournament-like relation; the new head is either
the new vertex or the old head. -/
theorem OMA.Redei.insert {V : Type} (r : V → V → Prop) (htot : ∀ u v, u ≠ v → r u v ∨ r v u)
    (x : V) : ∀ l : List V, x ∉ l → l.IsChain r →
      ∃ l' : List V, l'.Perm (x :: l) ∧ l'.IsChain r ∧ (l'.head? = some x ∨ l'.head? = l.head?) := by
  intro l
  induction l with
  | nil => intro _ _; exact ⟨[x], List.Perm.refl _, List.isChain_singleton x, Or.inl rfl⟩
  | cons y t ih =>
    intro hx hc
    have hxy : x ≠ y := fun h => hx (h ▸ List.mem_cons_self ..)
    rcases htot x y hxy with hr | hr
    · exact ⟨x :: y :: t, List.Perm.refl _, List.isChain_cons_cons.2 ⟨hr, hc⟩, Or.inl rfl⟩
    · have hxt : x ∉ t := fun h => hx (List.mem_cons_of_mem _ h)
      obtain ⟨t', hp, hc', hh⟩ := ih hxt hc.tail
      refine ⟨y :: t', ?_, ?_, Or.inr rfl⟩
      · exact (List.Perm.cons y hp).trans (List.Perm.swap x y t)
      · rw [List.isChain_cons]
        refine ⟨?_, hc'⟩
        intro z hz
        rcases hh with h | h
        · rw [h] at hz
          cases hz
          exact hr
        · rw [h] at hz
          rw [List.isChain_cons] at hc
          exact hc.1 z hz

/-- Every finite set of vertices of a tournament-like relation is the vertex set of a directed path. -/
theorem OMA.Redei.exists_path {V : Type} [DecidableEq V] (r : V → V → Prop)
    (htot : ∀ u v, u ≠ v → r u v ∨ r v u) (s : Finset V) :
    ∃ l : List V, l.Nodup ∧ l.IsChain r ∧ l.toFinset = s := by
  induction s using Finset.induction_on with
  | empty => exact ⟨[], List.nodup_nil, List.isChain_nil, rfl⟩
  | @insert x s hxs ih =>
    obtain ⟨l, hnd, hc, hs⟩ := ih
    have hxl : x ∉ l := by
      intro h
      apply hxs
      rw [← hs]
      exact List.mem_toFinset.2 h
    obtain ⟨l', hp, hc', -⟩ := OMA.Redei.insert r htot x l hxl hc
    refine ⟨l', hp.nodup_iff.2 (List.nodup_cons.2 ⟨hxl, hnd⟩), hc', ?_⟩
    rw [List.toFinset_eq_of_perm _ _ hp, List.toFinset_cons, hs]

open SumnerUniversalTournamentConjecture in
theorem OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R3.H1_holds :
    OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R3.H1 := by
  intro n hn W _ _ D _ hW _ hs V _ _ G _ hV hG
  obtain ⟨f, hf⟩ := hs
  have htot : ∀ u v : V, u ≠ v → G.Adj u v ∨ G.Adj v u := by
    intro u v huv
    by_cases h : G.Adj u v
    · exact Or.inl h
    · exact Or.inr (by have := hG.2 u v huv; tauto)
  obtain ⟨l, hnd, hc, hl⟩ := OMA.Redei.exists_path G.Adj htot Finset.univ
  have hlen : l.length = Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hnd, hl, Finset.card_univ]
  have hnl : n ≤ l.length := by omega
  let g : W → V := fun w => l[(f w : ℕ)]'(lt_of_lt_of_le (f w).isLt hnl)
  have hinj : Function.Injective g := by
    intro a b hab
    have h1 := (List.Nodup.getElem_inj_iff hnd).1 hab
    exact f.injective (Fin.ext h1)
  refine ⟨⟨g, fun {a b} hab => ?_⟩, hinj⟩
  have hab' := (hf a b).1 hab
  have hb : (f b : ℕ) < l.length := lt_of_lt_of_le (f b).isLt hnl
  have hchain := List.isChain_iff_getElem.1 hc (f a) (by omega)
  have e2 : g b = l[(f a : ℕ) + 1] := by
    simp only [g, hab']
  show G.Adj (l[(f a : ℕ)]) (g b)
  rw [e2]
  exact hchain
