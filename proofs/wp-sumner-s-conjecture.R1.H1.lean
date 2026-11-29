import OMAReductions.R_wp_sumner_s_conjecture_R1

-- Credit: @dogaozden

/-- Insert a new vertex into a directed path of a tournament-like relation; the new head is either
the new vertex or the old head. -/
theorem OMA.RedeiW.insert {V : Type} (r : V → V → Prop) (htot : ∀ u v, u ≠ v → r u v ∨ r v u)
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
theorem OMA.RedeiW.exists_path {V : Type} [DecidableEq V] (r : V → V → Prop)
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
    obtain ⟨l', hp, hc', -⟩ := OMA.RedeiW.insert r htot x l hxl hc
    refine ⟨l', hp.nodup_iff.2 (List.nodup_cons.2 ⟨hxl, hnd⟩), hc', ?_⟩
    rw [List.toFinset_eq_of_perm _ _ hp, List.toFinset_cons, hs]

open OMA.S_wp_sumner_s_conjecture in
theorem OMA.R_wp_sumner_s_conjecture_R1.H1_holds : OMA.R_wp_sumner_s_conjecture_R1.H1 := by
  intro n hn T hT O _ hs
  classical
  obtain ⟨g, hg⟩ := hs
  have htot : ∀ u v : Fin (2 * n - 2), u ≠ v → T u v ∨ T v u := fun u v huv => hT.2.1 u v huv
  obtain ⟨l, hnd, hc, hl⟩ := OMA.RedeiW.exists_path T htot Finset.univ
  have hlen : l.length = 2 * n - 2 := by
    rw [← List.toFinset_card_of_nodup hnd, hl, Finset.card_univ, Fintype.card_fin]
  have hnl : n ≤ l.length := by omega
  let f : Fin n → Fin (2 * n - 2) := fun w => l[(g w : ℕ)]'(lt_of_lt_of_le (g w).isLt hnl)
  have hinj : Function.Injective f := by
    intro a b hab
    have h1 := (List.Nodup.getElem_inj_iff hnd).1 hab
    exact g.injective (Fin.ext h1)
  refine ⟨f, hinj, fun a b hab => ?_⟩
  have hab' := (hg a b).1 hab
  have hb : (g b : ℕ) < l.length := lt_of_lt_of_le (g b).isLt hnl
  have hchain := List.isChain_iff_getElem.1 hc (g a) (by omega)
  have e2 : f b = l[(g a : ℕ) + 1] := by
    simp only [f, hab']
  show T (l[(g a : ℕ)]) (f b)
  rw [e2]
  exact hchain
