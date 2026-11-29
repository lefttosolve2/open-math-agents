import OMAStatements.S_arxiv_1912_13328

open SimpleGraph

private theorem neighbor_indep {V : Type} [DecidableEq V] {G : SimpleGraph V}
    (hf : G.CliqueFree 3) {a u v : V} (hu : G.Adj a u) (hv : G.Adj a v) :
    ¬ G.Adj u v := by
  intro huv
  have hau : a ≠ u := hu.ne
  have hav : a ≠ v := hv.ne
  let s : Finset V := {a,u,v}
  have hs : s.card = 3 := by simp [s, hau, hav, huv.ne]
  have hc : G.IsClique (s : Set V) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, s, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | contradiction | exact hu | exact hv | exact huv |
        exact hu.symm | exact hv.symm | exact huv.symm
  exact hf s ⟨hc, hs⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_1912_13328.main := by
  classical
  intro V _ G c χ hG hc hχ
  let options : Finset (Finset V) := (Finset.univ : Finset (Finset V)).filter
    (fun (S : Finset V) => G.IsIndepSet (S : Set V) ∧ Set.InjOn c (S : Set V))
  have hex : options.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    constructor <;> intro x hx <;> simp at hx
  obtain ⟨S,hS,hmax⟩ := Finset.exists_max_image options Finset.card hex
  obtain ⟨hInd,hInj⟩ := (Finset.mem_filter.mp hS).2
  have cover (v : V) : ∃ s : ↥S, c v = c s ∨ G.Adj s v := by
    by_contra! hn
    have hv : v ∉ S := fun hv => (hn ⟨v,hv⟩).1 rfl
    have hb : G.IsIndepSet ((insert v S : Finset V) : Set V) := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · contradiction
      · exact fun he => (hn ⟨_,hy⟩).2 he.symm
      · exact (hn ⟨_,hx⟩).2
      · exact hInd hx hy hxy
    have hj : Set.InjOn c ((insert v S : Finset V) : Set V) := by
      rw [Finset.coe_insert, Set.injOn_insert hv]
      refine ⟨hInj, ?_⟩
      rintro ⟨w, hw, he⟩
      exact (hn ⟨w,hw⟩).1 he.symm
    have hlt := hmax (insert v S) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb, hj⟩)
    rw [Finset.card_insert_of_notMem hv] at hlt
    omega
  choose pick hp using cover
  let label (v : V) : ↥S ⊕ ↥S :=
    if c v = c (pick v) then Sum.inl (pick v) else Sum.inr (pick v)
  have hvalid {u v : V} (h : G.Adj u v) : label u ≠ label v := by
    intro he
    dsimp [label] at he
    split at he <;> rename_i hu <;> split at he <;> rename_i hv
    · injection he with ht
      apply hc u v h
      exact hu.trans (congrArg (fun x : ↥S => c x) ht |>.trans hv.symm)
    · cases he
    · cases he
    · injection he with ht
      have h₁ := (hp u).resolve_left hu
      have h₂ := (hp v).resolve_left hv
      rw [← ht] at h₂
      exact neighbor_indep hG h₁ h₂ h
  have hbound := (SimpleGraph.Coloring.mk label hvalid).colorable.chromaticNumber_le
  rw [hχ, Fintype.card_sum, Fintype.card_coe] at hbound
  have hnat : χ ≤ S.card + S.card := by exact_mod_cast hbound
  exact ⟨S, hInd, hInj, by omega⟩