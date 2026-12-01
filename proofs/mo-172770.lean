import OMAStatements.S_mo_172770
open SimpleGraph OMA.S_mo_172770
namespace MOPacking
variable {V : Type*} {G : SimpleGraph V} {s t : V}
private theorem flipN {v : G.Path s t → Set V} {p q} (h : NonAdjacent v p q) : NonAdjacent v q p := by
  intro a b ha hb hab
  exact h hb ha hab.symm
private theorem zeroLen {p q : G.Path s t} (h : NonAdjacent pathVertices p q) : p.val.length = 0 := by
  by_contra! hn
  have e := p.val.adj_getVert_succ (i := 0) (by omega)
  rw [Walk.getVert_zero] at e
  exact h (p.val.getVert_mem_support 1) q.val.start_mem_support e.symm
private theorem inner (p : G.Path s t) {i : ℕ} (hi : 0 < i) (hj : i < p.val.length) : p.val.getVert i ∈ internalVertices p := by
  refine ⟨p.val.getVert_mem_support i, ?_, ?_⟩
  · intro h
    have := p.property.getVert_injOn (x₁ := i) (x₂ := 0) (by exact Nat.le_of_lt hj) (by exact Nat.zero_le _) (h.trans p.val.getVert_zero.symm)
    omega
  · intro h
    have := p.property.getVert_injOn (x₁ := i) (x₂ := p.val.length) (by exact Nat.le_of_lt hj) (show p.val.length ≤ p.val.length from le_rfl) (h.trans p.val.getVert_length.symm)
    omega
private theorem short {p q : G.Path s t} {a : V} (h : NonAdjacent internalVertices p q) (hp : a ∈ internalVertices p) (hq : a ∈ internalVertices q) : p.val.length = 2 ∧ p.val.getVert 1 = a := by
  obtain ⟨i, he, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hp.1
  have hz : i ≠ 0 := by rintro rfl; exact hp.2.1 (he.symm.trans p.val.getVert_zero)
  have hl : i ≠ p.val.length := by rintro rfl; exact hp.2.2 (he.symm.trans p.val.getVert_length)
  have h1 : i = 1 := by
    by_contra hn
    have hd : i - 1 + 1 = i := by omega
    have e := p.val.adj_getVert_succ (i := i-1) (by omega)
    rw [hd, he] at e
    exact h (inner p (i := i-1) (by omega) (by omega)) hq e
  subst i
  refine ⟨?_, he⟩
  by_contra hn
  have e := p.val.adj_getVert_succ (i := 1) (by omega)
  rw [he] at e
  exact h (inner p (i := 2) (by decide) (by omega)) hq e.symm
private theorem disj (p q : G.Path s t) (hne : p ≠ q) (h : NonAdjacent internalVertices p q) : Disjoint (internalVertices p) (internalVertices q) := by
  apply Set.disjoint_left.mpr
  intro a hp hq
  obtain ⟨lp, ep⟩ := short h hp hq
  obtain ⟨lq, eq⟩ := short (flipN h) hq hp
  apply hne
  apply Subtype.ext
  apply Walk.ext_getVert
  intro k
  rcases k with _ | k
  · simp
  rcases k with _ | k
  · exact ep.trans eq.symm
  · rw [Walk.getVert_of_length_le _ (by omega), Walk.getVert_of_length_le _ (by omega)]
private abbrev EP (G : SimpleGraph V) := (terminalExtension G).Path (.inr false) (.inr true)
private def midPath (G : SimpleGraph V) (x : V) : EP G :=
  let a : (terminalExtension G).Adj (.inr false) (.inl x) := by simp [terminalExtension, fromRel_adj]
  let b : (terminalExtension G).Adj (.inl x) (.inr true) := by simp [terminalExtension, fromRel_adj]
  ⟨.cons a (.cons b .nil), by simp [Walk.cons_isPath_iff]⟩
private theorem midMem (x : V) {a} : a ∈ internalVertices (midPath G x) ↔ a = .inl x := by
  change (a ∈ [Sum.inr false, Sum.inl x, Sum.inr true] ∧ a ≠ Sum.inr false ∧ a ≠ Sum.inr true) ↔ a = Sum.inl x
  simp only [List.mem_cons, List.mem_singleton]
  aesop
private theorem inlAdj {x y : V} : (terminalExtension G).Adj (.inl x) (.inl y) ↔ G.Adj x y := by
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact h.symm
  · intro h
    exact ⟨fun e => h.ne (Sum.inl.inj e), Or.inl h⟩
private theorem pick (p : EP G) : ∃ x, Sum.inl x ∈ internalVertices p := by
  have hpos : 0 < p.val.length := by
    by_contra! h
    have e := p.val.getVert_of_length_le (i := 0) h
    simp at e
  have hgt : 1 < p.val.length := by
    by_contra! h
    have e := p.val.adj_getVert_succ (i := 0) hpos
    rw [Walk.getVert_zero, p.val.getVert_of_length_le h] at e
    simpa [terminalExtension, fromRel_adj] using e
  have hm := inner p (i := 1) (by decide) hgt
  generalize he : p.val.getVert 1 = a at hm
  cases a with
  | inl x => exact ⟨x, hm⟩
  | inr b => cases b <;> simp [internalVertices] at hm
end MOPacking
open MOPacking
theorem OMA.solution : type_of% @OMA.S_mo_172770.main := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro V G s t ι
    constructor
    · rintro ⟨f, h⟩
      refine ⟨⟨?_⟩, fun ⟨i⟩ => (f i).val.reachable⟩
      intro i j
      by_contra hn
      apply hn
      apply f.injective
      apply Subtype.ext
      apply Walk.ext_getVert
      intro k
      rw [Walk.getVert_of_length_le _ (by rw [zeroLen (h hn)]; omega), Walk.getVert_of_length_le _ (by rw [zeroLen (h (Ne.symm hn))]; omega)]
    · rintro ⟨hs, hr⟩
      refine ⟨⟨fun i => (hr ⟨i⟩).some.toPath, fun {i j} _ => hs.elim i j⟩, ?_⟩
      intro i j hn
      exact (hn (hs.elim i j)).elim
  · intro V G s t
    refine ⟨disj, ?_⟩
    intro ι
    constructor
    · rintro ⟨f, h⟩
      refine ⟨f, ?_⟩
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hn ⟨_, hbad | hbad⟩
      · exact hbad (h (fun e => hn (congrArg f e)))
      · exact hbad (flipN (h (fun e => hn (congrArg f e))))
    · rintro ⟨f, h⟩
      refine ⟨f, ?_⟩
      intro i j hn
      by_contra hbad
      exact h (Set.mem_range_self i) (Set.mem_range_self j) (f.injective.ne hn) ⟨f.injective.ne hn, Or.inl hbad⟩
  · intro V G ι
    constructor
    · rintro ⟨f, h⟩
      let g := fun i => midPath G (f i)
      have hinj : Function.Injective g := by
        intro i j he
        have hm : Sum.inl (f i) ∈ internalVertices (g i) := (midMem _).2 rfl
        rw [he] at hm
        exact f.injective (Sum.inl.inj ((midMem _).1 hm))
      refine ⟨⟨g, hinj⟩, ?_⟩
      intro i j hn a b ha hb e
      rw [(midMem _).1 ha, (midMem _).1 hb] at e
      exact h (Set.mem_range_self i) (Set.mem_range_self j) (f.injective.ne hn) (inlAdj.mp e)
    · rintro ⟨f, h⟩
      choose g hg using fun i => pick (f i)
      have hi : Function.Injective g := by
        intro i j e
        by_contra hn
        have hm := hg i
        rw [e] at hm
        exact Set.disjoint_left.mp (disj _ _ (f.injective.ne hn) (h hn)) hm (hg j)
      refine ⟨⟨g, hi⟩, ?_⟩
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hn e
      exact h (fun eq => hn (congrArg g eq)) (hg i) (hg j) (inlAdj.mpr e)
