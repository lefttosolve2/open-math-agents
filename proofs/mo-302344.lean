import OMAStatements.S_mo_302344

open OMA.S_mo_302344

private def cycleFour : SimpleGraph Core where
  Adj a b := a.1 ≠ b.1
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

private instance : DecidableRel cycleFour.Adj :=
  fun a b => inferInstanceAs (Decidable (a.1 ≠ b.1))

private def edge {m : ℕ} : Vertex m → Vertex m → Prop
  | .inl a, .inl b => cycleFour.Adj a b
  | .inr a, .inr b => a ≠ b
  | .inl _, .inr _ => True
  | .inr _, .inl _ => True

private def denseGraph (m : ℕ) : SimpleGraph (Vertex m) where
  Adj := edge
  symm := by
    constructor
    rintro (a | a) (b | b) h
    · exact Ne.symm h
    · trivial
    · trivial
    · exact Ne.symm h
  loopless := by
    constructor
    rintro (a | a)
    · exact fun h => h rfl
    · exact fun h => h rfl

private theorem via {V : Type} {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) : Relation.ReflTransGen G.Adj a c :=
  (Relation.ReflTransGen.single hab).tail hbc

private theorem cycleLinked : Linked cycleFour := by
  intro a b
  by_cases h : a.1 = b.1
  · let c : Core := (if a.1 = 0 then 1 else 0, 0)
    have hc : a.1 ≠ c.1 := by
      dsimp [c]
      split
      · rename_i h0
        simp [h0]
      · assumption
    exact via (G := cycleFour) (b := c) hc (by
      change c.1 ≠ b.1
      rw [← h]
      exact Ne.symm hc)
  · exact Relation.ReflTransGen.single h

private theorem denseLinked (m : ℕ) : Linked (denseGraph m) := by
  rintro (a | a) (b | b)
  · exact via (G := denseGraph m) (b := Sum.inr 0) trivial trivial
  · exact Relation.ReflTransGen.single trivial
  · exact Relation.ReflTransGen.single trivial
  · exact via (G := denseGraph m) (b := Sum.inl (0, 0)) trivial trivial

private theorem manyNeighbors (m : ℕ) (v : Vertex m) :
    m + 2 ≤ Nat.card {u // (denseGraph m).Adj v u} := by
  let f : Fin (m + 2) → {u // (denseGraph m).Adj v u} := by
    intro i
    cases v with
    | inl a => exact ⟨Sum.inr i, trivial⟩
    | inr a =>
      exact if h : i = a then ⟨Sum.inl (0, 0), trivial⟩ else ⟨Sum.inr i, Ne.symm h⟩
  have hf : Function.Injective f := by
    intro i j hij
    have he := congrArg Subtype.val hij
    cases v with
    | inl a =>
      change Sum.inr i = Sum.inr j at he
      exact Sum.inr.inj he
    | inr a =>
      by_cases hi : i = a <;> by_cases hj : j = a <;>
        simp [f, hi, hj] at he
      · exact hi.trans hj.symm
      · exact he
  simpa using Nat.card_le_card_of_injective f hf

private theorem sparseMissing (m : ℕ) (v : Vertex m) :
    Nat.card {p : Vertex m × Vertex m // (denseGraph m).Adj v p.1 ∧
      (denseGraph m).Adj v p.2 ∧ p.1 ≠ p.2 ∧ ¬ (denseGraph m).Adj p.1 p.2} ≤ 4 := by
  let T := {p : Vertex m × Vertex m // (denseGraph m).Adj v p.1 ∧
      (denseGraph m).Adj v p.2 ∧ p.1 ≠ p.2 ∧ ¬ (denseGraph m).Adj p.1 p.2}
  have core (p : T) : ∃ a b : Core, p.val = (Sum.inl a, Sum.inl b) ∧
      a.1 = b.1 ∧ a.2 ≠ b.2 := by
    obtain ⟨⟨a | a, b | b⟩, _, _, hne, hn⟩ := p
    · have hfirst : a.1 = b.1 := by
        apply not_not.mp
        exact hn
      refine ⟨a, b, rfl, hfirst, fun hsecond => hne ?_⟩
      exact congrArg Sum.inl (Prod.ext hfirst hsecond)
    · exact (hn trivial).elim
    · exact (hn trivial).elim
    · exact (hn (fun h => hne (congrArg Sum.inr h))).elim
  let f : T → Core := fun p => (core p).choose
  have hf : Function.Injective f := by
    intro p q h
    have hp := (core p).choose_spec.choose_spec
    have hq := (core q).choose_spec.choose_spec
    change (core p).choose = (core q).choose at h
    let a := (core p).choose
    let b := (core p).choose_spec.choose
    let c := (core q).choose
    let d := (core q).choose_spec.choose
    change a = c at h
    change p.val = (Sum.inl a, Sum.inl b) ∧ a.1 = b.1 ∧ a.2 ≠ b.2 at hp
    change q.val = (Sum.inl c, Sum.inl d) ∧ c.1 = d.1 ∧ c.2 ≠ d.2 at hq
    have hb : b = d := by
      apply Prod.ext
      · exact hp.2.1.symm.trans ((congrArg Prod.fst h).trans hq.2.1)
      · have h₁ := (Fin.ne_iff_vne _ _).mp hp.2.2
        have h₂ := (Fin.ne_iff_vne _ _).mp hq.2.2
        have heq := congrArg (fun x : Core => x.2.val) h
        have ha := a.2.isLt
        have hb := b.2.isLt
        have hc := c.2.isLt
        have hd := d.2.isLt
        apply Fin.ext
        omega
    exact Subtype.ext (hp.1.trans ((Prod.ext (congrArg Sum.inl h)
      (congrArg Sum.inl hb)).trans hq.1.symm))
  simpa [Nat.card_eq_fintype_card, Core] using Nat.card_le_card_of_injective f hf

theorem OMA.solution : type_of% @OMA.S_mo_302344.main := by
  intro m
  exact ⟨denseGraph m, cycleFour, inferInstance, denseLinked m, cycleLinked,
    fun _ _ => Iff.rfl, by decide +kernel, fun v => ⟨manyNeighbors m v, sparseMissing m v⟩⟩
