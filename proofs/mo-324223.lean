import OMAStatements.S_mo_324223

open OMA.S_mo_324223

private def node {V : Type} {G : SimpleGraph V} (v : V) : Vertex G :=
  some (.inl v)

private def original {V : Type} (G : SimpleGraph V) : V ≃ {z : Vertex G // arc G none z} where
  toFun x := ⟨node x, trivial⟩
  invFun
    | ⟨none, h⟩ => False.elim h
    | ⟨some (.inl x), _⟩ => x
    | ⟨some (.inr _), h⟩ => False.elim h
  left_inv _ := rfl
  right_inv := by
    rintro ⟨(_ | x | p), hx⟩
    · exact False.elim hx
    · rfl
    · exact False.elim hx

private theorem adj_iff {V : Type} (G : SimpleGraph V) (x y : V) :
    G.Adj x y ↔ x ≠ y ∧ ∃ z, arc G (node x) z ∧ arc G (node y) z := by
  constructor
  · intro h
    exact ⟨h.ne, some (.inr ⟨(x, y), h⟩), Or.inl rfl, Or.inr rfl⟩
  · rintro ⟨hne, z, hx, hy⟩
    rcases z with _ | (_ | ⟨⟨a, b⟩, hab⟩)
    · exact False.elim hx
    · exact False.elim hx
    · rcases hx with (rfl | rfl) <;> rcases hy with (rfl | rfl)
      · exact (hne rfl).elim
      · exact hab
      · exact hab.symm
      · exact (hne rfl).elim

theorem OMA.solution : type_of% @OMA.S_mo_324223.main := by
  constructor
  · intro V _ G _
    refine ⟨?_, ?_, ?_⟩
    · rintro (_ | x | p) (_ | y | q) h <;> simp [arc, level] at h ⊢
    · rintro (_ | x | ⟨⟨u, v⟩, h⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl trivial)
      · exact Or.inr (Or.inr ⟨node u, trivial, Or.inl rfl⟩)
    · have h := Fintype.card_subtype_le (fun p : V × V => G.Adj p.1 p.2)
      simp only [Fintype.card_prod] at h
      simp only [Vertex, Fintype.card_option, Fintype.card_sum, pow_two]
      omega
  · intro V W G H
    constructor
    · rintro ⟨f⟩
      let g := f.toEquiv
      let p : {x : V × V // G.Adj x.1 x.2} ≃ {x : W × W // H.Adj x.1 x.2} :=
        (Equiv.prodCongr g g).subtypeEquiv (fun x => f.map_adj_iff.symm)
      let e : Vertex G ≃ Vertex H := Equiv.optionCongr (Equiv.sumCongr g p)
      refine ⟨e, rfl, ?_⟩
      rintro (_ | x | a) (_ | y | b) <;>
        simp [e, g, p, arc, Equiv.subtypeEquiv]
    · rintro ⟨e, hr, he⟩
      let sub : {x : Vertex G // arc G none x} ≃ {x : Vertex H // arc H none x} :=
        e.subtypeEquiv (fun x => by rw [he, hr])
      let f := (original G).trans (sub.trans (original H).symm)
      have hf (x : V) : node (G := H) (f x) = e (node (G := G) x) := by
        exact congrArg Subtype.val ((original H).apply_symm_apply (sub ((original G) x)))
      refine ⟨{ toEquiv := f, map_rel_iff' := ?_ }⟩
      intro x y
      rw [adj_iff H, adj_iff G, hf x, hf y, f.injective.ne_iff]
      constructor
      · rintro ⟨hne, z, hx, hy⟩
        refine ⟨hne, e.symm z, (he _ _).mpr ?_, (he _ _).mpr ?_⟩ <;> simpa
      · rintro ⟨hne, z, hx, hy⟩
        exact ⟨hne, e z, (he _ _).mp hx, (he _ _).mp hy⟩
