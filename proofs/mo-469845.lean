import OMAStatements.S_mo_469845

open SimpleGraph SimpleGraph.Walk OMA.S_mo_469845

private noncomputable def squash {V W : Type} [Nonempty V] (G : SimpleGraph V) :
    G ⊕g (⊥ : SimpleGraph W) →g G where
  toFun := Sum.elim id fun _ => Classical.arbitrary V
  map_rel' := by
    rintro (a | a) (b | b) h
    · exact h
    · cases h
    · cases h
    · cases h

private theorem restoreSupport {V W : Type} [Nonempty V] (G : SimpleGraph V)
    {u v : V ⊕ W} (p : (G ⊕g (⊥ : SimpleGraph W)).Walk u v)
    (hu : ∃ x, u = Sum.inl x) :
    ((p.map (squash G)).support.map Sum.inl) = p.support := by
  induction p with
  | nil =>
    obtain ⟨x, rfl⟩ := hu
    rfl
  | @cons a b c hab p ih =>
    obtain ⟨x, rfl⟩ := hu
    cases b with
    | inr y => cases hab
    | inl y =>
      exact congrArg (List.cons (Sum.inl x)) (ih ⟨y, rfl⟩)

private theorem leftCycle {V W : Type} {G : SimpleGraph V}
    {v : V ⊕ W} {p : (G ⊕g (⊥ : SimpleGraph W)).Walk v v} (hp : p.IsCycle) :
    ∃ x, v = Sum.inl x := by
  cases v with
  | inl x => exact ⟨x, rfl⟩
  | inr y =>
    cases p with
    | nil => exact (hp.ne_nil rfl).elim
    | @cons _ z _ h _ => cases z <;> cases h

theorem OMA.solution : type_of% @OMA.S_mo_469845.main := by
  classical
  intro V _ _ G
  let B := Σ v : V, {w : G.Walk v v // w.length < Fintype.card V + 1}
  let n := Nat.card B
  let K := G ⊕g (⊥ : SimpleGraph (Fin n))
  let f : K →g G := squash G
  let e : RootedCycles K → B := fun ⟨v, p, hp⟩ =>
    ⟨f v, p.map f, by
      obtain ⟨x, hx⟩ := leftCycle hp
      subst v
      have hnodup : ((p.map f).support.tail).Nodup := by
        have h := restoreSupport G p ⟨x, rfl⟩
        have hn := hp.isPath_tail.support_nodup
        rw [support_tail_of_not_nil _ hp.not_nil, ← h] at hn
        have htail (s : List V) : (s.map (Sum.inl : V → V ⊕ Fin n)).tail = s.tail.map Sum.inl := by
          cases s <;> rfl
        rw [htail] at hn
        exact List.Nodup.of_map _ hn
      have hlen := hnodup.length_le_card
      simp only [List.length_tail, Walk.length_support, Walk.length_map, Nat.add_sub_cancel] at hlen
      rw [Walk.length_map]
      omega⟩
  have hinj : Function.Injective e := by
    rintro ⟨u, p, hp⟩ ⟨v, q, hq⟩ he
    obtain ⟨a, rfl⟩ := leftCycle hp
    obtain ⟨b, rfl⟩ := leftCycle hq
    have hab : a = b := congrArg Sigma.fst he
    subst b
    have hmap : p.map f = q.map f := by
      change Sigma.mk a _ = Sigma.mk a _ at he
      exact congrArg Subtype.val (Sigma.mk.inj_iff.mp he).2.eq
    have hsupport := congrArg Walk.support hmap
    have : p = q := Walk.support_injective (by
      rw [← restoreSupport G p ⟨a, rfl⟩, ← restoreSupport G q ⟨a, rfl⟩, hsupport])
    subst q
    rfl
  refine ⟨n, K, ⟨Embedding.sumInl⟩, ?_⟩
  have h := Nat.card_le_card_of_injective e hinj
  simpa [Fintype.card_sum, Fintype.card_fin] using h.trans
    (Nat.le_add_left n (Fintype.card V))
